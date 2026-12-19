// AS Cloud High-Speed Resumable Upload Relay (Node 20 built-ins only)
import http from "http";
import https from "https";
import fs from "fs";
import fsp from "fs/promises";
import path from "path";
import os from "os";
import crypto from "crypto";

const PORT = Number(process.env.PORT || 8787);
const OWNER = String(process.env.STORAGE_OWNER || "").trim();
const GH_TOKEN = String(process.env.UGV0_GH_PAT || "").trim();
const RELAY_SECRET = String(process.env.UPLOAD_RELAY_SECRET || "").trim();
const CDN_REPO = String(process.env.CDN_REPO || "as-cdn").trim();
const DRIVE_REPO = String(process.env.DRIVE_REPO || "as-drive").trim();
const DRIVE_QUOTA_BYTES = 100 * 1024 * 1024 * 1024;
const SINGLE_ASSET_LIMIT = 2040109465; // ~1.90 GiB (safely under 2 GiB cap)
const MAX_CHUNK_BYTES = 64 * 1024 * 1024; // safely under 100 MB proxy cap
const TMP_DIR = path.join(os.tmpdir(), "as-upload-relay");
const UA = "AS-Upload-Relay/1.1";
const UPLOAD_AGENT = new https.Agent({ keepAlive: true, maxSockets: 16, maxFreeSockets: 8, keepAliveMsecs: 30000 });
const WRITE_BATCH_BYTES = 1024 * 1024; // Batch incoming packets into 1 MB pwrite calls (eliminates per-packet stalls)

if (!OWNER || !GH_TOKEN || !RELAY_SECRET) {
  console.error("Missing required environment secrets (STORAGE_OWNER, UGV0_GH_PAT, UPLOAD_RELAY_SECRET).");
  process.exit(1);
}

await fsp.mkdir(TMP_DIR, { recursive: true });

const sessions = new Map();
const startedAt = Date.now();
let draining = false;

const ALLOWED_ORIGINS = [
  /^https:\/\/asllm\.vercel\.app$/i,
  /^https:\/\/awllm\.vercel\.app$/i,
  /^https:\/\/[a-z0-9-]+-aurorapresents-projects\.vercel\.app$/i,
  /^http:\/\/localhost(:\d+)?$/i,
  /^http:\/\/127\.0\.0\.1(:\d+)?$/i,
];

function applyCors(req, res) {
  const origin = String(req.headers.origin || "");
  if (ALLOWED_ORIGINS.some((re) => re.test(origin))) {
    res.setHeader("Access-Control-Allow-Origin", origin);
    res.setHeader("Vary", "Origin");
  } else {
    res.setHeader("Access-Control-Allow-Origin", "*");
  }
  res.setHeader("Access-Control-Allow-Methods", "GET, POST, PUT, PATCH, DELETE, OPTIONS");
  res.setHeader("Access-Control-Allow-Headers", "Authorization, Content-Type, X-AS-Ticket, Range");
  res.setHeader("Access-Control-Expose-Headers", "Content-Length, Content-Type");
  res.setHeader("Access-Control-Max-Age", "600");
}

function sendJson(req, res, status, data) {
  applyCors(req, res);
  const body = JSON.stringify(data);
  res.writeHead(status, {
    "Content-Type": "application/json; charset=utf-8",
    "Content-Length": Buffer.byteLength(body),
    "Cache-Control": "no-store",
  });
  res.end(body);
}

function readJsonBody(req, maxBytes = 256 * 1024) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let total = 0;
    req.on("data", (c) => {
      total += c.length;
      if (total > maxBytes) {
        req.destroy();
        return reject(Object.assign(new Error("JSON body too large"), { status: 413 }));
      }
      chunks.push(c);
    });
    req.on("end", () => {
      try {
        const raw = Buffer.concat(chunks).toString("utf8");
        resolve(raw ? JSON.parse(raw) : {});
      } catch {
        reject(Object.assign(new Error("Invalid JSON"), { status: 400 }));
      }
    });
    req.on("error", reject);
  });
}

function extractTicket(req) {
  const auth = String(req.headers.authorization || "");
  if (auth.startsWith("Bearer ")) return auth.slice(7).trim();
  const x = req.headers["x-as-ticket"];
  return x ? String(x).trim() : "";
}

function verifyTicket(req) {
  const tok = extractTicket(req);
  if (!tok) return null;
  const parts = tok.split(".");
  if (parts.length !== 2) return null;
  const [payloadB64, sig] = parts;
  const expected = crypto.createHmac("sha256", RELAY_SECRET).update(payloadB64).digest("hex");
  if (sig.length !== expected.length) return null;
  if (!crypto.timingSafeEqual(Buffer.from(sig), Buffer.from(expected))) return null;
  try {
    const payload = JSON.parse(Buffer.from(payloadB64, "base64url").toString("utf8"));
    if (!payload || !payload.exp || Date.now() > Number(payload.exp)) return null;
    if (payload.target !== "cdn" && payload.target !== "drive") return null;
    return payload;
  } catch {
    return null;
  }
}

function mergeRanges(ranges) {
  if (!ranges.length) return [];
  const sorted = ranges.slice().sort((a, b) => a[0] - b[0]);
  const out = [sorted[0].slice()];
  for (let i = 1; i < sorted.length; i++) {
    const prev = out[out.length - 1];
    const curr = sorted[i];
    if (curr[0] <= prev[1]) {
      prev[1] = Math.max(prev[1], curr[1]);
    } else {
      out.push(curr.slice());
    }
  }
  return out;
}

function sumRanges(ranges) {
  let n = 0;
  for (const [a, b] of ranges) n += b - a;
  return n;
}

function missingRanges(ranges, totalSize) {
  const out = [];
  let cursor = 0;
  for (const [a, b] of ranges) {
    if (a > cursor) out.push([cursor, a]);
    cursor = Math.max(cursor, b);
  }
  if (cursor < totalSize) out.push([cursor, totalSize]);
  return out;
}

function sanitizeFilename(raw) {
  return String(raw || "file.bin")
    .trim()
    .replace(/[/\\]+/g, "_")
    .replace(/[^a-zA-Z0-9._-]/g, "_")
    .replace(/_+/g, "_")
    .replace(/^\.+/, "")
    .slice(0, 110) || "file.bin";
}

function sanitizeFolder(raw) {
  const s = String(raw || "")
    .replace(/[<>:"\\|?*\x00-\x1f]/g, "")
    .replace(/\/+/g, "/")
    .replace(/^\/+|\/+$/g, "")
    .trim()
    .slice(0, 60);
  return s || "Root";
}

function buildUniqueName(originalName, customName) {
  if (customName && String(customName).trim()) {
    return { filename: sanitizeFilename(customName), isCustom: true };
  }
  const clean = sanitizeFilename(originalName);
  const dot = clean.lastIndexOf(".");
  const base = dot > 0 ? clean.slice(0, dot) : clean;
  const ext = dot > 0 ? clean.slice(dot) : "";
  const rand = crypto.randomBytes(3).toString("hex");
  return { filename: `${base.slice(0, 72)}_${rand}${ext}`, isCustom: false };
}

function cleanUser(raw) {
  return String(raw || "")
    .toLowerCase()
    .replace(/^@+/, "")
    .replace(/[^a-z0-9._-]/g, "")
    .replace(/\.+$/g, "")
    .slice(0, 36);
}

const MIME_MAP = {
  ".html": "text/html; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".js": "application/javascript; charset=utf-8",
  ".mjs": "application/javascript; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".svg": "image/svg+xml",
  ".png": "image/png",
  ".jpg": "image/jpeg",
  ".jpeg": "image/jpeg",
  ".gif": "image/gif",
  ".webp": "image/webp",
  ".avif": "image/avif",
  ".ico": "image/x-icon",
  ".txt": "text/plain; charset=utf-8",
  ".md": "text/markdown; charset=utf-8",
  ".pdf": "application/pdf",
  ".wasm": "application/wasm",
  ".mp4": "video/mp4",
  ".webm": "video/webm",
  ".mov": "video/quicktime",
  ".mkv": "video/x-matroska",
  ".mp3": "audio/mpeg",
  ".wav": "audio/wav",
  ".ogg": "audio/ogg",
  ".m4a": "audio/mp4",
  ".flac": "audio/flac",
  ".zip": "application/zip",
  ".apk": "application/vnd.android.package-archive",
};

function inferMime(filename, fallback) {
  if (fallback && fallback !== "application/octet-stream") return fallback;
  const dot = String(filename || "").lastIndexOf(".");
  if (dot >= 0) {
    const ext = String(filename).slice(dot).toLowerCase();
    if (MIME_MAP[ext]) return MIME_MAP[ext];
  }
  return fallback || "application/octet-stream";
}

function ghHeaders(extra = {}) {
  return {
    Authorization: `Bearer ${GH_TOKEN}`,
    Accept: "application/vnd.github.v3+json",
    "User-Agent": UA,
    ...extra,
  };
}

async function getOrCreateRelease(repo, tag, label, createIfMissing = true) {
  const tagUrl = `https://api.github.com/repos/${OWNER}/${repo}/releases/tags/${encodeURIComponent(tag)}`;
  let r = await fetch(tagUrl, { headers: ghHeaders() });
  if (r.status === 404 && createIfMissing) {
    r = await fetch(`https://api.github.com/repos/${OWNER}/${repo}/releases`, {
      method: "POST",
      headers: ghHeaders({ "Content-Type": "application/json" }),
      body: JSON.stringify({ tag_name: tag, name: label, draft: false, prerelease: false }),
    });
    if (r.status === 422) {
      r = await fetch(tagUrl, { headers: ghHeaders() });
    }
  }
  if (!r.ok) return null;
  const d = await r.json();
  return d?.id ? { id: String(d.id), tag: d.tag_name || tag } : null;
}

async function listReleaseAssets(repo, releaseId) {
  const all = [];
  for (let page = 1; page <= 12; page++) {
    const r = await fetch(
      `https://api.github.com/repos/${OWNER}/${repo}/releases/${releaseId}/assets?per_page=100&page=${page}`,
      { headers: ghHeaders() }
    );
    if (!r.ok) break;
    const batch = await r.json();
    if (!Array.isArray(batch) || !batch.length) break;
    all.push(...batch);
    if (batch.length < 100) break;
  }
  return all;
}

async function computeDriveUsage(owner) {
  const baseTag = `drive-${owner}`;
  const buckets = [];
  const primary = await getOrCreateRelease(DRIVE_REPO, baseTag, `AS Drive (@${owner})`, false);
  if (!primary) return { buckets: [], usedBytes: 0 };
  buckets.push({ idx: 0, ...primary });
  for (let i = 1; i <= 25; i++) {
    const b = await getOrCreateRelease(DRIVE_REPO, `${baseTag}-c${i}`, `AS Drive (@${owner} • ${i})`, false);
    if (!b) break;
    buckets.push({ idx: i, ...b });
  }
  let usedBytes = 0;
  for (const b of buckets) {
    const assets = await listReleaseAssets(DRIVE_REPO, b.id);
    for (const a of assets) {
      if (a?.name && !a.name.endsWith(".asdrive")) usedBytes += Number(a.size || 0);
    }
  }
  return { buckets, usedBytes };
}

async function deleteAsset(repo, assetId) {
  if (!assetId) return;
  await fetch(`https://api.github.com/repos/${OWNER}/${repo}/releases/assets/${assetId}`, {
    method: "DELETE",
    headers: ghHeaders(),
  }).catch(() => null);
}

// Stream a byte slice (or full file) directly from disk to release upload API with zero RAM bloat
function streamSliceToRelease({ repo, releaseId, assetName, filePath, start, end, contentType, onProgress }) {
  const contentLength = end - start + 1;
  return new Promise((resolve, reject) => {
    const urlPath = `/repos/${OWNER}/${repo}/releases/${releaseId}/assets?name=${encodeURIComponent(assetName)}`;
    const req = https.request(
      {
        hostname: "uploads.github.com",
        port: 443,
        path: urlPath,
        method: "POST",
        agent: UPLOAD_AGENT,
        headers: {
          Authorization: `Bearer ${GH_TOKEN}`,
          Accept: "application/vnd.github.v3+json",
          "User-Agent": UA,
          "Content-Type": contentType || "application/octet-stream",
          "Content-Length": String(contentLength),
        },
        timeout: 600000,
      },
      (res) => {
        const chunks = [];
        res.on("data", (c) => chunks.push(c));
        res.on("end", () => {
          const text = Buffer.concat(chunks).toString("utf8");
          let json = null;
          try { json = JSON.parse(text); } catch {}
          resolve({ status: res.statusCode || 500, text, json });
        });
      }
    );

    req.on("timeout", () => req.destroy(new Error("Upstream upload timed out")));
    req.on("error", reject);

    const rs = fs.createReadStream(filePath, { start, end, highWaterMark: 4 * 1024 * 1024 });
    rs.on("data", (chunk) => {
      if (onProgress) onProgress(chunk.length);
    });
    rs.on("error", (err) => req.destroy(err));
    rs.pipe(req);
  });
}

async function uploadBufferToRelease(repo, releaseId, assetName, buffer, contentType) {
  const upUrl = `https://uploads.github.com/repos/${OWNER}/${repo}/releases/${releaseId}/assets?name=${encodeURIComponent(assetName)}`;
  const r = await fetch(upUrl, {
    method: "POST",
    headers: {
      Authorization: `Bearer ${GH_TOKEN}`,
      Accept: "application/vnd.github.v3+json",
      "User-Agent": UA,
      "Content-Type": contentType || "application/octet-stream",
    },
    body: buffer,
  });
  const text = await r.text();
  let json = null;
  try { json = JSON.parse(text); } catch {}
  return { status: r.status, text, json };
}

async function getFreeDiskBytes() {
  try {
    const st = await fsp.statfs(TMP_DIR);
    return Number(st.bavail) * Number(st.bsize);
  } catch {
    return 10 * 1024 * 1024 * 1024;
  }
}

async function cleanupSession(sessionId, removeRecord = false) {
  const s = sessions.get(sessionId);
  if (!s) return;
  if (s.fd) {
    try { await s.fd.close(); } catch {}
    s.fd = null;
  }
  try { await fsp.unlink(s.filePath); } catch {}
  if (removeRecord) sessions.delete(sessionId);
}

async function uploadWithRetry({ repo, getReleaseForIdx, startIdx, assetName, filePath, start, end, contentType, isCustom, session, baseCommitted }) {
  let name = assetName;
  for (let idx = startIdx; idx <= startIdx + 5; idx++) {
    const rel = await getReleaseForIdx(idx);
    if (!rel) throw new Error("Unable to resolve storage bucket.");

    for (let attempt = 0; attempt < 3; attempt++) {
      session.committedBytes = baseCommitted;
      const up = await streamSliceToRelease({
        repo,
        releaseId: rel.id,
        assetName: name,
        filePath,
        start,
        end,
        contentType,
        onProgress: (n) => {
          session.committedBytes = Math.min(session.totalSize, session.committedBytes + n);
        },
      });

      if (up.status >= 200 && up.status < 300 && up.json?.id) {
        return { asset: up.json, bucketTag: rel.tag, bucketIdx: idx, finalName: up.json.name || name };
      }

      if (up.status === 422) {
        if (up.text.includes("already_exists")) {
          if (isCustom) {
            throw Object.assign(new Error(`Filename "${name}" already exists. Choose another name.`), { status: 409 });
          }
          const rand = crypto.randomBytes(2).toString("hex");
          const dot = name.lastIndexOf(".");
          name = dot > 0 ? `${name.slice(0, dot)}_${rand}${name.slice(dot)}` : `${name}_${rand}`;
          continue;
        }
        // Release asset cap hit; break to roll to next overflow release
        break;
      }

      if (attempt < 2 && (up.status >= 500 || up.status === 429)) {
        await new Promise((r) => setTimeout(r, 1500 * (attempt + 1)));
        continue;
      }
      throw new Error(`Storage commit failed (HTTP ${up.status}).`);
    }
  }
  throw new Error("Storage bucket allocation failed.");
}

async function commitSession(session) {
  try {
    if (session.fd) {
      await session.fd.close();
      session.fd = null;
    }

    const st = await fsp.stat(session.filePath);
    if (st.size !== session.totalSize) {
      throw new Error(`Incomplete file on relay (${st.size}/${session.totalSize} bytes).`);
    }

    const contentType = inferMime(session.filename, session.contentType);
    const origin = session.origin || "https://asllm.vercel.app";
    const totalSize = session.totalSize;

    if (session.target === "cdn") {
      let { filename, isCustom } = buildUniqueName(session.filename, session.customName);

      const getCdnRel = (idx) => {
        const tag = idx === 0 ? "cdn" : `cdn-c${idx}`;
        const label = idx === 0 ? "AS Cloud CDN" : `AS Cloud CDN (${idx})`;
        return getOrCreateRelease(CDN_REPO, tag, label, true);
      };

      if (totalSize <= SINGLE_ASSET_LIMIT) {
        const res = await uploadWithRetry({
          repo: CDN_REPO,
          getReleaseForIdx: getCdnRel,
          startIdx: 0,
          assetName: filename,
          filePath: session.filePath,
          start: 0,
          end: totalSize - 1,
          contentType,
          isCustom,
          session,
          baseCommitted: 0,
        });
        session.state = "done";
        session.committedBytes = totalSize;
        session.result = {
          success: true,
          id: res.asset.id,
          filename: res.finalName,
          size: Number(res.asset.size || totalSize),
          contentType,
          chunked: false,
          cdnUrl: `${origin}/c/${encodeURIComponent(res.finalName)}`,
          createdAt: res.asset.created_at || new Date().toISOString(),
        };
      } else {
        // Macro-segments of 1.90 GiB (just 2-6 assets even for huge files!)
        const count = Math.ceil(totalSize / SINGLE_ASSET_LIMIT);
        const uid = crypto.randomBytes(5).toString("hex");
        const parts = [];
        let baseCommitted = 0;

        for (let i = 0; i < count; i++) {
          const sOff = i * SINGLE_ASSET_LIMIT;
          const eOff = Math.min(totalSize, sOff + SINGLE_ASSET_LIMIT) - 1;
          const partName = `aspart_${uid}_${String(i).padStart(4, "0")}`;
          const res = await uploadWithRetry({
            repo: CDN_REPO,
            getReleaseForIdx: (idx) => {
              const tag = idx === 0 ? "chunks" : `chunks-m${idx}`;
              return getOrCreateRelease(CDN_REPO, tag, `AS Cloud CDN Segments (${tag})`, true);
            },
            startIdx: 0,
            assetName: partName,
            filePath: session.filePath,
            start: sOff,
            end: eOff,
            contentType: "application/octet-stream",
            isCustom: false,
            session,
            baseCommitted,
          });
          baseCommitted += eOff - sOff + 1;
          parts.push({ name: res.finalName, id: res.asset.id, size: eOff - sOff + 1, bucketTag: res.bucketTag });
        }

        const primaryRel = await getCdnRel(0);
        const manifest = {
          version: 1,
          filename,
          size: totalSize,
          contentType,
          chunked: true,
          parts,
          createdAt: new Date().toISOString(),
        };
        const mUp = await uploadBufferToRelease(
          CDN_REPO,
          primaryRel.id,
          `${filename}.ascdn`,
          Buffer.from(JSON.stringify(manifest), "utf8"),
          "application/json"
        );
        if (mUp.status < 200 || mUp.status >= 300 || !mUp.json?.id) {
          throw new Error(`Failed to finalize CDN manifest (HTTP ${mUp.status}).`);
        }

        session.state = "done";
        session.committedBytes = totalSize;
        session.result = {
          success: true,
          id: mUp.json.id,
          filename,
          size: totalSize,
          contentType,
          chunked: true,
          cdnUrl: `${origin}/c/${encodeURIComponent(filename)}`,
          createdAt: mUp.json.created_at || manifest.createdAt,
        };
      }
      return;
    }

    // TARGET: DRIVE
    const owner = cleanUser(session.owner);
    if (!owner) throw new Error("Missing Drive account owner.");
    const usage = await computeDriveUsage(owner);
    if (usage.usedBytes + totalSize > DRIVE_QUOTA_BYTES) {
      throw Object.assign(new Error("100 GB per-account storage limit exceeded."), { status: 413 });
    }
    const startIdx = usage.buckets.length ? usage.buckets[usage.buckets.length - 1].idx : 0;

    const getDriveRel = (idx) => {
      const tag = idx === 0 ? `drive-${owner}` : `drive-${owner}-c${idx}`;
      const label = idx === 0 ? `AS Drive (@${owner})` : `AS Drive (@${owner} • ${idx})`;
      return getOrCreateRelease(DRIVE_REPO, tag, label, true);
    };

    const shareId = await generateUniqueShareId();
    const safeName = sanitizeFilename(session.filename);
    const folder = sanitizeFolder(session.folder);
    const isPublic = session.isPublic !== false;
    const now = new Date().toISOString();
    let record;

    if (totalSize <= SINGLE_ASSET_LIMIT) {
      const assetName = `drv_${shareId}_${safeName}`.slice(0, 120);
      const res = await uploadWithRetry({
        repo: DRIVE_REPO,
        getReleaseForIdx: getDriveRel,
        startIdx,
        assetName,
        filePath: session.filePath,
        start: 0,
        end: totalSize - 1,
        contentType,
        isCustom: false,
        session,
        baseCommitted: 0,
      });

      record = {
        shareId,
        owner,
        ownerTag: `drive-${owner}`,
        bucketTag: res.bucketTag,
        name: safeName,
        size: Number(res.asset.size || totalSize),
        contentType,
        folder,
        isPublic,
        chunked: false,
        assetId: res.asset.id,
        assetName: res.finalName,
        manifestName: `${shareId}.asdrive`,
        manifestAssetId: null,
        parts: null,
        createdAt: now,
        updatedAt: now,
      };
    } else {
      const count = Math.ceil(totalSize / SINGLE_ASSET_LIMIT);
      const uid = crypto.randomBytes(5).toString("hex");
      const parts = [];
      let baseCommitted = 0;

      for (let i = 0; i < count; i++) {
        const sOff = i * SINGLE_ASSET_LIMIT;
        const eOff = Math.min(totalSize, sOff + SINGLE_ASSET_LIMIT) - 1;
        const partName = `dpart_${uid}_${String(i).padStart(4, "0")}.bin`;
        const res = await uploadWithRetry({
          repo: DRIVE_REPO,
          getReleaseForIdx: getDriveRel,
          startIdx,
          assetName: partName,
          filePath: session.filePath,
          start: sOff,
          end: eOff,
          contentType: "application/octet-stream",
          isCustom: false,
          session,
          baseCommitted,
        });
        baseCommitted += eOff - sOff + 1;
        parts.push({ index: i, id: res.asset.id, name: res.finalName, size: eOff - sOff + 1, bucketTag: res.bucketTag });
      }

      record = {
        shareId,
        owner,
        ownerTag: `drive-${owner}`,
        bucketTag: parts[0].bucketTag,
        name: safeName,
        size: totalSize,
        contentType,
        folder,
        isPublic,
        chunked: true,
        assetId: null,
        assetName: null,
        manifestName: `${shareId}.asdrive`,
        manifestAssetId: null,
        parts,
        createdAt: now,
        updatedAt: now,
      };
    }

    const mRel = await getDriveRel(startIdx);
    const mUp = await uploadBufferToRelease(
      DRIVE_REPO,
      mRel.id,
      record.manifestName,
      Buffer.from(JSON.stringify(record), "utf8"),
      "application/json"
    );
    if (mUp.status < 200 || mUp.status >= 300 || !mUp.json?.id) {
      throw new Error(`Failed to commit Drive manifest (HTTP ${mUp.status}).`);
    }
    record.manifestAssetId = mUp.json.id;

    // Commit share index record in shares/<shareId>.json
    const sRes = await fetch(
      `https://api.github.com/repos/${OWNER}/${DRIVE_REPO}/contents/shares/${encodeURIComponent(shareId)}.json`,
      {
        method: "PUT",
        headers: ghHeaders({ "Content-Type": "application/json" }),
        body: JSON.stringify({
          message: `Create drive share ${shareId}`,
          content: Buffer.from(JSON.stringify(record), "utf8").toString("base64"),
        }),
      }
    );
    if (!sRes.ok) {
      await deleteAsset(DRIVE_REPO, record.manifestAssetId);
      if (record.assetId) await deleteAsset(DRIVE_REPO, record.assetId);
      if (Array.isArray(record.parts)) {
        await Promise.all(record.parts.map((p) => deleteAsset(DRIVE_REPO, p.id)));
      }
      throw new Error(`Failed to save Drive share index (HTTP ${sRes.status}).`);
    }

    session.state = "done";
    session.committedBytes = totalSize;
    session.result = {
      success: true,
      file: {
        shareId,
        name: record.name,
        size: record.size,
        contentType: record.contentType,
        folder: record.folder,
        isPublic: record.isPublic,
        owner: record.owner,
        isOwner: true,
        chunked: record.chunked,
        createdAt: record.createdAt,
        updatedAt: record.updatedAt,
        shareUrl: `${origin}/d/${encodeURIComponent(shareId)}`,
        streamUrl: `/api/upload?action=drive_stream&id=${encodeURIComponent(shareId)}`,
        downloadUrl: `/api/upload?action=drive_stream&id=${encodeURIComponent(shareId)}&download=1`,
      },
      usedBytes: usage.usedBytes + totalSize,
      quotaBytes: DRIVE_QUOTA_BYTES,
    };
  } catch (err) {
    session.state = "error";
    session.error = err.message || "Storage commit failed.";
  } finally {
    await cleanupSession(session.id, false);
  }
}

async function generateUniqueShareId() {
  for (let i = 0; i < 6; i++) {
    const id = crypto.randomBytes(6).toString("base64url");
    const r = await fetch(
      `https://api.github.com/repos/${OWNER}/${DRIVE_REPO}/contents/shares/${encodeURIComponent(id)}.json`,
      { headers: ghHeaders() }
    );
    if (r.status === 404) return id;
  }
  return `${crypto.randomBytes(4).toString("base64url")}${Date.now().toString(36).slice(-3)}`;
}

// Janitor: drop stale sessions > 90m old
setInterval(async () => {
  const now = Date.now();
  for (const [id, s] of sessions.entries()) {
    const maxAge = s.state === "done" || s.state === "error" ? 15 * 60 * 1000 : 90 * 60 * 1000;
    if (now - s.updatedAt > maxAge && s.state !== "committing") {
      await cleanupSession(id, true);
    }
  }
}, 5 * 60 * 1000).unref();

const server = http.createServer(async (req, res) => {
  try {
    if (req.method === "OPTIONS") {
      applyCors(req, res);
      res.writeHead(204);
      return res.end();
    }

    const url = new URL(req.url || "/", `http://${req.headers.host || "localhost"}`);
    const pathname = url.pathname;

    if (req.method === "GET" && pathname === "/health") {
      const freeDiskBytes = await getFreeDiskBytes();
      return sendJson(req, res, 200, {
        ok: true,
        draining,
        uptimeSec: Math.floor((Date.now() - startedAt) / 1000),
        activeSessions: sessions.size,
        freeDiskBytes,
        maxSingleAssetBytes: SINGLE_ASSET_LIMIT,
      });
    }

    const ticket = verifyTicket(req);
    if (!ticket) {
      return sendJson(req, res, 401, { error: "Invalid or expired upload ticket." });
    }

    // 1. Initialize resumable upload session
    if (req.method === "POST" && pathname === "/init") {
      if (draining) {
        return sendJson(req, res, 503, { error: "Upload engine restarting, please retry in a moment." });
      }
      const body = await readJsonBody(req);
      const totalSize = Number(body.totalSize ?? ticket.totalSize ?? 0);
      if (!Number.isFinite(totalSize) || totalSize <= 0) {
        return sendJson(req, res, 400, { error: "Valid totalSize is required." });
      }
      if (ticket.maxBytes && totalSize > Number(ticket.maxBytes)) {
        return sendJson(req, res, 413, { error: "File exceeds permitted storage limit." });
      }

      const freeDisk = await getFreeDiskBytes();
      if (totalSize + 512 * 1024 * 1024 > freeDisk) {
        return sendJson(req, res, 507, { error: "Upload engine temporarily out of buffer space. Try again shortly." });
      }

      const sessionId = crypto.randomBytes(12).toString("base64url");
      const filePath = path.join(TMP_DIR, `${sessionId}.part`);
      const fd = await fsp.open(filePath, "w+");
      try { await fd.truncate(totalSize); } catch {} // Sparse pre-allocation avoids extent locking under parallel pwrite

      const chunkSize = totalSize > 120 * 1024 * 1024
        ? 12 * 1024 * 1024
        : totalSize > 25 * 1024 * 1024
        ? 8 * 1024 * 1024
        : 4 * 1024 * 1024;
      const concurrency = totalSize > 25 * 1024 * 1024 ? 6 : 4;
      const session = {
        id: sessionId,
        target: ticket.target,
        owner: ticket.owner || "",
        filename: String(body.filename || ticket.filename || "file.bin"),
        customName: String(body.customName || ticket.customName || ""),
        contentType: String(body.contentType || ticket.contentType || "application/octet-stream"),
        folder: String(body.folder || ticket.folder || "Root"),
        isPublic: body.isPublic !== undefined ? Boolean(body.isPublic) : ticket.isPublic !== false,
        origin: ticket.origin || "https://asllm.vercel.app",
        totalSize,
        filePath,
        fd,
        ranges: [],
        receivedBytes: 0,
        committedBytes: 0,
        state: "uploading",
        error: null,
        result: null,
        updatedAt: Date.now(),
      };
      sessions.set(sessionId, session);

      return sendJson(req, res, 200, {
        ok: true,
        sessionId,
        chunkSize,
        concurrency,
        receivedBytes: 0,
        totalSize,
      });
    }

    // 2. Idempotent pwrite chunk upload (zero RAM bloat, safe retry!)
    const upMatch = pathname.match(/^\/upload\/([A-Za-z0-9_-]{8,40})$/);
    if ((req.method === "PUT" || req.method === "PATCH") && upMatch) {
      const sessionId = upMatch[1];
      const session = sessions.get(sessionId);
      if (!session || session.state !== "uploading" || !session.fd) {
        return sendJson(req, res, 404, { error: "Upload session not found or already closed." });
      }
      if (session.target !== ticket.target || (session.owner && session.owner !== (ticket.owner || ""))) {
        return sendJson(req, res, 403, { error: "Ticket mismatch for upload session." });
      }

      const offset = parseInt(String(url.searchParams.get("offset") || "0"), 10);
      if (!Number.isFinite(offset) || offset < 0 || offset >= session.totalSize) {
        return sendJson(req, res, 400, { error: "Invalid byte offset." });
      }

      let written = 0;
      try {
        await new Promise((resolve, reject) => {
          let writePos = offset;
          let pending = [];
          let pendingBytes = 0;
          let inFlightWrites = 0;
          let flushChain = Promise.resolve();
          let aborted = false;

          const enqueueFlush = (force = false) => {
            if (!pendingBytes || (!force && pendingBytes < WRITE_BATCH_BYTES)) return;
            const batchBuf = pending.length === 1 ? pending[0] : Buffer.concat(pending, pendingBytes);
            const pos = writePos;
            writePos += batchBuf.length;
            pending = [];
            pendingBytes = 0;
            inFlightWrites++;
            if (inFlightWrites >= 3) req.pause();
            flushChain = flushChain
              .then(() => session.fd.write(batchBuf, 0, batchBuf.length, pos))
              .then(() => {
                inFlightWrites = Math.max(0, inFlightWrites - 1);
                if (!aborted && inFlightWrites < 2) req.resume();
              })
              .catch((err) => {
                aborted = true;
                req.destroy();
                reject(err);
              });
          };

          req.on("data", (buf) => {
            if (aborted) return;
            written += buf.length;
            if (written > MAX_CHUNK_BYTES || offset + written > session.totalSize) {
              aborted = true;
              req.destroy();
              return reject(Object.assign(new Error("Chunk exceeds bounds."), { status: 413 }));
            }
            pending.push(buf);
            pendingBytes += buf.length;
            enqueueFlush(false);
          });
          req.on("end", () => {
            if (aborted) return;
            enqueueFlush(true);
            flushChain.then(resolve, reject);
          });
          req.on("error", (err) => {
            aborted = true;
            reject(err);
          });
        });
      } catch (err) {
        return sendJson(req, res, err.status || 400, { error: err.message || "Chunk write interrupted." });
      }

      if (written > 0) {
        session.ranges = mergeRanges([...session.ranges, [offset, offset + written]]);
        session.receivedBytes = sumRanges(session.ranges);
        session.updatedAt = Date.now();
      }

      return sendJson(req, res, 200, {
        ok: true,
        offset,
        written,
        receivedBytes: session.receivedBytes,
        totalSize: session.totalSize,
        completed: session.receivedBytes === session.totalSize,
      });
    }

    // 3. Finalize asynchronously (avoids 524 proxy timeout on large 1-2 GB commits!)
    if (req.method === "POST" && pathname === "/complete") {
      const body = await readJsonBody(req);
      const sessionId = String(body.sessionId || "").trim();
      const session = sessions.get(sessionId);
      if (!session) {
        return sendJson(req, res, 404, { error: "Upload session not found." });
      }
      if (session.target !== ticket.target || (session.owner && session.owner !== (ticket.owner || ""))) {
        return sendJson(req, res, 403, { error: "Ticket mismatch." });
      }
      if (session.state === "committing" || session.state === "done") {
        return sendJson(req, res, session.state === "done" ? 200 : 202, {
          ok: true,
          state: session.state,
          committedBytes: session.committedBytes,
          totalSize: session.totalSize,
          result: session.result,
        });
      }
      const missing = missingRanges(session.ranges, session.totalSize);
      if (missing.length > 0) {
        return sendJson(req, res, 409, {
          error: "Upload incomplete. Resume missing byte ranges.",
          receivedBytes: session.receivedBytes,
          totalSize: session.totalSize,
          missingRanges: missing,
        });
      }

      session.state = "committing";
      session.updatedAt = Date.now();
      commitSession(session); // async background stream to release asset

      return sendJson(req, res, 202, {
        ok: true,
        state: "committing",
        sessionId,
        totalSize: session.totalSize,
      });
    }

    // 4. Status polling (also returns missingRanges for resume!)
    const stMatch = pathname.match(/^\/status\/([A-Za-z0-9_-]{8,40})$/);
    if (req.method === "GET" && stMatch) {
      const session = sessions.get(stMatch[1]);
      if (!session) return sendJson(req, res, 404, { error: "Session not found." });
      if (session.target !== ticket.target || (session.owner && session.owner !== (ticket.owner || ""))) {
        return sendJson(req, res, 403, { error: "Ticket mismatch." });
      }
      return sendJson(req, res, 200, {
        ok: true,
        state: session.state,
        receivedBytes: session.receivedBytes,
        committedBytes: session.committedBytes,
        totalSize: session.totalSize,
        missingRanges: session.state === "uploading" ? missingRanges(session.ranges, session.totalSize) : [],
        error: session.error,
        result: session.result,
      });
    }

    // 5. Cancel/delete temp upload
    if (req.method === "DELETE" && upMatch) {
      await cleanupSession(upMatch[1], true);
      return sendJson(req, res, 200, { ok: true });
    }

    return sendJson(req, res, 404, { error: "Not found." });
  } catch (err) {
    return sendJson(req, res, err.status || 500, { error: err.message || "Relay error." });
  }
});

server.requestTimeout = 0;
server.headersTimeout = 120000;
server.keepAliveTimeout = 65000;

server.listen(PORT, "127.0.0.1", () => {
  console.log(`AS Upload Relay listening on http://127.0.0.1:${PORT}`);
});
