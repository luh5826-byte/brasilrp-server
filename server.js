const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = parseInt(process.env.PORT || '8080', 10);
const MAX_PLAYERS = parseInt(process.env.MAX_PLAYERS || '64', 10);
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || 'brasilrp2026';
const GH_BACKUP_TOKEN = (process.env.GH_BACKUP_TOKEN || '').trim();
const GH_BACKUP_REPO = (process.env.GH_BACKUP_REPO || 'luh5826-byte/brasilrp-data').trim();
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const STATS_FILE = path.join(DATA_DIR, 'stats.json');
const ADMIN_HTML_FILE = path.join(__dirname, 'admin.html');
const RADAR_LC_IMG_FILE = path.join(__dirname, 'radar_lc.jpg');
const REC_ADMIN_HTML_FILE = path.join(__dirname, 'rec_admin.html');
const MISIDE_ADMIN_HTML_FILE = path.join(__dirname, 'miside_admin.html');
const RODOCAM_ADMIN_HTML_FILE = path.join(__dirname, 'rodocam_admin.html');
const MBM_ADMIN_HTML_FILE = path.join(__dirname, 'mbm_admin.html');
const MBM_PAGE_HTML_FILE = path.join(__dirname, 'mbm_page.html');

// Sessoes de admin em memoria: token -> expiresAt
const adminSessions = new Map();
const SESSION_TTL_MS = 24 * 60 * 60 * 1000;

// Jogadores conectados via WebSocket: id -> playerObj
const players = new Map();
// Jogadores online no jogo REC PT-BR (via heartbeat HTTP): deviceId -> recPlayerObj
const recOnline = new Map();
const REC_ONLINE_TTL_MS = 75 * 1000;
// Jogadores online no jogo MiSide PT-BR/ES (via heartbeat HTTP): deviceId -> misidePlayerObj
const misideOnline = new Map();
const MISIDE_ONLINE_TTL_MS = 90 * 1000;
// Motoristas online no app RodoCam (via telemetria HTTP): clientKey -> rodocamClientObj
const rodocamOnline = new Map();
const RODOCAM_ONLINE_TTL_MS = 5 * 60 * 1000;
const mbmOnline = new Map();
const MBM_ONLINE_TTL_MS = 90 * 1000;
// Rate-limit anti-spam de alertas RodoCam por IP e cache de POIs (6h)
const rodocamReportRateLimit = new Map();
const rodocamPoiCache = new Map();
const RODOCAM_POI_CACHE_TTL_MS = 6 * 60 * 60 * 1000;
let nextId = 1;
let _ghDownloadsCache = { count: 0, fetchedAt: 0, fetching: false };

function refreshGithubDownloads() {
  const now = Date.now();
  if (_ghDownloadsCache.fetching || (now - _ghDownloadsCache.fetchedAt) < 10 * 60 * 1000) return;
  _ghDownloadsCache.fetching = true;
  try {
    const req = https.get({
      hostname: 'api.github.com',
      path: '/repos/luh5826-byte/brasilrp-updates/releases?per_page=30',
      headers: { 'User-Agent': 'BrasilRP-Server/1.0', 'Accept': 'application/vnd.github+json' }
    }, (res) => {
      let data = '';
      res.on('data', (c) => { data += c; });
      res.on('end', () => {
        _ghDownloadsCache.fetching = false;
        _ghDownloadsCache.fetchedAt = Date.now();
        try {
          const list = JSON.parse(data);
          if (Array.isArray(list)) {
            let total = 0;
            for (const rel of list) {
              for (const asset of (rel.assets || [])) {
                if (/\.apk$/i.test(asset.name || '')) total += (asset.download_count || 0);
              }
            }
            if (total > 0) _ghDownloadsCache.count = total;
          }
        } catch (_) {}
      });
    });
    req.on('error', () => { _ghDownloadsCache.fetching = false; });
    req.setTimeout(5000, () => { try { req.destroy(); } catch (_) {} _ghDownloadsCache.fetching = false; });
  } catch (_) {
    _ghDownloadsCache.fetching = false;
  }
}
refreshGithubDownloads();

function createDefaultMisideStore() {
  return {
    totals: {
      sessions: 0,
      peakOnline: 0,
      peakOnlineAt: null,
      otaUpdates: 0,
      apkUpdates: 0,
      telegramClicks: 0
    },
    users: {},
    daily: {},
    recentEvents: [],
    latestPush: null,
    bonuses: [],
    accounts: {},
    cloudSaves: {},
    commands: [],
    otaConfig: {
      patch_version: 1,
      version_name: '1.0.3-ptbr-es-p1',
      patch_url: 'https://raw.githubusercontent.com/luh5826-byte/brasilrp-updates/main/miside_ota/patch_v1.zip',
      patch_sha256: '52bae67b54b705e18883934634326e4bbd636cd6a7817a69a705808545c7d1d0',
      changelog: 'Base inicial PT-BR e Espanhol + OTA + Push nativo.',
      apk_version_code: 7,
      apk_version_name: '1.0.7-ptbr-es',
      apk_url: 'https://github.com/luh5826-byte/brasilrp-updates/releases/download/miside-v1.0.7/MiSide_PTBR_ES_DeveSerBug_Final.apk',
      apk_sha256: 'aff110c5afc66bd41cf397d52fb1c0e43d6915faea58a565c43a7499f6c41bd0',
      apk_changelog: 'Pula o lobby direto para a última cena salva; bônus e avisos aparecem ao voltar ao jogo com status Visto no painel.',
      apk_mandatory: false
    }
  };
}

function createDefaultRecStore() {
  return {
    totals: {
      sessions: 0,
      peakOnline: 0,
      peakOnlineAt: null,
      otaUpdates: 0,
      telegramClicks: 0,
      bugReports: 0
    },
    users: {},
    daily: {},
    recentEvents: [],
    bugReports: [],
    latestPush: null
  };
}

function fmtRecDurMs(ms) {
  const sec = Math.max(0, Math.floor((ms || 0) / 1000));
  const m = Math.floor(sec / 60);
  const s = sec % 60;
  return m > 0 ? `${m}m ${s}s` : `${s}s`;
}

function pruneRecOnline(now) {
  if (!store.rec) return;
  const rec = store.rec;
  let changed = false;
  for (const [did, p] of recOnline.entries()) {
    if (now - p.lastPingAt > REC_ONLINE_TTL_MS) {
      recOnline.delete(did);
      const durMs = Math.max(0, (p.lastPingAt || now) - (p.firstConnectedAt || now));
      const u = rec.users[did];
      if (u) {
        u.lastExitAt = now;
        u.totalPlayMs = (u.totalPlayMs || 0) + durMs;
        if (p.scene) u.lastScene = p.scene;
        if (p.timeline) u.lastTimeline = p.timeline;
      }
      if (!Array.isArray(rec.recentEvents)) rec.recentEvents = [];
      rec.recentEvents.unshift({
        ts: now,
        type: 'Saída',
        detail: `${p.device} saiu do jogo (ficou ${fmtRecDurMs(durMs)} • cena: ${p.scene || '-'})`
      });
      if (rec.recentEvents.length > 150) rec.recentEvents.length = 150;
      changed = true;
    }
  }
  if (changed) markDirty();
}

function createDefaultRodocamStore() {
  return {
    totals: {
      opens: 0,
      otaChecks: 0,
      peakOnline: 0,
      peakOnlineAt: null
    },
    users: {},
    recentEvents: [],
    reports: [],
    otaConfig: {
      versionCode: 8,
      versionName: '1.0.7',
      mandatory: false,
      changelog: 'Pré-visualização de rotas alternativas com tempo estimado e chegada, alertas funcionais com aviso de proximidade e compatibilidade do caminhão, sistema completo de voz (trajeto, tempo, alertas e modos de voz) e OTA integrado ao painel online.',
      apkUrl: 'https://github.com/luh5826-byte/brasilrp-updates/releases/download/rodocam-v1.0.7/RodoCam-v1.0.7-arm64.apk',
      sha256: ''
    }
  };
}

// Estado persistente de analytics e usuarios
function createDefaultStore() {
  return {
    createdAt: Date.now(),
    totals: {
      pageViews: 0,
      downloadClicks: 0,
      shareClicks: 0,
      gameSessions: 0,
      chatMessages: 0,
      peakOnline: 0,
      peakOnlineAt: null
    },
    uniqueVisitors: {}, // visitorId -> { id, firstSeen, lastSeen, visits, downloads, shares, device, os, browser, referrer, ip, screen }
    users: {},          // userKey -> { key, name, namesHistory, firstSeen, lastSeen, sessions, totalPlaytimeSec, lastDevice, lastOs, lastVersion, lastOta, lastIp, messagesSent, maxSpeed }
    daily: {},          // YYYY-MM-DD -> { pageViews, downloads, shares, gameSessions, peakOnline, uniqueVisitors: [], uniquePlayers: [] }
    hourly: {},         // YYYY-MM-DDTHH -> { pageViews, downloads, gameSessions, peakOnline }
    referrers: {},      // host -> count
    devices: {},        // OS -> count
    recentChats: [],    // [{ ts, from, name, text, scope }]
    recentEvents: [],   // [{ ts, type, label, detail, ip }]
    crashReports: [],   // [{ ts, deviceId, playerName, appVersion, device, os, gpu, ramGb, cpuCores, screen, network, cause, reason, stack, context }]
    antiCheatAlerts: [], // [{ ts, deviceId, playerName, type, severity, detail, ip }]
    shopState: {},      // deviceId -> { lastDailyDate, streak, rewardDay, rewardCountToday, lastRewardAt }
    deviceSignatures: {}, // sigHash -> BRP-XXXXXX
    latestPush: null,   // { id, title, body, ts }
    latestNativePush: null, // { id, title, body, ts } - notificacao nativa Android (barra de notificacoes)
    bonuses: [],        // [{ id, targetDeviceId, amount, xp, reason, ts, claimedBy, seenDetails }]
    bans: [],           // [{ id, target, name, reason, ts }]
    maintenance: { enabled: false, message: 'Servidor em manutenção rápida. Voltamos em instantes!' },
    rec: createDefaultRecStore(),
    miside: createDefaultMisideStore(),
    rodocam: createDefaultRodocamStore()
  };
}

let store = createDefaultStore();
let storeDirty = false;

function loadStore() {
  try {
    if (!fs.existsSync(DATA_DIR)) fs.mkdirSync(DATA_DIR, { recursive: true });
    if (fs.existsSync(STATS_FILE)) {
      const parsed = JSON.parse(fs.readFileSync(STATS_FILE, 'utf8'));
      store = Object.assign(createDefaultStore(), parsed);
      store.totals = Object.assign(createDefaultStore().totals, parsed.totals || {});
      store.rec = Object.assign(createDefaultRecStore(), parsed.rec || {});
      store.rec.totals = Object.assign(createDefaultRecStore().totals, (parsed.rec && parsed.rec.totals) || {});
      store.miside = Object.assign(createDefaultMisideStore(), parsed.miside || {});
      store.miside.totals = Object.assign(createDefaultMisideStore().totals, (parsed.miside && parsed.miside.totals) || {});
      store.miside.otaConfig = Object.assign(createDefaultMisideStore().otaConfig, (parsed.miside && parsed.miside.otaConfig) || {});
      if ((store.miside.otaConfig.apk_version_code || 0) < 7) {
        const defOta = createDefaultMisideStore().otaConfig;
        store.miside.otaConfig.apk_version_code = defOta.apk_version_code;
        store.miside.otaConfig.apk_version_name = defOta.apk_version_name;
        store.miside.otaConfig.apk_url = defOta.apk_url;
        store.miside.otaConfig.apk_sha256 = defOta.apk_sha256;
        store.miside.otaConfig.apk_changelog = defOta.apk_changelog;
      }
      if (!Array.isArray(store.miside.bonuses)) store.miside.bonuses = [];
      if (!store.miside.accounts || typeof store.miside.accounts !== 'object') store.miside.accounts = {};
      if (!store.miside.cloudSaves || typeof store.miside.cloudSaves !== 'object') store.miside.cloudSaves = {};
      if (!Array.isArray(store.miside.commands)) store.miside.commands = [];
      store.rodocam = Object.assign(createDefaultRodocamStore(), parsed.rodocam || {});
      store.rodocam.totals = Object.assign(createDefaultRodocamStore().totals, (parsed.rodocam && parsed.rodocam.totals) || {});
      store.rodocam.otaConfig = Object.assign(createDefaultRodocamStore().otaConfig, (parsed.rodocam && parsed.rodocam.otaConfig) || {});
      console.log('[BrasilRP Server] Estatisticas carregadas de', STATS_FILE);
    }
  } catch (err) {
    console.error('[BrasilRP Server] Falha ao carregar stats.json:', err.message);
  }
}

function saveStoreNow() {
  try {
    if (!fs.existsSync(DATA_DIR)) fs.mkdirSync(DATA_DIR, { recursive: true });
    const tmpFile = STATS_FILE + '.tmp';
    fs.writeFileSync(tmpFile, JSON.stringify(store), 'utf8');
    fs.renameSync(tmpFile, STATS_FILE);
    storeDirty = false;
    ghDirty = true;
  } catch (err) {
    console.error('[BrasilRP Server] Falha ao salvar stats.json:', err.message);
  }
}

function markDirty() {
  storeDirty = true;
  ghDirty = true;
}

// --- Backup Persistente no GitHub Privado (sobrevive a deploys/reinicios do Render) ---
let ghDirty = false;
let ghSyncInFlight = false;
const ghShaCache = new Map();
const ghSaveQueue = new Set();
const ghSyncStatus = {
  enabled: !!GH_BACKUP_TOKEN,
  repo: GH_BACKUP_REPO,
  lastPushAt: 0,
  lastRestoreAt: 0,
  lastError: ''
};

function ghApiRequest(method, apiPath, bodyObj = null) {
  return new Promise((resolve, reject) => {
    if (!GH_BACKUP_TOKEN) return reject(new Error('GH_BACKUP_TOKEN ausente'));
    const bodyStr = bodyObj ? JSON.stringify(bodyObj) : null;
    const req = https.request({
      hostname: 'api.github.com',
      path: apiPath,
      method,
      timeout: 15000,
      headers: {
        'Authorization': `token ${GH_BACKUP_TOKEN}`,
        'Accept': 'application/vnd.github+json',
        'User-Agent': 'BrasilRP-Backup',
        ...(bodyStr ? { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(bodyStr) } : {})
      }
    }, (res) => {
      const chunks = [];
      res.on('data', (c) => chunks.push(c));
      res.on('end', () => {
        const raw = Buffer.concat(chunks).toString('utf8');
        let parsed = null;
        try { parsed = raw ? JSON.parse(raw) : null; } catch (_) {}
        resolve({ status: res.statusCode, data: parsed, raw });
      });
    });
    req.on('error', reject);
    req.on('timeout', () => { req.destroy(new Error('GitHub API timeout')); });
    if (bodyStr) req.write(bodyStr);
    req.end();
  });
}

async function ghGetFile(relPath) {
  const r = await ghApiRequest('GET', `/repos/${GH_BACKUP_REPO}/contents/${relPath}`);
  if (r.status === 404) return null;
  if (r.status !== 200 || !r.data) throw new Error(`GitHub GET ${relPath} HTTP ${r.status}`);
  if (r.data.sha) ghShaCache.set(relPath, r.data.sha);
  const contentStr = r.data.content
    ? Buffer.from(String(r.data.content).replace(/\n/g, ''), 'base64').toString('utf8')
    : '';
  return { sha: r.data.sha, contentStr };
}

async function ghPutFile(relPath, contentStr, message) {
  let sha = ghShaCache.get(relPath);
  if (!sha) {
    const existing = await ghGetFile(relPath).catch(() => null);
    if (existing && existing.sha) sha = existing.sha;
  }
  const payload = {
    message,
    content: Buffer.from(contentStr, 'utf8').toString('base64'),
    ...(sha ? { sha } : {})
  };
  let r = await ghApiRequest('PUT', `/repos/${GH_BACKUP_REPO}/contents/${relPath}`, payload);
  if (r.status === 409) {
    ghShaCache.delete(relPath);
    const existing = await ghGetFile(relPath).catch(() => null);
    if (existing && existing.sha) payload.sha = existing.sha;
    r = await ghApiRequest('PUT', `/repos/${GH_BACKUP_REPO}/contents/${relPath}`, payload);
  }
  if (r.status !== 200 && r.status !== 201) {
    throw new Error(`GitHub PUT ${relPath} HTTP ${r.status}`);
  }
  if (r.data && r.data.content && r.data.content.sha) {
    ghShaCache.set(relPath, r.data.content.sha);
  }
}

function mergeParsedIntoStore(parsed) {
  if (!parsed || typeof parsed !== 'object') return;
  const def = createDefaultStore();
  store = Object.assign(def, parsed);
  store.totals = Object.assign(def.totals, parsed.totals || {});
  store.rec = Object.assign(createDefaultRecStore(), parsed.rec || {});
  store.rec.totals = Object.assign(createDefaultRecStore().totals, (parsed.rec && parsed.rec.totals) || {});
  store.miside = Object.assign(createDefaultMisideStore(), parsed.miside || {});
  store.miside.totals = Object.assign(createDefaultMisideStore().totals, (parsed.miside && parsed.miside.totals) || {});
  store.miside.otaConfig = Object.assign(createDefaultMisideStore().otaConfig, (parsed.miside && parsed.miside.otaConfig) || {});
  if ((store.miside.otaConfig.apk_version_code || 0) < 7) {
    const defOta = createDefaultMisideStore().otaConfig;
    store.miside.otaConfig.apk_version_code = defOta.apk_version_code;
    store.miside.otaConfig.apk_version_name = defOta.apk_version_name;
    store.miside.otaConfig.apk_url = defOta.apk_url;
    store.miside.otaConfig.apk_sha256 = defOta.apk_sha256;
    store.miside.otaConfig.apk_changelog = defOta.apk_changelog;
  }
  if (!Array.isArray(store.miside.bonuses)) store.miside.bonuses = [];
  if (!store.miside.accounts || typeof store.miside.accounts !== 'object') store.miside.accounts = {};
  if (!store.miside.cloudSaves || typeof store.miside.cloudSaves !== 'object') store.miside.cloudSaves = {};
  if (!Array.isArray(store.miside.commands)) store.miside.commands = [];
  store.rodocam = Object.assign(createDefaultRodocamStore(), parsed.rodocam || {});
  store.rodocam.totals = Object.assign(createDefaultRodocamStore().totals, (parsed.rodocam && parsed.rodocam.totals) || {});
  store.rodocam.otaConfig = Object.assign(createDefaultRodocamStore().otaConfig, (parsed.rodocam && parsed.rodocam.otaConfig) || {});
}

async function restoreFromGithub() {
  if (!GH_BACKUP_TOKEN) return;
  try {
    const f = await ghGetFile('stats.json');
    if (f && f.contentStr) {
      const parsed = JSON.parse(f.contentStr);
      const liveMisideUsers = (store.miside && store.miside.users) || {};
      mergeParsedIntoStore(parsed);
      Object.assign(store.miside.users, liveMisideUsers);
      saveStoreNow();
      ghDirty = false;
    }
    const dirRes = await ghApiRequest('GET', `/repos/${GH_BACKUP_REPO}/contents/miside_saves`);
    if (dirRes.status === 200 && Array.isArray(dirRes.data)) {
      const savesDir = path.join(DATA_DIR, 'miside_saves');
      if (!fs.existsSync(savesDir)) fs.mkdirSync(savesDir, { recursive: true });
      for (const item of dirRes.data) {
        if (!item || item.type !== 'file' || !String(item.name).endsWith('.json')) continue;
        ghShaCache.set(`miside_saves/${item.name}`, item.sha);
        const localFile = path.join(savesDir, item.name);
        if (!fs.existsSync(localFile)) {
          const sf = await ghGetFile(`miside_saves/${item.name}`).catch(() => null);
          if (sf && sf.contentStr) fs.writeFileSync(localFile, sf.contentStr, 'utf8');
        }
      }
    }
    ghSyncStatus.lastRestoreAt = Date.now();
    ghSyncStatus.lastError = '';
    console.log(`[BrasilRP Backup] Restaurado de ${GH_BACKUP_REPO}: ${Object.keys(store.miside.users || {}).length} dispositivos MiSide.`);
  } catch (err) {
    ghSyncStatus.lastError = err.message;
    console.error('[BrasilRP Backup] Erro ao restaurar do GitHub:', err.message);
  }
}

async function syncToGithubNow(force = false) {
  if (!GH_BACKUP_TOKEN) return { ok: false, error: 'GH_BACKUP_TOKEN nao configurado' };
  if (ghSyncInFlight) return { ok: false, error: 'Sync em andamento' };
  if (!force && !ghDirty && ghSaveQueue.size === 0) return { ok: true, skipped: true };
  ghSyncInFlight = true;
  try {
    if (force || ghDirty) {
      await ghPutFile('stats.json', JSON.stringify(store), 'chore: auto-backup stats.json');
      ghDirty = false;
    }
    const pendingSaves = Array.from(ghSaveQueue);
    for (const fn of pendingSaves) {
      const p = path.join(DATA_DIR, 'miside_saves', fn);
      if (fs.existsSync(p)) {
        await ghPutFile(`miside_saves/${fn}`, fs.readFileSync(p, 'utf8'), `chore: backup cloud save ${fn}`);
      }
      ghSaveQueue.delete(fn);
    }
    ghSyncStatus.lastPushAt = Date.now();
    ghSyncStatus.lastError = '';
    return { ok: true, lastPushAt: ghSyncStatus.lastPushAt };
  } catch (err) {
    ghSyncStatus.lastError = err.message;
    console.error('[BrasilRP Backup] Erro no sync GitHub:', err.message);
    return { ok: false, error: err.message };
  } finally {
    ghSyncInFlight = false;
  }
}

loadStore();
restoreFromGithub();
setInterval(() => {
  if (storeDirty) saveStoreNow();
}, 10000);
setInterval(() => {
  if (GH_BACKUP_TOKEN && (ghDirty || ghSaveQueue.size > 0)) {
    syncToGithubNow(false);
  }
}, 25000);

process.on('SIGTERM', () => { saveStoreNow(); process.exit(0); });
process.on('SIGINT', () => { saveStoreNow(); process.exit(0); });

// Helpers de data (fuso BRT UTC-3 aproximado para agrupamento diario/horario legivel)
function brDateObj(ts = Date.now()) {
  return new Date(ts - 3 * 60 * 60 * 1000);
}
function dayKey(ts = Date.now()) {
  return brDateObj(ts).toISOString().slice(0, 10);
}
function hourKey(ts = Date.now()) {
  return brDateObj(ts).toISOString().slice(0, 13);
}

function getDailyBucket(ts = Date.now()) {
  const k = dayKey(ts);
  if (!store.daily[k]) {
    store.daily[k] = {
      pageViews: 0,
      downloads: 0,
      shares: 0,
      gameSessions: 0,
      peakOnline: 0,
      uniqueVisitors: [],
      uniquePlayers: []
    };
    // Mantem no maximo 35 dias
    const keys = Object.keys(store.daily).sort();
    while (keys.length > 35) {
      delete store.daily[keys.shift()];
    }
  }
  return store.daily[k];
}

function getHourlyBucket(ts = Date.now()) {
  const k = hourKey(ts);
  if (!store.hourly[k]) {
    store.hourly[k] = {
      pageViews: 0,
      downloads: 0,
      gameSessions: 0,
      peakOnline: 0
    };
    // Mantem no maximo 48 horas
    const keys = Object.keys(store.hourly).sort();
    while (keys.length > 48) {
      delete store.hourly[keys.shift()];
    }
  }
  return store.hourly[k];
}

function pushUnique(arr, val, limit = 5000) {
  if (!val) return;
  if (!arr.includes(val) && arr.length < limit) arr.push(val);
}

function logEvent(type, label, detail = '', ip = '') {
  store.recentEvents.unshift({
    ts: Date.now(),
    type,
    label: String(label || '').slice(0, 80),
    detail: String(detail || '').slice(0, 160),
    ip: maskIp(ip)
  });
  if (store.recentEvents.length > 150) {
    store.recentEvents.length = 150;
  }
  markDirty();
}

// =========================================================================
// MOTOR ANTI-CHEAT SERVER-AUTHORITATIVE (VALIDAÇÃO NO SERVIDOR)
// =========================================================================
const VALID_WEAPONS = new Set([
  '', 'pistol_9mm', 'revolver_38', 'pistol_deagle',
  'smg_uzi', 'smg_mp5', 'shotgun_sawed', 'shotgun_12',
  'rifle_ak', 'rifle_m4', 'rifle_bullpup', 'sniper_awp'
]);
const WEAPON_SERVER_STATS = {
  pistol_9mm:    { maxDmg: 28, maxRange: 48, minCdMs: 220 },
  revolver_38:   { maxDmg: 42, maxRange: 54, minCdMs: 420 },
  pistol_deagle: { maxDmg: 45, maxRange: 58, minCdMs: 360 },
  smg_uzi:       { maxDmg: 22, maxRange: 42, minCdMs: 90 },
  smg_mp5:       { maxDmg: 26, maxRange: 52, minCdMs: 100 },
  shotgun_sawed: { maxDmg: 45, maxRange: 26, minCdMs: 650 },
  shotgun_12:    { maxDmg: 45, maxRange: 32, minCdMs: 600 },
  rifle_ak:      { maxDmg: 38, maxRange: 80, minCdMs: 120 },
  rifle_m4:      { maxDmg: 36, maxRange: 84, minCdMs: 105 },
  rifle_bullpup: { maxDmg: 40, maxRange: 90, minCdMs: 115 },
  sniper_awp:    { maxDmg: 45, maxRange: 145, minCdMs: 900 }
};
const VALID_P2P_ACTIONS = new Set(['punch', 'shoot', 'taser', 'donate', 'heal', 'greet', 'ride', 'ko_reward']);

function recordAntiCheat(deviceId, playerName, type, severity, detail, ip = '') {
  if (!Array.isArray(store.antiCheatAlerts)) store.antiCheatAlerts = [];
  const now = Date.now();
  // Deduplica alertas idênticos do mesmo dispositivo em < 4s para evitar spam de log
  const prev = store.antiCheatAlerts[0];
  if (prev && prev.deviceId === deviceId && prev.type === type && (now - prev.ts) < 4000) return;
  store.antiCheatAlerts.unshift({
    ts: now,
    deviceId: String(deviceId || '').slice(0, 64),
    playerName: String(playerName || 'Jogador').slice(0, 32),
    type: String(type || 'violation').slice(0, 32),
    severity: severity === 'high' ? 'high' : 'med',
    detail: String(detail || '').slice(0, 180),
    ip: maskIp(ip)
  });
  if (store.antiCheatAlerts.length > 100) store.antiCheatAlerts.length = 100;
  logEvent('anticheat', `🛡️ Anti-Cheat: ${type}`, `${playerName || deviceId} • ${detail}`, ip);
  markDirty();
}

function addCheatStrike(player, points, type, severity, detail, ip = '') {
  if (!player) return;
  player.acScore = (player.acScore || 0) + points;
  recordAntiCheat(player.deviceId || player.userKey || player.id, player.name, type, severity, `${detail} (score ${player.acScore}/100)`, ip);
  if (player.acScore >= 100 && player.ws && player.ws.readyState === 1) {
    safeSend(player.ws, { type: 'p2p_err', message: '🛡️ Desconectado pelo Anti-Cheat do servidor.' });
    try { player.ws.close(4009, 'anticheat'); } catch (_) {}
  }
}

function getClientIp(req) {
  const xf = req.headers['x-forwarded-for'];
  if (xf) return String(xf).split(',')[0].trim();
  const realIp = req.headers['x-real-ip'];
  if (realIp) return String(realIp).trim();
  return (req.socket && req.socket.remoteAddress) || 'unknown';
}

function maskIp(ip) {
  if (!ip) return '-';
  const clean = String(ip).replace(/^::ffff:/, '');
  if (clean.includes('.')) {
    const parts = clean.split('.');
    if (parts.length === 4) return `${parts[0]}.${parts[1]}.${parts[2]}.***`;
  }
  return clean.slice(0, 16);
}

function parseUserAgent(ua = '') {
  const s = String(ua || '');
  let os = 'Outro';
  if (/Android/i.test(s)) os = 'Android';
  else if (/iPhone|iPad|iPod/i.test(s)) os = 'iOS';
  else if (/Windows/i.test(s)) os = 'Windows';
  else if (/Mac OS X|Macintosh/i.test(s)) os = 'macOS';
  else if (/Linux/i.test(s)) os = 'Linux';

  let browser = 'Outro';
  if (/wv\)|BrasilRP/i.test(s)) browser = 'App Brasil RP';
  else if (/Edg\//i.test(s)) browser = 'Edge';
  else if (/OPR\/|Opera/i.test(s)) browser = 'Opera';
  else if (/Chrome\//i.test(s)) browser = 'Chrome';
  else if (/Firefox\//i.test(s)) browser = 'Firefox';
  else if (/Safari\//i.test(s)) browser = 'Safari';

  // Tenta extrair modelo Android (ex: "Android 14; SM-S918B")
  let device = os;
  const m = s.match(/Android\s[\d.]+;\s*([^;)]+)/i);
  if (m && m[1]) {
    device = m[1].replace(/\sBuild\/.*/i, '').trim().slice(0, 32);
  }
  return { os, browser, device };
}

function normalizeReferrer(ref = '') {
  const raw = String(ref || '').trim();
  if (!raw) return 'Direto';
  try {
    const u = new URL(raw);
    const host = u.hostname.replace(/^www\./, '').toLowerCase();
    if (!host || host === 'luh5826-byte.github.io') return 'Direto / Interno';
    return host.slice(0, 50);
  } catch (_) {
    return raw.slice(0, 50);
  }
}

function updatePeakOnline() {
  const count = players.size;
  const now = Date.now();
  if (count > store.totals.peakOnline) {
    store.totals.peakOnline = count;
    store.totals.peakOnlineAt = now;
    markDirty();
  }
  const d = getDailyBucket(now);
  if (count > d.peakOnline) { d.peakOnline = count; markDirty(); }
  const h = getHourlyBucket(now);
  if (count > h.peakOnline) { h.peakOnline = count; markDirty(); }
}

// Mapa de codigos tecnicos de modelos Android -> nome comercial amigavel
const DEVICE_MARKETING_MAP = {
  // Xiaomi / POCO / Redmi (principais modelos BR)
  '2412DPC0AG': 'Xiaomi POCO X7 Pro',
  '2412DPC0AI': 'Xiaomi POCO X7 Pro',
  '24095PCADG': 'Xiaomi POCO X7',
  '2311DRK48G': 'Xiaomi POCO X6 Pro',
  '23122PCD1G': 'Xiaomi POCO X6',
  '22111317PG': 'Xiaomi POCO X5 5G',
  '22101320G': 'Xiaomi POCO X5 Pro 5G',
  '24069PC21G': 'Xiaomi POCO F6',
  '23113RKC6G': 'Xiaomi POCO F6 Pro',
  '23049PCD8G': 'Xiaomi POCO F5',
  '23013PC75G': 'Xiaomi POCO F5 Pro',
  '24117RN76G': 'Xiaomi Redmi Note 14',
  '24090RA29G': 'Xiaomi Redmi Note 14 Pro',
  '24115RA8EG': 'Xiaomi Redmi Note 14 Pro+',
  '23129RAA4G': 'Xiaomi Redmi Note 13',
  '2312DRA50G': 'Xiaomi Redmi Note 13 Pro 5G',
  '23090RA98G': 'Xiaomi Redmi Note 13 Pro+',
  '23021RAA2Y': 'Xiaomi Redmi Note 12',
  '22101316G': 'Xiaomi Redmi Note 12 Pro',
  '2201117TG': 'Xiaomi Redmi Note 11',
  '23124RA7EO': 'Xiaomi Redmi 13C',
  '23106RN0DA': 'Xiaomi Redmi 13C',
  '24049RN28L': 'Xiaomi Redmi 13',
  '23053RN02L': 'Xiaomi Redmi 12',
  '2407FPN8EG': 'Xiaomi 14T',
  '2407FRK8EC': 'Xiaomi 14T Pro',
  '23127PN0CG': 'Xiaomi 14',
  // Samsung Galaxy
  'SM-S928B': 'Samsung Galaxy S24 Ultra',
  'SM-S926B': 'Samsung Galaxy S24+',
  'SM-S921B': 'Samsung Galaxy S24',
  'SM-S918B': 'Samsung Galaxy S23 Ultra',
  'SM-S916B': 'Samsung Galaxy S23+',
  'SM-S911B': 'Samsung Galaxy S23',
  'SM-S711B': 'Samsung Galaxy S23 FE',
  'SM-S721B': 'Samsung Galaxy S24 FE',
  'SM-S908E': 'Samsung Galaxy S22 Ultra',
  'SM-A556E': 'Samsung Galaxy A55 5G',
  'SM-A546E': 'Samsung Galaxy A54 5G',
  'SM-A536E': 'Samsung Galaxy A53 5G',
  'SM-A356E': 'Samsung Galaxy A35 5G',
  'SM-A346M': 'Samsung Galaxy A34 5G',
  'SM-A256E': 'Samsung Galaxy A25 5G',
  'SM-A155M': 'Samsung Galaxy A15',
  'SM-A156M': 'Samsung Galaxy A15 5G',
  'SM-A145M': 'Samsung Galaxy A14',
  'SM-A055M': 'Samsung Galaxy A05',
  'SM-A057M': 'Samsung Galaxy A05s',
  'SM-M546B': 'Samsung Galaxy M54 5G',
  'SM-M556B': 'Samsung Galaxy M55 5G',
  // Motorola
  'XT2427': 'Motorola Edge 50 Pro',
  'XT2403': 'Motorola Edge 50 Fusion',
  'XT2343': 'Motorola Moto G84 5G',
  'XT2335': 'Motorola Moto G54 5G',
  'XT2431': 'Motorola Moto G85 5G'
};

function resolveDeviceModelName(raw) {
  const s = String(raw || '').trim();
  if (!s) return 'Android';
  const upper = s.toUpperCase();
  for (const [code, friendly] of Object.entries(DEVICE_MARKETING_MAP)) {
    if (upper.includes(code)) {
      if (s.toLowerCase().includes(friendly.toLowerCase())) return s;
      return `${friendly} (${code})`;
    }
  }
  return s;
}

function pushDeviceAccess(targetObj, entry, maxLen = 40) {
  if (!targetObj) return;
  if (!Array.isArray(targetObj.accessHistory)) targetObj.accessHistory = [];
  targetObj.accessHistory.unshift(Object.assign({ ts: Date.now() }, entry));
  if (targetObj.accessHistory.length > maxLen) targetObj.accessHistory.length = maxLen;
}

function upsertUserRecord(player, isNewSession = false) {
  const key = (player.deviceId || ('name:' + player.name)).slice(0, 64);
  player.userKey = key;
  const now = Date.now();
  let u = store.users[key];
  if (!u) {
    u = {
      key,
      name: player.name,
      namesHistory: [player.name],
      firstSeen: now,
      lastSeen: now,
      sessions: 0,
      totalPlaytimeSec: 0,
      lastDevice: player.device || 'Android',
      lastOs: player.os || 'Android',
      lastVersion: player.appVersion || '-',
      lastOta: player.otaVersion || '-',
      lastIp: maskIp(player.ip),
      messagesSent: 0,
      maxSpeed: 0,
      accessHistory: []
    };
    store.users[key] = u;
  }
  u.lastSeen = now;
  if (player.name && player.name !== u.name) {
    u.name = player.name;
    if (!u.namesHistory.includes(player.name)) {
      u.namesHistory.unshift(player.name);
      if (u.namesHistory.length > 6) u.namesHistory.length = 6;
    }
  }
  if (player.device) u.lastDevice = resolveDeviceModelName(player.device);
  if (player.os) u.lastOs = player.os;
  if (player.appVersion) u.lastVersion = player.appVersion;
  if (player.otaVersion) u.lastOta = player.otaVersion;
  if (player.gpu) u.gpu = String(player.gpu).slice(0, 80);
  if (player.ramGb) u.ramGb = String(player.ramGb).slice(0, 16);
  if (player.cpuCores) u.cpuCores = Number(player.cpuCores) || u.cpuCores;
  if (player.screen) u.screen = String(player.screen).slice(0, 32);
  if (player.network) u.network = String(player.network).slice(0, 24);
  if (player.ip) u.lastIp = maskIp(player.ip);
  if (isNewSession) {
    u.sessions += 1;
    store.totals.gameSessions += 1;
    const d = getDailyBucket(now);
    d.gameSessions += 1;
    pushUnique(d.uniquePlayers, key);
    const h = getHourlyBucket(now);
    h.gameSessions += 1;
    const sessId = 'sess_' + now + '_' + (player.id || Math.floor(Math.random() * 9999));
    player.sessionId = sessId;
    player.sessionMaxSpeed = 0;
    player.sessionMessages = 0;
    pushDeviceAccess(u, {
      id: sessId,
      ts: now,
      endedAt: null,
      durationSec: 0,
      status: 'online',
      type: 'session',
      label: 'Sessão no Multiplayer',
      playerName: u.name,
      device: resolveDeviceModelName(u.lastDevice),
      os: u.lastOs,
      network: u.network || '',
      version: u.lastVersion,
      ota: u.lastOta,
      ip: u.lastIp,
      city: (u.telemetry && u.telemetry.city) || 'Liberty City',
      maxSpeed: 0,
      messages: 0,
      fps: (u.telemetry && u.telemetry.fps) || null,
      detail: u.name
    });
  }
  markDirty();
  return u;
}

// Helpers HTTP / Auth
function sendJson(res, code, obj) {
  res.writeHead(code, {
    'Content-Type': 'application/json; charset=utf-8',
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
    'Access-Control-Allow-Headers': 'Content-Type, Authorization'
  });
  res.end(JSON.stringify(obj));
}

function readJsonBody(req, maxBytes = 32768) {
  return new Promise((resolve) => {
    let body = '';
    let size = 0;
    req.on('data', (chunk) => {
      size += chunk.length;
      if (size <= maxBytes) body += chunk.toString('utf8');
    });
    req.on('end', () => {
      if (!body) return resolve({});
      try { resolve(JSON.parse(body)); } catch (_) { resolve({}); }
    });
    req.on('error', () => resolve({}));
  });
}

function createAdminToken() {
  const token = crypto.randomBytes(24).toString('hex');
  adminSessions.set(token, Date.now() + SESSION_TTL_MS);
  return token;
}

function isAuthorizedAdmin(req, urlObj) {
  const auth = req.headers['authorization'] || '';
  let token = '';
  if (auth.startsWith('Bearer ')) token = auth.slice(7).trim();
  else if (urlObj && urlObj.searchParams.get('token')) token = urlObj.searchParams.get('token').trim();
  if (!token) return false;
  const exp = adminSessions.get(token);
  if (!exp) return false;
  if (Date.now() > exp) {
    adminSessions.delete(token);
    return false;
  }
  return true;
}

// Helpers WebSocket Multiplayer
function safeSend(ws, obj) {
  if (ws && ws.readyState === 1) {
    try { ws.send(JSON.stringify(obj)); } catch (_) {}
  }
}

function broadcast(obj, exceptId = null) {
  const payload = JSON.stringify(obj);
  for (const [id, p] of players.entries()) {
    if (id === exceptId) continue;
    if (p.ws && p.ws.readyState === 1) {
      try { p.ws.send(payload); } catch (_) {}
    }
  }
}

function publicPlayer(p) {
  return {
    id: p.id,
    name: p.name,
    charId: p.charId || 'cool_man',
    weapon: p.weapon || '',
    emote: p.emote || '',
    carType: p.carType || '',
    carColor: p.carColor || '',
    hasCar: !!p.hasCar,
    carX: Number.isFinite(p.carX) ? p.carX : p.x,
    carY: Number.isFinite(p.carY) ? p.carY : p.y,
    carZ: Number.isFinite(p.carZ) ? p.carZ : p.z,
    carRotY: Number.isFinite(p.carRotY) ? p.carRotY : p.rotY,
    x: p.x,
    y: p.y,
    z: p.z,
    rotY: p.rotY,
    speed: p.speed,
    inCar: p.inCar,
    seatId: p.seatId || 'driver',
    speaking: p.speaking
  };
}

const backgroundPlayers = new Map(); // userKey -> snapshot de jogador minimizado (TTL 10 min)

function getOnlineCounts() {
  const now = Date.now();
  const activeKeys = new Set();
  for (const p of players.values()) {
    if (p.userKey) activeKeys.add(p.userKey);
  }
  let bgOnly = 0;
  for (const [k, bp] of backgroundPlayers.entries()) {
    if (now - (bp.minimizedAt || bp.connectedAt || 0) > 10 * 60 * 1000) {
      backgroundPlayers.delete(k);
      continue;
    }
    if (!activeKeys.has(k)) bgOnly += 1;
  }
  return {
    activeWs: players.size,
    background: bgOnly,
    total: players.size + bgOnly
  };
}

function adminPlayer(p) {
  return {
    id: p.id,
    userKey: p.userKey,
    name: p.name,
    x: Math.round((p.x || 0) * 10) / 10,
    y: Math.round((p.y || 0) * 10) / 10,
    z: Math.round((p.z || 0) * 10) / 10,
    speedKmh: Math.round(Math.abs(p.speed || 0) * 3.6),
    inCar: !!p.inCar,
    speaking: !!p.speaking,
    minimized: !!p.minimized,
    connectedAt: p.connectedAt,
    sessionSec: Math.floor((Date.now() - p.connectedAt) / 1000),
    device: resolveDeviceModelName(p.device || 'Android'),
    brand: p.brand || '',
    model: p.model || '',
    os: p.os || 'Android',
    gpu: p.gpu || '-',
    ramGb: p.ramGb || '-',
    screen: p.screen || '-',
    network: p.network || '-',
    appVersion: p.appVersion || '-',
    otaVersion: p.otaVersion || '-',
    ip: maskIp(p.ip),
    telemetry: p.telemetry || (p.userKey && store.users[p.userKey] ? store.users[p.userKey].telemetry : null) || null
  };
}

function buildAdminDashboardData() {
  const now = Date.now();
  const todayKey = dayKey(now);
  const today = store.daily[todayKey] || {
    pageViews: 0,
    downloads: 0,
    shares: 0,
    gameSessions: 0,
    peakOnline: 0,
    uniqueVisitors: [],
    uniquePlayers: []
  };

  // Ultimas 24 horas ordenadas
  const hourlySeries = [];
  for (let i = 23; i >= 0; i--) {
    const k = hourKey(now - i * 3600 * 1000);
    const b = store.hourly[k] || { pageViews: 0, downloads: 0, gameSessions: 0, peakOnline: 0 };
    hourlySeries.push({
      hour: k.slice(11, 13) + 'h',
      key: k,
      pageViews: b.pageViews,
      downloads: b.downloads,
      gameSessions: b.gameSessions,
      peakOnline: b.peakOnline
    });
  }

  // Ultimos 14 dias ordenados
  const dailySeries = [];
  for (let i = 13; i >= 0; i--) {
    const k = dayKey(now - i * 86400 * 1000);
    const b = store.daily[k] || {
      pageViews: 0, downloads: 0, shares: 0, gameSessions: 0, peakOnline: 0,
      uniqueVisitors: [], uniquePlayers: []
    };
    dailySeries.push({
      day: k.slice(8, 10) + '/' + k.slice(5, 7),
      key: k,
      pageViews: b.pageViews,
      uniqueVisitors: (b.uniqueVisitors || []).length,
      downloads: b.downloads,
      gameSessions: b.gameSessions,
      uniquePlayers: (b.uniquePlayers || []).length,
      peakOnline: b.peakOnline
    });
  }

  const onlineList = [];
  const activeKeys = new Set();
  for (const p of players.values()) {
    onlineList.push(adminPlayer(p));
    if (p.userKey) activeKeys.add(p.userKey);
  }
  for (const [k, bp] of backgroundPlayers.entries()) {
    if (!activeKeys.has(k)) {
      onlineList.push(Object.assign({}, bp, {
        minimized: true,
        sessionSec: Math.floor((now - (bp.connectedAt || now)) / 1000)
      }));
    }
  }

  const usersList = Object.values(store.users)
    .sort((a, b) => (b.lastSeen || 0) - (a.lastSeen || 0))
    .slice(0, 300)
    .map((u) => Object.assign({}, u, { lastDevice: resolveDeviceModelName(u.lastDevice) }));

  const visitorsList = Object.values(store.uniqueVisitors)
    .sort((a, b) => (b.lastSeen || 0) - (a.lastSeen || 0))
    .slice(0, 200)
    .map((v) => Object.assign({}, v, { device: resolveDeviceModelName(v.device) }));

  const mem = process.memoryUsage();

  refreshGithubDownloads();
  const ghDl = _ghDownloadsCache.count || 0;
  const effectiveDownloads = Math.max(store.totals.downloadClicks || 0, ghDl);
  const registeredUsersCount = Object.values(store.users).filter((u) => u && u.registered).length;

  // Agrega dispositivos reais de todos os jogadores registrados + visitantes web (evita "Nenhum dado ainda." no card Dispositivos!)
  const mergedDevices = Object.assign({}, store.devices || {});
  for (const u of Object.values(store.users || {})) {
    if (!u) continue;
    const rawDev = resolveDeviceModelName(u.lastDevice || '') || u.lastOs || 'Android';
    const label = (rawDev && rawDev !== '-' && rawDev !== 'Desconhecido') ? rawDev : (u.lastOs || 'Android');
    mergedDevices[label] = (mergedDevices[label] || 0) + 1;
  }

  return {
    server: {
      name: 'Brasil RP Server',
      status: 'online',
      now,
      uptimeSec: Math.floor(process.uptime()),
      maxPlayers: MAX_PLAYERS,
      memoryMb: Math.round(mem.rss / 1024 / 1024),
      startedAt: now - Math.floor(process.uptime() * 1000)
    },
    summary: {
      playersOnline: onlineList.length,
      activeWsOnline: players.size,
      peakOnline: store.totals.peakOnline,
      peakOnlineAt: store.totals.peakOnlineAt,
      totalUsers: Object.keys(store.users).length,
      registeredUsers: registeredUsersCount,
      totalPageViews: store.totals.pageViews,
      totalUniqueVisitors: Object.keys(store.uniqueVisitors).length,
      totalDownloads: effectiveDownloads,
      webDownloadClicks: store.totals.downloadClicks || 0,
      githubDownloads: ghDl,
      totalShares: store.totals.shareClicks,
      totalGameSessions: store.totals.gameSessions,
      totalChatMessages: store.totals.chatMessages,
      todayPageViews: today.pageViews,
      todayUniqueVisitors: (today.uniqueVisitors || []).length,
      todayDownloads: today.downloads,
      todayGameSessions: today.gameSessions,
      todayUniquePlayers: (today.uniquePlayers || []).length,
      todayPeakOnline: today.peakOnline
    },
    onlinePlayers: onlineList,
    users: usersList,
    visitors: visitorsList,
    hourlySeries,
    dailySeries,
    referrers: store.referrers,
    devices: mergedDevices,
    recentChats: store.recentChats.slice(0, 60),
    recentEvents: store.recentEvents.slice(0, 80),
    crashReports: (store.crashReports || []).slice(0, 100),
    antiCheatAlerts: (store.antiCheatAlerts || []).slice(0, 80),
    latestPush: store.latestPush || null,
    latestNativePush: store.latestNativePush || null,
    bonuses: (store.bonuses || []).slice(0, 25),
    bans: (store.bans || []).slice(0, 100),
    maintenance: store.maintenance || { enabled: false, message: 'Servidor em manutenção rápida. Voltamos em instantes!' },
    checkpointsCount: Object.keys(store.checkpoints || {}).length
  };
}

// Servidor HTTP
const server = http.createServer(async (req, res) => {
  if (req.method === 'OPTIONS') {
    res.writeHead(204, {
      'Access-Control-Allow-Origin': '*',
      'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
      'Access-Control-Allow-Headers': 'Content-Type, Authorization',
      'Access-Control-Max-Age': '86400'
    });
    res.end();
    return;
  }

  let urlObj;
  try {
    urlObj = new URL(req.url, `http://${req.headers.host || 'localhost'}`);
  } catch (_) {
    sendJson(res, 400, { error: 'URL invalida' });
    return;
  }

  const pathname = urlObj.pathname;

  // 1. Health check e status publico (usado pelo Render e pelo site)
  if (pathname === '/radar_lc.jpg' && req.method === 'GET') {
    try {
      const img = fs.readFileSync(RADAR_LC_IMG_FILE);
      res.writeHead(200, { 'Content-Type': 'image/jpeg', 'Cache-Control': 'public, max-age=86400' });
      res.end(img);
    } catch (_) {
      res.writeHead(404);
      res.end('Not found');
    }
    return;
  }

  if (pathname === '/' || pathname === '/api/status') {
    const counts = getOnlineCounts();
    sendJson(res, 200, {
      name: 'Brasil RP Server',
      status: 'online',
      playersOnline: counts.total,
      activeWsOnline: counts.activeWs,
      backgroundOnline: counts.background,
      maxPlayers: MAX_PLAYERS,
      peakOnline: store.totals.peakOnline,
      totalUsers: Object.keys(store.users).length,
      totalPageViews: store.totals.pageViews,
      totalDownloads: Math.max(store.totals.downloadClicks || 0, _ghDownloadsCache.count || 0),
      uptimeSec: Math.floor(process.uptime()),
      maintenance: !!(store.maintenance && store.maintenance.enabled),
      maintenanceMessage: (store.maintenance && store.maintenance.message) || ''
    });
    return;
  }

  // 1B. Endpoint leve de Push + Bonus pendentes para o jogo Brasil RP
  if (pathname === '/api/push' && req.method === 'GET') {
    const devId = String(urlObj.searchParams.get('deviceId') || '').trim();
    const pendingBonuses = (store.bonuses || []).filter((b) => {
      if (!b) return false;
      const matchTarget = (b.targetDeviceId === 'ALL' || (devId && b.targetDeviceId === devId));
      const alreadyClaimed = devId && Array.isArray(b.claimedBy) && b.claimedBy.includes(devId);
      return matchTarget && !alreadyClaimed;
    });
    sendJson(res, 200, { ok: true, push: store.latestPush || null, nativePush: store.latestNativePush || null, bonuses: pendingBonuses });
    return;
  }

  // 1C. Endpoint leve de Notificacao Nativa Android (usado pelo JobService em 2o plano)
  if (pathname === '/api/push/native' && req.method === 'GET') {
    sendJson(res, 200, { ok: true, push: store.latestNativePush || null });
    return;
  }

  // 1D. Confirmacao de recebimento e leitura de notificacoes (Push no Jogo e Push Nativo Android)
  if (pathname === '/api/push/ack' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const pushId = String(body.pushId || '').trim().slice(0, 64);
    const kind = body.kind === 'native' ? 'native' : 'game';
    const status = body.status === 'read' ? 'read' : 'seen';
    const devId = String(body.deviceId || '').trim().slice(0, 64);
    const pName = String(body.playerName || '').trim().slice(0, 32);
    const devModel = resolveDeviceModelName(String(body.device || '').trim().slice(0, 64));
    if (!pushId || !devId) return sendJson(res, 400, { ok: false });

    const targetPush = (kind === 'native')
      ? (store.latestNativePush && store.latestNativePush.id === pushId ? store.latestNativePush : null)
      : (store.latestPush && store.latestPush.id === pushId ? store.latestPush : null);

    if (targetPush) {
      if (!Array.isArray(targetPush.seenBy)) targetPush.seenBy = [];
      if (!Array.isArray(targetPush.readBy)) targetPush.readBy = [];
      const now = Date.now();
      const u = store.users && store.users[devId];
      const finalName = pName || (u && u.name) || devId;
      const finalDev = devModel || (u && resolveDeviceModelName(u.lastDevice)) || 'Android';

      if (!targetPush.seenBy.some((x) => x && x.deviceId === devId)) {
        targetPush.seenBy.unshift({ deviceId: devId, playerName: finalName, device: finalDev, ts: now });
        if (targetPush.seenBy.length > 200) targetPush.seenBy.length = 200;
      }
      if (status === 'read' && !targetPush.readBy.some((x) => x && x.deviceId === devId)) {
        targetPush.readBy.unshift({ deviceId: devId, playerName: finalName, device: finalDev, ts: now });
        if (targetPush.readBy.length > 200) targetPush.readBy.length = 200;
      }
      markDirty();
    }
    sendJson(res, 200, { ok: true });
    return;
  }

  // 1E. Loja Oficial Brasil RP (Status, Bônus Diário e Recompensas por Vídeo validadas no servidor)
  const DAILY_TABLE = [
    { day: 1, cash: 1500,  coins: 10 },
    { day: 2, cash: 2500,  coins: 15 },
    { day: 3, cash: 3500,  coins: 20 },
    { day: 4, cash: 5000,  coins: 25 },
    { day: 5, cash: 7500,  coins: 35 },
    { day: 6, cash: 10000, coins: 50 },
    { day: 7, cash: 20000, coins: 100 }
  ];
  const REWARD_TABLE = {
    cash:         { cash: 3500, coins: 0,  label: '+R$ 3.500 Dinheiro RP' },
    coins:        { cash: 0,    coins: 15, label: '+15 💎 BRP Coins' },
    supply:       { cash: 0,    coins: 0,  label: 'Kit Sobrevivência (Cura + Colete + Munição)' },
    repair:       { cash: 0,    coins: 0,  label: 'Reparo Total + Nitro 150%' },
    clear_wanted: { cash: 0,    coins: 0,  label: 'Zerar Procurado' }
  };

  if (pathname === '/api/shop/status' && req.method === 'GET') {
    const devId = String(urlObj.searchParams.get('deviceId') || '').trim().slice(0, 64);
    if (!store.shopState || typeof store.shopState !== 'object') store.shopState = {};
    const st = (devId && store.shopState[devId]) || {};
    const today = new Date().toISOString().slice(0, 10);
    const claimedToday = st.lastDailyDate === today;
    const rewardCountToday = st.rewardDay === today ? (st.rewardCountToday || 0) : 0;
    const cooldownLeftSec = st.lastRewardAt ? Math.max(0, Math.ceil((180000 - (Date.now() - st.lastRewardAt)) / 1000)) : 0;
    sendJson(res, 200, {
      ok: true,
      today,
      streak: st.streak || 0,
      claimedToday,
      rewardCountToday,
      maxRewardsPerDay: 12,
      cooldownLeftSec,
      dailyTable: DAILY_TABLE
    });
    return;
  }

  if (pathname === '/api/shop/daily-claim' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const devId = String(body.deviceId || '').trim().slice(0, 64);
    if (!devId) return sendJson(res, 400, { ok: false, error: 'missing_device' });
    if (!store.shopState || typeof store.shopState !== 'object') store.shopState = {};
    const st = store.shopState[devId] || { lastDailyDate: '', streak: 0, rewardDay: '', rewardCountToday: 0, lastRewardAt: 0 };
    const now = Date.now();
    const today = new Date(now).toISOString().slice(0, 10);
    const yesterday = new Date(now - 86400000).toISOString().slice(0, 10);
    if (st.lastDailyDate === today) {
      return sendJson(res, 409, { ok: false, alreadyClaimed: true, streak: st.streak || 1 });
    }
    const nextStreak = (st.lastDailyDate === yesterday) ? ((st.streak % 7) + 1) : 1;
    const prize = DAILY_TABLE[nextStreak - 1] || DAILY_TABLE[0];
    st.lastDailyDate = today;
    st.streak = nextStreak;
    store.shopState[devId] = st;
    for (const p of players.values()) {
      if (p.userKey === devId || p.deviceId === devId) {
        p.allowedBonusCash = (p.allowedBonusCash || 0) + prize.cash;
      }
    }
    saveStoreNow();
    logEvent('shop', 'Bônus Diário', `${devId} resgatou Dia ${nextStreak} (+R$ ${prize.cash}, +${prize.coins} 💎)`, getClientIp(req));
    sendJson(res, 200, { ok: true, day: nextStreak, cash: prize.cash, coins: prize.coins });
    return;
  }

  if (pathname === '/api/shop/reward-claim' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const devId = String(body.deviceId || '').trim().slice(0, 64);
    const rewardType = String(body.rewardType || '').trim();
    const def = REWARD_TABLE[rewardType];
    if (!devId || !def) return sendJson(res, 400, { ok: false, error: 'invalid_reward' });
    if (!store.shopState || typeof store.shopState !== 'object') store.shopState = {};
    const st = store.shopState[devId] || { lastDailyDate: '', streak: 0, rewardDay: '', rewardCountToday: 0, lastRewardAt: 0 };
    const now = Date.now();
    const today = new Date(now).toISOString().slice(0, 10);
    if (st.rewardDay !== today) {
      st.rewardDay = today;
      st.rewardCountToday = 0;
    }
    if (st.rewardCountToday >= 12) {
      return sendJson(res, 429, { ok: false, error: 'Limite diário de 12 vídeos atingido. Volte amanhã!' });
    }
    const elapsed = now - (st.lastRewardAt || 0);
    if (st.lastRewardAt && elapsed < 120000) {
      const waitSec = Math.ceil((120000 - elapsed) / 1000);
      return sendJson(res, 429, { ok: false, error: `Aguarde ${waitSec}s para o próximo vídeo premiado.`, waitSec });
    }
    st.rewardCountToday += 1;
    st.lastRewardAt = now;
    store.shopState[devId] = st;
    if (def.cash > 0) {
      for (const p of players.values()) {
        if (p.userKey === devId || p.deviceId === devId) {
          p.allowedBonusCash = (p.allowedBonusCash || 0) + def.cash;
        }
      }
    }
    saveStoreNow();
    logEvent('shop', 'Vídeo Premiado', `${devId} resgatou ${def.label} (${st.rewardCountToday}/12 hoje)`, getClientIp(req));
    sendJson(res, 200, {
      ok: true,
      rewardType,
      cash: def.cash,
      coins: def.coins,
      label: def.label,
      remainingToday: Math.max(0, 12 - st.rewardCountToday),
      cooldownSec: 120
    });
    return;
  }

  if (pathname === '/api/bonus/claim' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const bonusId = String(body.bonusId || '').trim();
    const devId = String(body.deviceId || '').trim();
    const pName = String(body.playerName || '').trim().slice(0, 24);
    if (!bonusId || !devId) return sendJson(res, 400, { ok: false, error: 'missing_params' });
    if (!Array.isArray(store.bonuses)) store.bonuses = [];
    const b = store.bonuses.find((x) => x && x.id === bonusId);
    if (!b) return sendJson(res, 404, { ok: false, error: 'bonus_not_found' });
    if (b.targetDeviceId !== 'ALL' && b.targetDeviceId !== devId) {
      recordAntiCheat(devId, pName || devId, 'bonus_spoof', 'high', `Tentou resgatar bônus exclusivo de ${b.targetDeviceId}`, getClientIp(req));
      return sendJson(res, 403, { ok: false, error: 'forbidden_bonus' });
    }
    if (!Array.isArray(b.claimedBy)) b.claimedBy = [];
    if (b.claimedBy.includes(devId)) {
      return sendJson(res, 409, { ok: false, alreadyClaimed: true });
    }
    b.claimedBy.push(devId);
    if (!Array.isArray(b.seenDetails)) b.seenDetails = [];
    b.seenDetails.push({ deviceId: devId, playerName: pName || devId, ts: Date.now() });
    for (const p of players.values()) {
      if (p.userKey === devId || p.deviceId === devId) {
        p.allowedBonusCash = (p.allowedBonusCash || 0) + (Number(b.amount) || 0);
        p.allowedBonusXp = (p.allowedBonusXp || 0) + (Number(b.xp) || 0);
      }
    }
    saveStoreNow();
    sendJson(res, 200, { ok: true, amount: b.amount || 0, xp: b.xp || 0 });
    return;
  }

  // 1B-2. Registro e recuperacao de ID proprio (BRP-XXXXXX) no servidor
  if (pathname === '/api/device/identify' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const ip = getClientIp(req);
    if (!store.deviceSignatures || typeof store.deviceSignatures !== 'object') {
      store.deviceSignatures = {};
    }
    const gpu = String(body.gpu || '').trim().slice(0, 80);
    const screen = String(body.screen || '').trim().slice(0, 32);
    const cpuCores = String(body.cpuCores || '').trim().slice(0, 8);
    const ramGb = String(body.ramGb || '').trim().slice(0, 16);
    const hwRaw = `${gpu}|${screen}|${cpuCores}|${ramGb}`;
    const hwSig = crypto.createHash('sha1').update(hwRaw).digest('hex').slice(0, 20);
    const hwIpSig = crypto.createHash('sha1').update(`${hwRaw}|${ip}`).digest('hex').slice(0, 20);

    const cur = String(body.currentId || '').trim().toUpperCase();
    if (/^BRP-[A-Z0-9]{6}$/.test(cur)) {
      store.deviceSignatures[hwIpSig] = cur;
      if (!store.deviceSignatures[hwSig]) store.deviceSignatures[hwSig] = cur;
      markDirty();
      sendJson(res, 200, { ok: true, userId: cur, restored: false });
      return;
    }

    let resolved = store.deviceSignatures[hwIpSig] || store.deviceSignatures[hwSig] || '';
    let restored = !!resolved;
    if (!resolved) {
      const alphabet = '23456789ABCDEFGHJKLMNPQRSTUVWXYZ';
      do {
        let code = '';
        for (let i = 0; i < 6; i++) code += alphabet[crypto.randomInt(0, alphabet.length)];
        resolved = 'BRP-' + code;
      } while (store.users && store.users[resolved]);
      store.deviceSignatures[hwIpSig] = resolved;
      store.deviceSignatures[hwSig] = resolved;
      markDirty();
    }
    sendJson(res, 200, { ok: true, userId: resolved, restored });
    return;
  }

  // 1C. Relatorio automatico de travamento / crash do jogo
  if (pathname === '/api/crash-report' && req.method === 'POST') {
    const body = await readJsonBody(req, 65536);
    const ip = getClientIp(req);
    const uaInfo = parseUserAgent(body.userAgent || req.headers['user-agent'] || '');
    const deviceId = String(body.deviceId || '').trim().slice(0, 64) || 'desconhecido';
    const playerName = String(body.playerName || 'Jogador').trim().slice(0, 24) || 'Jogador';
    const appVersion = String(body.appVersion || '-').trim().slice(0, 32);
    const cause = String(body.cause || 'Travamento desconhecido').trim().slice(0, 140);
    const reason = String(body.reason || 'Sem diagnóstico adicional').trim().slice(0, 500);
    const stack = String(body.stack || '').trim().slice(0, 1500);
    const context = body.context && typeof body.context === 'object' ? body.context : {};
    const report = {
      id: 'cr_' + Date.now() + '_' + Math.random().toString(36).slice(2, 6),
      ts: Date.now(),
      deviceId,
      playerName,
      appVersion,
      device: String(body.device || uaInfo.device).slice(0, 48),
      os: String(body.os || uaInfo.os).slice(0, 24),
      gpu: String(body.gpu || '-').slice(0, 80),
      ramGb: String(body.ramGb || '-').slice(0, 16),
      cpuCores: body.cpuCores ? Number(body.cpuCores) : null,
      screen: String(body.screen || '-').slice(0, 32),
      network: String(body.network || '-').slice(0, 24),
      ip: maskIp(ip),
      cause,
      reason,
      stack,
      context
    };
    if (!Array.isArray(store.crashReports)) store.crashReports = [];
    store.crashReports.unshift(report);
    if (store.crashReports.length > 150) store.crashReports.length = 150;
    upsertUserRecord({
      deviceId,
      name: playerName,
      device: report.device,
      os: report.os,
      appVersion,
      gpu: report.gpu,
      ramGb: report.ramGb,
      cpuCores: report.cpuCores,
      screen: report.screen,
      network: report.network,
      ip
    }, false);
    logEvent('crash', cause, `${playerName} (${report.device} • ${appVersion}) — ${reason}`, ip);
    saveStoreNow();
    sendJson(res, 200, { ok: true, id: report.id });
    return;
  }

  // 2b. Endpoint de Checkpoint de localização do jogador no mapa (enviado para o servidor/painel)
  if (pathname === '/api/checkpoint' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const deviceId = String(body.deviceId || '').trim().slice(0, 64);
    const city = body.city === 'ls' ? 'ls' : 'lc';
    const x = Number(body.x);
    const y = Number(body.y);
    const z = Number(body.z);
    const yaw = Number(body.yaw) || 0;
    if (!Number.isFinite(x) || !Number.isFinite(z)) {
      sendJson(res, 400, { ok: false, error: 'invalid_coords' });
      return;
    }
    const cp = {
      city,
      x: Math.round(x * 100) / 100,
      y: Number.isFinite(y) ? Math.round(y * 100) / 100 : 0,
      z: Math.round(z * 100) / 100,
      yaw: Math.round(yaw * 1000) / 1000,
      inCar: !!body.inCar,
      carType: String(body.carType || '').slice(0, 32),
      updatedAt: Date.now()
    };
    if (deviceId && store.devicesMap && store.devicesMap[deviceId]) {
      store.devicesMap[deviceId].checkpoint = cp;
      store.devicesMap[deviceId].lastCity = city;
      store.devicesMap[deviceId].lastSeen = cp.updatedAt;
      scheduleSave();
    }
    sendJson(res, 200, { ok: true, checkpoint: cp });
    return;
  }

  if (pathname === '/api/checkpoint' && req.method === 'GET') {
    const deviceId = String(parsed.searchParams.get('deviceId') || '').trim().slice(0, 64);
    const dev = (deviceId && store.devicesMap) ? store.devicesMap[deviceId] : null;
    sendJson(res, 200, { ok: true, checkpoint: (dev && dev.checkpoint) || null });
    return;
  }

  // 1B. Registro permanente de Nick + ID (#BRP-XXXXXX) vinculado ao dispositivo + telemetria total
  if (pathname === '/api/player/profile' && req.method === 'GET') {
    const deviceId = String(parsed.searchParams.get('deviceId') || '').trim().slice(0, 64);
    const u = deviceId ? store.users[deviceId] : null;
    if (u && u.registered && u.name) {
      sendJson(res, 200, {
        ok: true,
        registered: true,
        playerId: u.key,
        nick: u.name,
        fullTag: `${u.name} #${u.key}`,
        registeredAt: u.registeredAt || u.firstSeen || null
      });
    } else {
      sendJson(res, 200, { ok: true, registered: false, playerId: deviceId || null });
    }
    return;
  }

  if (pathname === '/api/player/register' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const ip = getClientIp(req);
    const uaInfo = parseUserAgent(body.userAgent || req.headers['user-agent'] || '');
    const deviceId = String(body.deviceId || '').trim().slice(0, 64);
    const rawNick = String(body.nick || body.playerName || '').replace(/[^\p{L}\p{N}_ .-]/gu, '').trim().slice(0, 18);
    if (!deviceId || rawNick.length < 2) {
      sendJson(res, 400, { ok: false, error: 'deviceId e nick (min 2 caracteres) obrigatorios' });
      return;
    }
    const now = Date.now();
    let u = store.users[deviceId];
    if (!u) {
      u = {
        key: deviceId,
        name: rawNick,
        namesHistory: [rawNick],
        registered: true,
        registeredAt: now,
        firstSeen: now,
        lastSeen: now,
        sessions: 1,
        totalPlaytimeSec: 0,
        lastDevice: body.device || uaInfo.device || 'Android',
        lastOs: body.os || uaInfo.os || 'Android',
        lastVersion: String(body.appVersion || '-').slice(0, 24),
        lastOta: String(body.otaVersion || '-').slice(0, 16),
        lastIp: ip,
        gpu: String(body.gpu || '').slice(0, 96),
        ramGb: body.ramGb || null,
        cpuCores: body.cpuCores || null,
        screen: String(body.screen || '').slice(0, 32),
        messagesSent: 0,
        maxSpeed: 0,
        accessHistory: []
      };
      store.users[deviceId] = u;
      store.totals.gameSessions = (store.totals.gameSessions || 0) + 1;
    } else {
      // Se já registrado antes, preserva ou atualiza nick se veio explícito
      if (rawNick && (!u.registered || body.forceNick)) {
        u.name = rawNick;
        if (!Array.isArray(u.namesHistory)) u.namesHistory = [];
        if (!u.namesHistory.includes(rawNick)) u.namesHistory.unshift(rawNick);
      }
      u.registered = true;
      if (!u.registeredAt) u.registeredAt = now;
      u.lastSeen = now;
      u.lastIp = ip;
      if (body.device || uaInfo.device) u.lastDevice = body.device || uaInfo.device;
      if (body.os || uaInfo.os) u.lastOs = body.os || uaInfo.os;
      if (body.appVersion) u.lastVersion = String(body.appVersion).slice(0, 24);
      if (body.otaVersion) u.lastOta = String(body.otaVersion).slice(0, 16);
      if (body.gpu) u.gpu = String(body.gpu).slice(0, 96);
      if (body.ramGb) u.ramGb = body.ramGb;
      if (body.cpuCores) u.cpuCores = body.cpuCores;
      if (body.screen) u.screen = String(body.screen).slice(0, 32);
      if (body.isNewSession) u.sessions = (u.sessions || 0) + 1;
    }
    if (body.telemetry && typeof body.telemetry === 'object') {
      u.telemetry = Object.assign({}, u.telemetry || {}, body.telemetry);
    }
    if (!Array.isArray(u.accessHistory)) u.accessHistory = [];
    if (body.isNewSession || u.accessHistory.length === 0) {
      u.accessHistory.unshift({
        ts: now,
        ip,
        device: u.lastDevice,
        os: u.lastOs,
        version: u.lastVersion,
        ota: u.lastOta
      });
      if (u.accessHistory.length > 40) u.accessHistory.length = 40;
    }
    // Atualiza também jogador conectado via WebSocket com o mesmo deviceId
    for (const p of players.values()) {
      if (p.userKey === deviceId || p.deviceId === deviceId) {
        p.name = u.name;
      }
    }
    storeDirty = true;
    sendJson(res, 200, {
      ok: true,
      registered: true,
      playerId: u.key,
      nick: u.name,
      fullTag: `${u.name} #${u.key}`,
      registeredAt: u.registeredAt
    });
    return;
  }

  // 2. Endpoint de telemetria e acessos da pagina web / jogo
  if (pathname === '/api/track' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const event = String(body.event || 'page_view').slice(0, 32);
    const ip = getClientIp(req);
    const uaInfo = parseUserAgent(body.userAgent || req.headers['user-agent'] || '');
    const refHost = normalizeReferrer(body.referrer || req.headers['referer'] || '');
    const visitorId = String(body.visitorId || '').trim().slice(0, 64) ||
      crypto.createHash('sha1').update(ip + '|' + uaInfo.os + '|' + uaInfo.browser).digest('hex').slice(0, 16);
    const now = Date.now();
    const d = getDailyBucket(now);
    const h = getHourlyBucket(now);

    let v = store.uniqueVisitors[visitorId];
    if (!v) {
      v = {
        id: visitorId,
        firstSeen: now,
        lastSeen: now,
        visits: 0,
        downloads: 0,
        shares: 0,
        device: uaInfo.device,
        os: uaInfo.os,
        browser: uaInfo.browser,
        referrer: refHost,
        ip: maskIp(ip),
        screen: String(body.screen || '').slice(0, 24),
        accessHistory: []
      };
      store.uniqueVisitors[visitorId] = v;
      // Limite de seguranca para memoria/disco
      const vKeys = Object.keys(store.uniqueVisitors);
      if (vKeys.length > 5000) {
        const oldest = vKeys.sort((a, b) => store.uniqueVisitors[a].lastSeen - store.uniqueVisitors[b].lastSeen)[0];
        delete store.uniqueVisitors[oldest];
      }
    }
    v.lastSeen = now;
    if (body.screen) v.screen = String(body.screen).slice(0, 24);

    if (event === 'page_view') {
      store.totals.pageViews += 1;
      v.visits += 1;
      d.pageViews += 1;
      h.pageViews += 1;
      pushUnique(d.uniqueVisitors, visitorId);
      store.referrers[refHost] = (store.referrers[refHost] || 0) + 1;
      store.devices[uaInfo.os] = (store.devices[uaInfo.os] || 0) + 1;
      pushDeviceAccess(v, { ts: now, type: 'web', label: 'Visita no Site', version: String(body.version || '').slice(0, 24), ip: maskIp(ip), detail: `Origem: ${refHost}` }, 30);
      logEvent('web', 'Visita no site', `${uaInfo.device} (${uaInfo.browser}) • Origem: ${refHost}`, ip);
    } else if (event === 'download_click') {
      store.totals.downloadClicks += 1;
      v.downloads += 1;
      d.downloads += 1;
      h.downloads += 1;
      pushDeviceAccess(v, { ts: now, type: 'download', label: 'Download do APK', version: String(body.version || 'latest').slice(0, 24), ip: maskIp(ip), detail: uaInfo.browser }, 30);
      logEvent('download', 'Download do APK', `${uaInfo.device} • ${String(body.version || 'latest').slice(0, 24)}`, ip);
    } else if (event === 'share_click') {
      store.totals.shareClicks += 1;
      v.shares += 1;
      d.shares += 1;
      pushDeviceAccess(v, { ts: now, type: 'share', label: 'Compartilhou o Site', version: String(body.version || '').slice(0, 24), ip: maskIp(ip), detail: uaInfo.browser }, 30);
      logEvent('share', 'Compartilhou o site', `${uaInfo.device}`, ip);
    } else if (event === 'game_open' || event === 'device_info' || event === 'app_minimized' || event === 'app_resumed' || event === 'app_closed') {
      const devId = String(body.deviceId || visitorId).slice(0, 64);
      const fakePlayer = {
        deviceId: devId,
        name: String(body.playerName || 'Jogador').slice(0, 18),
        device: String(body.device || uaInfo.device).slice(0, 48),
        os: String(body.os || uaInfo.os).slice(0, 24),
        appVersion: String(body.appVersion || '-').slice(0, 20),
        otaVersion: String(body.otaVersion || '-').slice(0, 20),
        gpu: body.gpu,
        ramGb: body.ramGb,
        cpuCores: body.cpuCores,
        screen: body.screen,
        network: body.network,
        ip
      };
      const uRec = upsertUserRecord(fakePlayer, false);
      if (event !== 'device_info') {
        const evLabels = {
          game_open: 'Abriu o Jogo',
          app_minimized: 'Minimizou o App',
          app_resumed: 'Retomou o App',
          app_closed: 'Fechou o App'
        };
        pushDeviceAccess(uRec, {
          ts: now,
          type: event,
          label: evLabels[event] || event,
          version: fakePlayer.appVersion,
          ota: fakePlayer.otaVersion,
          ip: maskIp(ip),
          detail: fakePlayer.network ? `Rede: ${fakePlayer.network}` : fakePlayer.device
        });
      }
      for (const p of players.values()) {
        if (p.deviceId === devId || p.userKey === devId) {
          if (body.device) p.device = fakePlayer.device;
          if (body.os) p.os = fakePlayer.os;
          if (body.gpu) p.gpu = String(body.gpu).slice(0, 80);
          if (body.ramGb) p.ramGb = String(body.ramGb).slice(0, 16);
          if (body.screen) p.screen = String(body.screen).slice(0, 32);
          if (body.network) p.network = String(body.network).slice(0, 24);
          if (event === 'app_minimized') p.minimized = true;
          if (event === 'app_resumed') p.minimized = false;
        }
      }
      if (event === 'app_minimized') {
        backgroundPlayers.set(devId, {
          id: 'bg_' + devId.slice(0, 8),
          userKey: devId,
          name: fakePlayer.name,
          x: 0, y: 0, z: 0,
          speedKmh: 0,
          inCar: false,
          speaking: false,
          minimized: true,
          connectedAt: now,
          minimizedAt: now,
          device: fakePlayer.device,
          os: fakePlayer.os,
          gpu: fakePlayer.gpu || '-',
          ramGb: fakePlayer.ramGb || '-',
          screen: fakePlayer.screen || '-',
          network: fakePlayer.network || '-',
          appVersion: fakePlayer.appVersion,
          otaVersion: fakePlayer.otaVersion,
          ip: maskIp(ip)
        });
      } else if (event === 'app_resumed' || event === 'app_closed') {
        backgroundPlayers.delete(devId);
      } else if (event === 'game_open') {
        logEvent('game', 'Abriu o jogo', `${fakePlayer.name} • v${fakePlayer.appVersion} (${fakePlayer.device} • ${body.network || '-'})`, ip);
      }
    }

    markDirty();
    sendJson(res, 200, { ok: true, playersOnline: players.size });
    return;
  }

  // 2B. Telemetria & Heartbeat em tempo real do jogo REC PT-BR
  if (pathname === '/api/rec/heartbeat' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const now = Date.now();
    const ip = getClientIp(req);
    const deviceId = String(body.deviceId || '').trim().slice(0, 64) ||
      ('rec_' + crypto.createHash('sha1').update(ip + '|' + String(body.device || '')).digest('hex').slice(0, 12));
    const device = String(body.device || 'Android').slice(0, 48);
    const osName = String(body.os || 'Android').slice(0, 24);
    const locale = String(body.locale || 'pt_BR').slice(0, 16);
    const appVersion = String(body.appVersion || '0.6.0.1.1').slice(0, 24);
    const patchVersion = parseInt(body.patchVersion || '1', 10) || 1;
    const ev = String(body.event || 'heartbeat').slice(0, 32);
    const scene = String(body.scene || '').trim().slice(0, 80);
    const timeline = String(body.timeline || '').trim().slice(0, 80);
    const detail = String(body.detail || '').trim().slice(0, 300);
    const freezeMs = parseInt(body.freezeMs || '0', 10) || 0;
    const memMb = Number(body.memMb || 0) || 0;
    const nodes = parseInt(body.nodes || '0', 10) || 0;
    const breadcrumbs = String(body.breadcrumbs || '').trim().slice(0, 300);

    if (!store.rec) store.rec = createDefaultRecStore();
    const rec = store.rec;
    if (!Array.isArray(rec.bugReports)) rec.bugReports = [];
    if (!Array.isArray(rec.recentEvents)) rec.recentEvents = [];
    const dKey = dayKey(now);
    if (!rec.daily[dKey]) {
      rec.daily[dKey] = { sessions: 0, uniqueUsers: [], peakOnline: 0, otaUpdates: 0 };
    }
    const dayBucket = rec.daily[dKey];

    function pushRecEvent(type, text) {
      rec.recentEvents.unshift({ ts: now, type, detail: text });
      if (rec.recentEvents.length > 150) rec.recentEvents.length = 150;
    }

    let onlineEntry = recOnline.get(deviceId);
    let justEntered = false;
    if (!onlineEntry && ev !== 'exit' && ev !== 'close') {
      justEntered = true;
      onlineEntry = {
        deviceId,
        device,
        os: osName,
        locale,
        appVersion,
        patchVersion,
        scene: scene || 'main',
        timeline: timeline || '',
        ip: maskIp(ip),
        firstConnectedAt: now,
        lastPingAt: now
      };
      recOnline.set(deviceId, onlineEntry);
    } else if (onlineEntry) {
      onlineEntry.lastPingAt = now;
      onlineEntry.locale = locale;
      onlineEntry.patchVersion = patchVersion;
      onlineEntry.device = device;
      if (scene) onlineEntry.scene = scene;
      if (timeline) onlineEntry.timeline = timeline;
    }

    if (recOnline.size > rec.totals.peakOnline) {
      rec.totals.peakOnline = recOnline.size;
      rec.totals.peakOnlineAt = now;
    }
    if (recOnline.size > dayBucket.peakOnline) {
      dayBucket.peakOnline = recOnline.size;
    }

    let userRec = rec.users[deviceId];
    if (!userRec) {
      userRec = {
        deviceId,
        device,
        os: osName,
        locale,
        appVersion,
        patchVersion,
        firstSeen: now,
        lastSeen: now,
        lastEnterAt: now,
        lastExitAt: null,
        totalPlayMs: 0,
        lastScene: scene || '',
        lastTimeline: timeline || '',
        sessions: 0,
        ip: maskIp(ip)
      };
      rec.users[deviceId] = userRec;
    }
    userRec.lastSeen = now;
    userRec.locale = locale;
    userRec.patchVersion = patchVersion;
    userRec.device = device;
    if (scene) userRec.lastScene = scene;
    if (timeline) userRec.lastTimeline = timeline;
    pushUnique(dayBucket.uniqueUsers, deviceId);

    if (ev === 'open' || (justEntered && ev === 'heartbeat')) {
      rec.totals.sessions += 1;
      userRec.sessions += 1;
      userRec.lastEnterAt = now;
      dayBucket.sessions += 1;
      pushRecEvent('Entrada', `${device} entrou no jogo • ${locale} • Patch v${patchVersion}`);
    } else if (ev === 'exit' || ev === 'close') {
      const durMs = onlineEntry ? Math.max(0, now - (onlineEntry.firstConnectedAt || now)) : 0;
      recOnline.delete(deviceId);
      userRec.lastExitAt = now;
      userRec.totalPlayMs = (userRec.totalPlayMs || 0) + durMs;
      pushRecEvent('Saída', `${device} saiu do jogo (ficou ${fmtRecDurMs(durMs)} • cena: ${scene || userRec.lastScene || '-'})`);
    } else if (ev === 'scene_enter') {
      pushRecEvent('Cena', `${device} entrou em ${scene || '-'}${timeline ? ' (' + timeline + ')' : ''}`);
    } else if (ev === 'freeze_detected' || ev === 'crash_detected' || ev === 'bug_report') {
      rec.totals.bugReports = (rec.totals.bugReports || 0) + 1;
      const report = {
        ts: now,
        deviceId,
        device,
        os: osName,
        locale,
        patchVersion,
        kind: ev,
        scene: scene || userRec.lastScene || '-',
        timeline: timeline || userRec.lastTimeline || '-',
        freezeMs,
        memMb,
        nodes,
        detail: detail || (ev === 'crash_detected' ? 'Sessão anterior fechou/travou sem sair normalmente' : 'Travamento detectado pelo watchdog'),
        breadcrumbs
      };
      rec.bugReports.unshift(report);
      if (rec.bugReports.length > 100) rec.bugReports.length = 100;
      const label = ev === 'crash_detected' ? 'CRASH ANTERIOR' : (ev === 'freeze_detected' ? `FREEZE ${freezeMs}ms` : 'BUG');
      pushRecEvent('BUG', `${device} • ${label} em ${report.scene}${report.timeline && report.timeline !== '-' ? ' [' + report.timeline + ']' : ''} • ${report.detail}`);
    } else if (ev === 'ota_applied') {
      rec.totals.otaUpdates += 1;
      dayBucket.otaUpdates += 1;
      pushRecEvent('Patch OTA', `${device} atualizou para Patch v${patchVersion}`);
    } else if (ev === 'telegram_click') {
      rec.totals.telegramClicks += 1;
      pushRecEvent('Telegram', `${device} clicou em Pedir Tradução / Canal`);
    } else if (ev === 'lang_change') {
      pushRecEvent('Idioma', `${device} trocou idioma para ${locale}`);
    } else if (ev === 'pck_ok') {
      pushRecEvent('Runtime PCK', `${device} executou Patch v${patchVersion} (${locale}) OK!`);
    }

    markDirty();
    sendJson(res, 200, { ok: true, recOnline: recOnline.size, push: rec.latestPush || null });
    return;
  }

  // 2C. Painel Web Admin dedicado do REC PT-BR (/rec-admin ou /rec)
  if (pathname === '/rec-admin' || pathname === '/rec-admin/' || pathname === '/rec' || pathname === '/painel-rec') {
    try {
      const html = fs.readFileSync(REC_ADMIN_HTML_FILE, 'utf8');
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(html);
    } catch (err) {
      sendJson(res, 500, { error: 'rec_admin.html nao encontrado' });
    }
    return;
  }

  // 2C-WT. Waifur Tunes Port Nativo Android (@Kozcuogludev) — Manifesto OTA Público (APK + Patch Cumulativo)
  if (pathname === '/api/waifurtunes/manifest' && req.method === 'GET') {
    const wtManifest = (stats.waifurtunes && stats.waifurtunes.manifest) || {
      app: 'waifurtunes',
      author: '@Kozcuogludev',
      patch_version: 1,
      version_name: '1.0.5-ptbr-en-es-p1',
      patch_url: 'https://raw.githubusercontent.com/luh5826-byte/brasilrp-updates/main/waifurtunes_ota/patch_v1.zip',
      patch_sha256: '07aa7da194158b056018ddd95d2adc995d4d9661a7e8ffd730b663a90bcc6496',
      changelog: 'Port Nativo Android (@Kozcuogludev) + Seletor nativo de idioma (PT-BR / EN / ES) + Tradução 100% auditada + Sistema OTA integrado de APK e Patch.',
      cumulative: true,
      apk_version_code: 6,
      apk_version_name: '1.0.5',
      apk_url: 'https://github.com/luh5826-byte/brasilrp-updates/releases/download/waifurtunes-v1.0.5/WaifurTunes_v1.0.5_PTBR_EN_ES_OTA.apk',
      apk_sha256: '065ecf187e9e09575465298046078fdcd0eaf3b1d4df64619b8737dadebd7006',
      apk_changelog: 'Créditos oficiais @Kozcuogludev + Seletor de idioma nativo PT-BR/EN/ES em tempo real + Central OTA com permissão de atualização de APK e Patch no Android 16.',
      apk_mandatory: false
    };
    sendJson(res, 200, wtManifest);
    return;
  }

  // 2C-MBM. Monster Black Market PT-BR — Página Pública, Painel Admin, Manifesto OTA e Telemetria
  const ensureMbmStats = () => {
    if (!stats.mbm) {
      stats.mbm = {
        totals: { sessions: 0, otaUpdates: 0 },
        users: {},
        events: [],
        latestPush: null,
        manifest: {
          patch_version: 1,
          apk_version_code: 1,
          patch_url: '',
          patch_sha256: '',
          apk_url: '',
          apk_sha256: '',
          changelog: 'Port Android arm64-v8a + Tradução PT-BR completa (1.855 linhas) + Seletor nativo de idioma + Popup HentaiGames.'
        }
      };
    }
    return stats.mbm;
  };
  if (pathname === '/mbm' || pathname === '/mbm/') {
    try {
      const html = fs.readFileSync(MBM_PAGE_HTML_FILE, 'utf8');
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(html);
    } catch (err) {
      sendJson(res, 500, { error: 'mbm_page.html nao encontrado' });
    }
    return;
  }
  if (pathname === '/mbm-admin' || pathname === '/mbm-admin/' || pathname === '/painel-mbm') {
    try {
      const html = fs.readFileSync(MBM_ADMIN_HTML_FILE, 'utf8');
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(html);
    } catch (err) {
      sendJson(res, 500, { error: 'mbm_admin.html nao encontrado' });
    }
    return;
  }
  if (pathname === '/api/mbm/manifest' && req.method === 'GET') {
    const mbm = ensureMbmStats();
    sendJson(res, 200, mbm.manifest);
    return;
  }
  if (pathname === '/api/mbm/heartbeat' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const now = Date.now();
    const mbm = ensureMbmStats();
    const deviceId = String(body.deviceId || 'anon').slice(0, 64);
    const device = String(body.device || 'Android').slice(0, 64);
    const locale = String(body.locale || 'pt-br').slice(0, 16);
    const patchVersion = Number(body.patchVersion) || 1;
    const ev = String(body.event || 'ping').slice(0, 32);
    mbmOnline.set(deviceId, { deviceId, device, locale, patchVersion, lastSeen: now });
    if (!mbm.users[deviceId]) mbm.users[deviceId] = { device, firstSeen: now, sessions: 0 };
    mbm.users[deviceId].lastSeen = now;
    mbm.users[deviceId].locale = locale;
    mbm.users[deviceId].patchVersion = patchVersion;
    const pushMbmEv = (tag, text) => {
      mbm.events.unshift({ ts: now, tag, text });
      if (mbm.events.length > 150) mbm.events.length = 150;
    };
    if (ev === 'start' || ev === 'launch') {
      mbm.totals.sessions += 1;
      mbm.users[deviceId].sessions += 1;
      pushMbmEv('Entrada', `${device} iniciou o jogo • ${locale} • Patch v${patchVersion}`);
    } else if (ev === 'ota_applied') {
      mbm.totals.otaUpdates += 1;
      pushMbmEv('OTA', `${device} aplicou Patch v${patchVersion}`);
    } else if (ev === 'lang_change') {
      pushMbmEv('Idioma', `${device} mudou idioma para ${locale}`);
    }
    markDirty();
    sendJson(res, 200, { ok: true, online: mbmOnline.size, push: mbm.latestPush || null });
    return;
  }
  if (pathname.startsWith('/api/mbm/admin/')) {
    const pass = String(req.headers['x-admin-password'] || '');
    if (pass !== ADMIN_PASSWORD) {
      sendJson(res, 401, { error: 'Senha inválida' });
      return;
    }
    const mbm = ensureMbmStats();
    const now = Date.now();
    for (const [k, v] of mbmOnline.entries()) {
      if (now - v.lastSeen > MBM_ONLINE_TTL_MS) mbmOnline.delete(k);
    }
    if (pathname === '/api/mbm/admin/stats' && req.method === 'GET') {
      sendJson(res, 200, {
        online: mbmOnline.size,
        totals: mbm.totals,
        uniqueUsers: Object.keys(mbm.users || {}).length,
        manifest: mbm.manifest,
        events: mbm.events || []
      });
      return;
    }
    if (pathname === '/api/mbm/admin/manifest' && req.method === 'POST') {
      const body = await readJsonBody(req);
      mbm.manifest = Object.assign({}, mbm.manifest, {
        patch_version: Number(body.patch_version) || mbm.manifest.patch_version || 1,
        apk_version_code: Number(body.apk_version_code) || mbm.manifest.apk_version_code || 1,
        patch_url: String(body.patch_url || ''),
        patch_sha256: String(body.patch_sha256 || ''),
        apk_url: String(body.apk_url || ''),
        apk_sha256: String(body.apk_sha256 || ''),
        changelog: String(body.changelog || '')
      });
      markDirty();
      sendJson(res, 200, { ok: true, manifest: mbm.manifest });
      return;
    }
    if (pathname === '/api/mbm/admin/push' && req.method === 'POST') {
      const body = await readJsonBody(req);
      mbm.latestPush = { id: Date.now(), title: String(body.title || ''), body: String(body.body || '') };
      markDirty();
      sendJson(res, 200, { ok: true, push: mbm.latestPush });
      return;
    }
  }

  // 2D. Telemetria & Heartbeat em tempo real do jogo MiSide PT-BR/ES
  if (pathname === '/api/miside/heartbeat' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const now = Date.now();
    const ip = getClientIp(req);
    const deviceId = String(body.deviceId || body.device_id || '').trim().slice(0, 64) ||
      ('ms_' + crypto.createHash('sha1').update(ip + '|' + String(body.device || body.model || '')).digest('hex').slice(0, 12));
    const device = String(body.device || body.model || 'Android').slice(0, 48);
    const osName = String(body.os || ('Android API ' + (body.sdk_int || '?'))).slice(0, 28);
    const locale = String(body.locale || body.lang || 'pt').slice(0, 16);
    const versionCode = parseInt(body.versionCode || body.version_code || '3', 10) || 3;
    const patchVersion = parseInt(body.patchVersion || body.patch_version || '1', 10) || 1;
    const ev = String(body.event || 'heartbeat').slice(0, 32);
    const sceneName = String(body.sceneName || '').trim().slice(0, 96);
    const isGameplayScene = (s) => !!s && !['SceneMenu', 'SceneAihasto', 'SceneLoading'].includes(s);

    if (!store.miside) store.miside = createDefaultMisideStore();
    const ms = store.miside;
    if (!ms.accounts || typeof ms.accounts !== 'object') ms.accounts = {};
    if (!ms.cloudSaves || typeof ms.cloudSaves !== 'object') ms.cloudSaves = {};
    if (!Array.isArray(ms.commands)) ms.commands = [];

    // Resolve ou cria Account ID permanente (MSD-XXXXXX)
    let accountCode = String(body.accountCode || '').trim().toUpperCase().slice(0, 24);
    if (accountCode && !ms.accounts[accountCode]) {
      accountCode = '';
    }
    if (!accountCode && ms.users[deviceId] && ms.users[deviceId].accountCode && ms.accounts[ms.users[deviceId].accountCode]) {
      accountCode = ms.users[deviceId].accountCode;
    }
    if (!accountCode) {
      for (const [ac, accObj] of Object.entries(ms.accounts)) {
        if (Array.isArray(accObj.deviceIds) && accObj.deviceIds.includes(deviceId)) {
          accountCode = ac;
          break;
        }
      }
    }
    if (!accountCode) {
      const h = crypto.createHash('sha1').update('miside_acc_' + deviceId).digest('hex').slice(0, 6).toUpperCase();
      accountCode = 'MSD-' + h;
      while (ms.accounts[accountCode]) {
        accountCode = 'MSD-' + crypto.randomBytes(3).toString('hex').toUpperCase();
      }
      ms.accounts[accountCode] = { accountCode, deviceIds: [deviceId], createdAt: now, lastSeen: now };
    } else {
      const acc = ms.accounts[accountCode];
      if (!Array.isArray(acc.deviceIds)) acc.deviceIds = [];
      if (!acc.deviceIds.includes(deviceId)) acc.deviceIds.push(deviceId);
      acc.lastSeen = now;
    }

    const dKey = dayKey(now);
    if (!ms.daily[dKey]) {
      ms.daily[dKey] = { sessions: 0, uniqueUsers: [], peakOnline: 0, otaUpdates: 0 };
    }
    const dayBucket = ms.daily[dKey];

    let onlineEntry = misideOnline.get(deviceId);
    if (!onlineEntry) {
      onlineEntry = {
        deviceId,
        accountCode,
        device,
        os: osName,
        locale,
        versionCode,
        patchVersion,
        ip: maskIp(ip),
        firstConnectedAt: now,
        lastPingAt: now
      };
      misideOnline.set(deviceId, onlineEntry);
    } else {
      onlineEntry.accountCode = accountCode;
      onlineEntry.lastPingAt = now;
      onlineEntry.locale = locale;
      onlineEntry.versionCode = versionCode;
      onlineEntry.patchVersion = patchVersion;
      onlineEntry.device = device;
      onlineEntry.os = osName;
    }

    if (misideOnline.size > ms.totals.peakOnline) {
      ms.totals.peakOnline = misideOnline.size;
      ms.totals.peakOnlineAt = now;
    }
    if (misideOnline.size > dayBucket.peakOnline) {
      dayBucket.peakOnline = misideOnline.size;
    }

    let userRec = ms.users[deviceId];
    if (!userRec) {
      userRec = {
        deviceId,
        accountCode,
        device,
        os: osName,
        locale,
        versionCode,
        patchVersion,
        firstSeen: now,
        lastSeen: now,
        sessions: 0,
        ip: maskIp(ip)
      };
      ms.users[deviceId] = userRec;
    }
    userRec.accountCode = accountCode;
    userRec.lastSeen = now;
    userRec.locale = locale;
    userRec.versionCode = versionCode;
    userRec.patchVersion = patchVersion;
    userRec.device = device;
    userRec.os = osName;
    if (isGameplayScene(sceneName)) {
      userRec.lastScene = sceneName;
    }
    pushUnique(dayBucket.uniqueUsers, deviceId);

    function pushMsEvent(type, detail) {
      ms.recentEvents.unshift({ ts: now, type, detail });
      if (ms.recentEvents.length > 150) ms.recentEvents.length = 150;
    }

    if (ev === 'app_open' || ev === 'open') {
      ms.totals.sessions += 1;
      userRec.sessions += 1;
      dayBucket.sessions += 1;
      pushMsEvent('Acesso', `${device} (${deviceId.slice(0, 8)}) • ${locale} • v${versionCode} p${patchVersion}`);
    } else if (ev === 'patch_ok' || ev === 'ota_applied') {
      ms.totals.otaUpdates += 1;
      dayBucket.otaUpdates += 1;
      pushMsEvent('Patch OTA', `${device} aplicou Patch v${patchVersion}`);
    } else if (ev === 'apk_update_start' || ev === 'apk_update_ready') {
      ms.totals.apkUpdates = (ms.totals.apkUpdates || 0) + 1;
      pushMsEvent('APK Update', `${device}: ${ev} (${body.details || ''})`);
    } else if (ev === 'lang_selected' || ev === 'lang_change') {
      pushMsEvent('Idioma', `${device} trocou idioma para ${body.details || locale}`);
    } else if (ev === 'push_shown') {
      pushMsEvent('Push', `${device} recebeu push ${body.details || ''}`);
    } else if (ev === 'popup_open') {
      pushMsEvent('Popup', `${device} abriu popup DeveSerBug`);
    } else if (ev === 'bonus_claimed') {
      const bid = String(body.bonusId || body.details || '').split(':')[0].trim();
      if (Array.isArray(ms.bonuses) && bid) {
        const b = ms.bonuses.find(x => x.id === bid);
        if (b) {
          if (!Array.isArray(b.claimedBy)) b.claimedBy = [];
          if (!b.claimedBy.includes(deviceId)) b.claimedBy.push(deviceId);
          if (!Array.isArray(b.seenDetails)) b.seenDetails = [];
          if (!b.seenDetails.some(s => s.deviceId === deviceId || s.accountCode === accountCode)) {
            b.seenDetails.push({ deviceId, accountCode, device, ts: now });
          }
        }
      }
      pushMsEvent('Bônus', `${device} (${accountCode}) viu/resgatou bônus ${body.details || ''}`);
    } else if (ev === 'cmd_ok' || ev === 'cmd_seen') {
      const cid = String(body.details || '').split(':')[0].trim();
      if (Array.isArray(ms.commands) && cid) {
        const c = ms.commands.find(x => x.id === cid);
        if (c) {
          if (!Array.isArray(c.executedBy)) c.executedBy = [];
          if (!c.executedBy.includes(accountCode)) c.executedBy.push(accountCode);
          if (!Array.isArray(c.seenDetails)) c.seenDetails = [];
          if (!c.seenDetails.some(s => s.accountCode === accountCode)) {
            c.seenDetails.push({ deviceId, accountCode, device, ts: now });
          }
        }
      }
      pushMsEvent('Comando', `${device} (${accountCode}) ${ev === 'cmd_seen' ? 'viu' : 'executou'} ${body.details || ''}`);
    } else if (ev === 'tama_diag') {
      pushMsEvent('TamaDiag', `${device} (${accountCode}): ${String(body.details || '').slice(0, 220)}`);
    } else if (ev === 'cloud_save' || ev === 'cloud_restore') {
      pushMsEvent(ev === 'cloud_save' ? 'Cloud Save' : 'Cloud Restore', `${device} (${accountCode}) ${body.details || ''}`);
    }

    let pendingBonus = null;
    if (Array.isArray(ms.bonuses)) {
      const found = ms.bonuses.find(b =>
        (b.targetDeviceId === 'ALL' || b.targetDeviceId === deviceId || b.targetDeviceId === accountCode) &&
        !b.claimedBy.includes(deviceId)
      );
      if (found) {
        pendingBonus = { id: found.id, amount: found.amount, reason: found.reason };
      }
    }

    let pendingCommand = null;
    if (Array.isArray(ms.commands)) {
      const cmd = ms.commands.find(c =>
        (c.target === 'ALL' || c.target === deviceId || c.target === accountCode) &&
        !c.executedBy.includes(accountCode)
      );
      if (cmd) {
        pendingCommand = { id: cmd.id, type: cmd.type, argStr: cmd.argStr, argNum: cmd.argNum };
      }
    }

    const csMeta = ms.cloudSaves && ms.cloudSaves[accountCode];
    const lastScene = (csMeta && isGameplayScene(csMeta.sceneName) ? csMeta.sceneName : '') ||
      (userRec && isGameplayScene(userRec.lastScene) ? userRec.lastScene : '');
    markDirty();
    sendJson(res, 200, {
      ok: true,
      misideOnline: misideOnline.size,
      accountCode,
      hasCloudSave: !!csMeta,
      cloudSaveUpdatedAt: csMeta ? csMeta.updatedAt : 0,
      lastScene,
      push: ms.latestPush || null,
      pendingBonus,
      pendingCommand
    });
    return;
  }

  // 2D-2. Cloud Save (upload do progresso ZIP Base64)
  if (pathname === '/api/miside/cloud-save' && req.method === 'POST') {
    const body = await readJsonBody(req, 4 * 1024 * 1024);
    const now = Date.now();
    const deviceId = String(body.deviceId || '').trim().slice(0, 64);
    let accountCode = String(body.accountCode || '').trim().toUpperCase().slice(0, 24);
    const saveZipB64 = String(body.saveZipB64 || '');
    const sceneName = String(body.sceneName || '').trim().slice(0, 80);
    const saveHash = String(body.saveHash || '').trim().slice(0, 64);

    if (!store.miside) store.miside = createDefaultMisideStore();
    const ms = store.miside;
    if (!ms.accounts) ms.accounts = {};
    if (!ms.cloudSaves) ms.cloudSaves = {};

    if (!accountCode && deviceId && ms.users[deviceId]) accountCode = ms.users[deviceId].accountCode || '';
    if (!accountCode || !saveZipB64 || saveZipB64.length > 3 * 1024 * 1024) {
      sendJson(res, 400, { ok: false, error: 'Dados de save invalidos ou excedem limite.' });
      return;
    }

    try {
      const savesDir = path.join(DATA_DIR, 'miside_saves');
      if (!fs.existsSync(savesDir)) fs.mkdirSync(savesDir, { recursive: true });
      const saveName = accountCode.replace(/[^A-Z0-9_-]/g, '') + '.json';
      const saveFile = path.join(savesDir, saveName);
      const prevMeta = ms.cloudSaves && ms.cloudSaves[accountCode];
      const isValidScene = (s) => !!s && !['SceneMenu', 'SceneAihasto', 'SceneLoading'].includes(s);
      const effectiveScene = isValidScene(sceneName) ? sceneName : ((prevMeta && isValidScene(prevMeta.sceneName)) ? prevMeta.sceneName : '');
      const payload = { accountCode, deviceId, sceneName: effectiveScene, saveHash, saveZipB64, updatedAt: now };
      fs.writeFileSync(saveFile, JSON.stringify(payload), 'utf8');
      ghSaveQueue.add(saveName);
      ms.cloudSaves[accountCode] = {
        accountCode,
        deviceId,
        sceneName: effectiveScene,
        saveHash,
        sizeBytes: Buffer.byteLength(saveZipB64, 'base64'),
        updatedAt: now
      };
      markDirty();
      sendJson(res, 200, { ok: true, accountCode, updatedAt: now });
    } catch (err) {
      sendJson(res, 500, { ok: false, error: err.message });
    }
    return;
  }

  // 2D-3. Cloud Save (download do progresso)
  if (pathname === '/api/miside/cloud-save' && req.method === 'GET') {
    if (!store.miside) store.miside = createDefaultMisideStore();
    const ms = store.miside;
    const deviceId = String(urlObj.searchParams.get('deviceId') || '').trim().slice(0, 64);
    let accountCode = String(urlObj.searchParams.get('accountCode') || '').trim().toUpperCase().slice(0, 24);
    if (!accountCode && deviceId && ms.users[deviceId]) accountCode = ms.users[deviceId].accountCode || '';
    if (!accountCode) {
      sendJson(res, 404, { ok: false, error: 'Conta nao encontrada.' });
      return;
    }
    const saveFile = path.join(DATA_DIR, 'miside_saves', accountCode.replace(/[^A-Z0-9_-]/g, '') + '.json');
    if (!fs.existsSync(saveFile)) {
      sendJson(res, 404, { ok: false, error: 'Nenhum save na nuvem.' });
      return;
    }
    try {
      const parsed = JSON.parse(fs.readFileSync(saveFile, 'utf8'));
      sendJson(res, 200, {
        ok: true,
        accountCode,
        sceneName: parsed.sceneName || '',
        saveHash: parsed.saveHash || '',
        saveZipB64: parsed.saveZipB64 || '',
        updatedAt: parsed.updatedAt || 0
      });
    } catch (err) {
      sendJson(res, 500, { ok: false, error: err.message });
    }
    return;
  }

  // 2D-4. Recuperar / vincular conta por AccountCode (ao trocar de aparelho)
  if (pathname === '/api/miside/account/recover' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const now = Date.now();
    const deviceId = String(body.deviceId || '').trim().slice(0, 64);
    const accountCode = String(body.accountCode || '').trim().toUpperCase().slice(0, 24);
    if (!store.miside) store.miside = createDefaultMisideStore();
    const ms = store.miside;
    if (!ms.accounts || !ms.accounts[accountCode]) {
      sendJson(res, 404, { ok: false, error: 'Codigo de conta nao encontrado.' });
      return;
    }
    const acc = ms.accounts[accountCode];
    if (deviceId) {
      if (!Array.isArray(acc.deviceIds)) acc.deviceIds = [];
      if (!acc.deviceIds.includes(deviceId)) acc.deviceIds.push(deviceId);
      if (ms.users[deviceId]) ms.users[deviceId].accountCode = accountCode;
      if (misideOnline.has(deviceId)) misideOnline.get(deviceId).accountCode = accountCode;
    }
    acc.lastSeen = now;
    let saveData = null;
    const saveFile = path.join(DATA_DIR, 'miside_saves', accountCode.replace(/[^A-Z0-9_-]/g, '') + '.json');
    if (fs.existsSync(saveFile)) {
      try {
        saveData = JSON.parse(fs.readFileSync(saveFile, 'utf8'));
      } catch (_) {}
    }
    if (!Array.isArray(ms.recentEvents)) ms.recentEvents = [];
    ms.recentEvents.unshift({ ts: now, type: 'Conta Vinculada', detail: `${accountCode} vinculada ao dispositivo ${deviceId.slice(0, 12)}` });
    markDirty();
    sendJson(res, 200, {
      ok: true,
      accountCode,
      hasCloudSave: !!saveData,
      sceneName: saveData ? (saveData.sceneName || '') : '',
      saveZipB64: saveData ? (saveData.saveZipB64 || '') : '',
      updatedAt: saveData ? (saveData.updatedAt || 0) : 0
    });
    return;
  }

  // 2E. Manifesto OTA & Push dinamico do MiSide
  if (pathname === '/api/miside/manifest' && req.method === 'GET') {
    if (!store.miside) store.miside = createDefaultMisideStore();
    const ms = store.miside;
    const cfg = Object.assign({}, createDefaultMisideStore().otaConfig, ms.otaConfig || {});
    const lp = ms.latestPush;
    sendJson(res, 200, {
      app: 'miside_mod',
      patch_version: cfg.patch_version,
      version_name: cfg.version_name,
      patch_url: cfg.patch_url,
      patch_sha256: cfg.patch_sha256,
      changelog: cfg.changelog,
      cumulative: true,
      apk_version_code: cfg.apk_version_code,
      apk_version_name: cfg.apk_version_name,
      apk_url: cfg.apk_url,
      apk_sha256: cfg.apk_sha256,
      apk_changelog: cfg.apk_changelog,
      apk_mandatory: !!cfg.apk_mandatory,
      push_id: lp ? lp.id : '',
      push_title: lp ? lp.title : '',
      push_body: lp ? lp.body : '',
      push_url: lp ? (lp.url || '') : '',
      telegram_url: 'https://t.me/hentaigamestranslated'
    });
    return;
  }

  // 2F. Painel Web Admin dedicado do MiSide (/miside-admin ou /miside)
  if (pathname === '/miside-admin' || pathname === '/miside-admin/' || pathname === '/miside' || pathname === '/painel-miside') {
    try {
      const html = fs.readFileSync(MISIDE_ADMIN_HTML_FILE, 'utf8');
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(html);
    } catch (err) {
      sendJson(res, 500, { error: 'miside_admin.html nao encontrado' });
    }
    return;
  }

  // 2G. Manifesto OTA dinamico do RodoCam (/api/rodocam/manifest)
  if (pathname === '/api/rodocam/manifest' && req.method === 'GET') {
    if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
    const rc = store.rodocam;
    rc.totals.otaChecks = (rc.totals.otaChecks || 0) + 1;
    const cfg = Object.assign({}, createDefaultRodocamStore().otaConfig, rc.otaConfig || {});
    sendJson(res, 200, {
      app: 'rodocam',
      versionCode: cfg.versionCode,
      versionName: cfg.versionName,
      mandatory: !!cfg.mandatory,
      changelog: cfg.changelog,
      apkUrl: cfg.apkUrl,
      sha256: cfg.sha256 || ''
    });
    return;
  }

  // 2H. Telemetria leve do RodoCam (/api/rodocam/telemetry)
  if (pathname === '/api/rodocam/telemetry' && req.method === 'POST') {
    if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
    const rc = store.rodocam;
    const body = await readJsonBody(req);
    const ip = getClientIp(req);
    const key = crypto.createHash('sha1').update(`${ip}|${body.platform || 'android'}`).digest('hex').slice(0, 12);
    const now = Date.now();
    rc.totals.opens = (rc.totals.opens || 0) + 1;
    const u = rc.users[key] || {
      id: key,
      firstSeen: now,
      lastSeen: now,
      opens: 0,
      versionCode: 0,
      versionName: '-',
      platform: 'android',
      reportsCount: 0
    };
    u.lastSeen = now;
    u.opens = (u.opens || 0) + 1;
    u.versionCode = parseInt(body.versionCode || u.versionCode, 10) || u.versionCode;
    u.versionName = String(body.versionName || u.versionName).slice(0, 32);
    u.platform = String(body.platform || u.platform).slice(0, 24);
    if (body.reportsCount !== undefined) u.reportsCount = parseInt(body.reportsCount, 10) || 0;
    rc.users[key] = u;
    rodocamOnline.set(key, { ...u, lastPingAt: now });
    for (const [k, v] of rodocamOnline.entries()) {
      if (now - v.lastPingAt > RODOCAM_ONLINE_TTL_MS) rodocamOnline.delete(k);
    }
    if (rodocamOnline.size > (rc.totals.peakOnline || 0)) {
      rc.totals.peakOnline = rodocamOnline.size;
      rc.totals.peakOnlineAt = now;
    }
    if (!Array.isArray(rc.recentEvents)) rc.recentEvents = [];
    rc.recentEvents.unshift({
      ts: now,
      type: String(body.event || 'open').slice(0, 24),
      detail: `v${u.versionName} (build ${u.versionCode}) • ${u.reportsCount} alertas`
    });
    if (rc.recentEvents.length > 120) rc.recentEvents.length = 120;
    storeDirty = true;
    sendJson(res, 200, { ok: true });
    return;
  }

  // 2I. Alertas comunitarios sincronizados do RodoCam (/api/rodocam/reports)
  if (pathname === '/api/rodocam/reports' && req.method === 'GET') {
    if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
    if (!Array.isArray(store.rodocam.reports)) store.rodocam.reports = [];
    const lat = parseFloat(parsedUrl.searchParams.get('lat') || '');
    const lng = parseFloat(parsedUrl.searchParams.get('lng') || '');
    const radiusKm = parseFloat(parsedUrl.searchParams.get('radiusKm') || '150');
    const now = Date.now();
    // Expira alertas temporarios (policia/acidente/obra) apos 12h; fisicos (viaduto/peso) duram 30 dias
    store.rodocam.reports = store.rodocam.reports.filter((r) => {
      const ttl = r.isPhysical ? 30 * 24 * 3600 * 1000 : 12 * 3600 * 1000;
      return (now - (r.createdAt || now)) < ttl;
    });
    let list = store.rodocam.reports;
    if (!isNaN(lat) && !isNaN(lng) && !isNaN(radiusKm)) {
      list = list.filter((r) => {
        const dLat = (r.lat - lat) * 111.32;
        const dLng = (r.lng - lng) * 111.32 * Math.cos(lat * Math.PI / 180);
        return Math.sqrt(dLat * dLat + dLng * dLng) <= radiusKm;
      });
    }
    sendJson(res, 200, { reports: list.slice(0, 200) });
    return;
  }

  if (pathname === '/api/rodocam/reports' && req.method === 'POST') {
    const ip = getClientIp(req);
    const nowTs = Date.now();
    const lastPost = rodocamReportRateLimit.get(ip) || 0;
    if (nowTs - lastPost < 15000) {
      sendJson(res, 429, { error: 'Aguarde alguns segundos antes de enviar outro alerta.' });
      return;
    }
    rodocamReportRateLimit.set(ip, nowTs);
    if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
    if (!Array.isArray(store.rodocam.reports)) store.rodocam.reports = [];
    const body = await readJsonBody(req);
    const lat = parseFloat(body.lat);
    const lng = parseFloat(body.lng);
    if (isNaN(lat) || isNaN(lng)) {
      sendJson(res, 400, { error: 'lat/lng invalidos' });
      return;
    }
    const type = String(body.type || 'pothole').slice(0, 32);
    const physicalTypes = ['low_bridge', 'narrow_street', 'no_trucks', 'wrong_way', 'weight_limit'];
    const isPhysical = physicalTypes.includes(type);
    const report = {
      id: 'rc-' + Date.now() + '-' + crypto.randomBytes(3).toString('hex'),
      type,
      lat,
      lng,
      isPhysical,
      status: isPhysical ? 'confirmed_blocking' : 'active_warning',
      confidenceScore: 2.0,
      distinctConfirmations: 1,
      measuredValue: body.measuredValue !== undefined && body.measuredValue !== null ? Number(body.measuredValue) : null,
      description: body.description ? String(body.description).slice(0, 240) : null,
      createdAt: Date.now()
    };
    store.rodocam.reports.unshift(report);
    if (store.rodocam.reports.length > 500) store.rodocam.reports.length = 500;
    if (!Array.isArray(store.rodocam.recentEvents)) store.rodocam.recentEvents = [];
    store.rodocam.recentEvents.unshift({
      ts: Date.now(),
      type: 'Novo Alerta',
      detail: `${type} (${lat.toFixed(4)}, ${lng.toFixed(4)})`
    });
    saveStoreNow();
    sendJson(res, 200, { ok: true, report });
    return;
  }

  if (pathname.startsWith('/api/rodocam/reports/') && pathname.endsWith('/vote') && req.method === 'POST') {
    if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
    if (!Array.isArray(store.rodocam.reports)) store.rodocam.reports = [];
    const parts = pathname.split('/');
    const reportId = parts[4];
    const body = await readJsonBody(req);
    const confirm = body.vote === 'confirm' || body.confirm === true;
    const idx = store.rodocam.reports.findIndex((r) => r.id === reportId);
    if (idx !== -1) {
      if (confirm) {
        store.rodocam.reports[idx].distinctConfirmations = (store.rodocam.reports[idx].distinctConfirmations || 1) + 1;
        store.rodocam.reports[idx].confidenceScore = (store.rodocam.reports[idx].confidenceScore || 1) + 1;
      } else {
        store.rodocam.reports[idx].confidenceScore = (store.rodocam.reports[idx].confidenceScore || 1) - 1.5;
        if (store.rodocam.reports[idx].confidenceScore <= 0.5) {
          store.rodocam.reports.splice(idx, 1);
        }
      }
      saveStoreNow();
    }
    sendJson(res, 200, { ok: true });
    return;
  }

  // 2I-bis. Cache de POIs rodoviarios (radares/balancas/postos) com TTL de 6h por quadrante
  if (pathname === '/api/rodocam/pois' && req.method === 'GET') {
    const bbox = (parsedUrl.searchParams.get('bbox') || '').trim();
    if (!bbox || bbox.split(',').length !== 4) {
      sendJson(res, 400, { error: 'bbox invalido' });
      return;
    }
    const cached = rodocamPoiCache.get(bbox);
    if (cached && (Date.now() - cached.ts) < RODOCAM_POI_CACHE_TTL_MS) {
      sendJson(res, 200, { cached: true, elements: cached.elements });
      return;
    }
    const query = `[out:json][timeout:10];(node["highway"="speed_camera"](${bbox});node["amenity"="weighbridge"](${bbox});node["highway"="rest_area"](${bbox});node["amenity"="fuel"]["hgv"!="no"](${bbox});node["shop"="tyres"](${bbox}););out body 80;`;
    try {
      const elements = await new Promise((resolve, reject) => {
        const postData = 'data=' + encodeURIComponent(query);
        const r = https.request({
          hostname: 'maps.mail.ru',
          path: '/osm/tools/overpass/api/interpreter',
          method: 'POST',
          headers: {
            'Content-Type': 'application/x-www-form-urlencoded',
            'Content-Length': Buffer.byteLength(postData),
            'User-Agent': 'RodoCam-Server/1.0'
          }
        }, (resp) => {
          let raw = '';
          resp.on('data', (c) => (raw += c));
          resp.on('end', () => {
            try {
              const parsed = JSON.parse(raw);
              resolve(parsed.elements || []);
            } catch (e) { reject(e); }
          });
        });
        r.on('error', reject);
        r.write(postData);
        r.end();
      });
      if (rodocamPoiCache.size > 300) rodocamPoiCache.clear();
      rodocamPoiCache.set(bbox, { ts: Date.now(), elements });
      sendJson(res, 200, { cached: false, elements });
    } catch (err) {
      sendJson(res, 502, { error: 'Falha ao consultar POIs', elements: [] });
    }
    return;
  }

  // 2J. Painel Web Admin dedicado do RodoCam (/rodocam-admin ou /rodocam)
  if (pathname === '/rodocam-admin' || pathname === '/rodocam-admin/' || pathname === '/rodocam' || pathname === '/painel-rodocam') {
    try {
      const html = fs.readFileSync(RODOCAM_ADMIN_HTML_FILE, 'utf8');
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(html);
    } catch (err) {
      sendJson(res, 500, { error: 'rodocam_admin.html nao encontrado' });
    }
    return;
  }

  // 3. Painel Web Admin (/admin ou /dashboard)
  if (pathname === '/admin' || pathname === '/admin/' || pathname === '/dashboard') {
    try {
      const html = fs.readFileSync(ADMIN_HTML_FILE, 'utf8');
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(html);
    } catch (err) {
      sendJson(res, 500, { error: 'admin.html nao encontrado' });
    }
    return;
  }

  // 4. Login Admin
  if (pathname === '/api/admin/login' && req.method === 'POST') {
    const body = await readJsonBody(req);
    const pwd = String(body.password || '');
    if (pwd && pwd === ADMIN_PASSWORD) {
      const token = createAdminToken();
      sendJson(res, 200, { ok: true, token, expiresInMs: SESSION_TTL_MS });
    } else {
      sendJson(res, 401, { ok: false, error: 'Senha incorreta.' });
    }
    return;
  }

  // 5. Logout Admin
  if (pathname === '/api/admin/logout' && req.method === 'POST') {
    const auth = req.headers['authorization'] || '';
    if (auth.startsWith('Bearer ')) adminSessions.delete(auth.slice(7).trim());
    sendJson(res, 200, { ok: true });
    return;
  }

  // 6. Rotas protegidas do Admin
  if (pathname.startsWith('/api/admin/')) {
    if (!isAuthorizedAdmin(req, urlObj)) {
      sendJson(res, 401, { ok: false, error: 'Nao autorizado.' });
      return;
    }

    if (pathname === '/api/admin/stats' && req.method === 'GET') {
      sendJson(res, 200, buildAdminDashboardData());
      return;
    }

    if (pathname === '/api/admin/device-history' && req.method === 'GET') {
      const kind = String(urlObj.searchParams.get('kind') || 'game');
      const id = String(urlObj.searchParams.get('id') || '').trim();
      if (!id) return sendJson(res, 400, { ok: false, error: 'ID não informado.' });
      if (kind === 'web') {
        const v = store.uniqueVisitors[id];
        if (!v) return sendJson(res, 404, { ok: false, error: 'Visitante não encontrado.' });
        sendJson(res, 200, { ok: true, kind: 'web', device: Object.assign({}, v, { device: resolveDeviceModelName(v.device) }), history: v.accessHistory || [] });
        return;
      }
      const u = store.users[id];
      if (!u) return sendJson(res, 404, { ok: false, error: 'Dispositivo não encontrado.' });
      const devCrashes = (store.crashReports || []).filter((c) => c && c.deviceId === id).slice(0, 20);
      let livePlayer = null;
      for (const p of players.values()) {
        if (p.userKey === id) { livePlayer = p; break; }
      }
      const histCopy = (u.accessHistory || []).map((item) => {
        if (livePlayer && item && item.id && item.id === livePlayer.sessionId) {
          const liveDur = Math.max(0, Math.floor((Date.now() - (livePlayer.connectedAt || item.ts)) / 1000));
          return Object.assign({}, item, {
            status: 'online',
            durationSec: liveDur,
            maxSpeed: Math.max(item.maxSpeed || 0, livePlayer.sessionMaxSpeed || 0),
            messages: Math.max(item.messages || 0, livePlayer.sessionMessages || 0),
            city: (u.telemetry && u.telemetry.city) || item.city || 'Liberty City',
            fps: (u.telemetry && u.telemetry.fps) || item.fps || null
          });
        }
        return item;
      });
      sendJson(res, 200, { ok: true, kind: 'game', device: Object.assign({}, u, { lastDevice: resolveDeviceModelName(u.lastDevice) }), history: histCopy, crashes: devCrashes });
      return;
    }

    if (pathname === '/api/admin/rec/stats' && req.method === 'GET') {
      if (!store.rec) store.rec = createDefaultRecStore();
      const rec = store.rec;
      const now = Date.now();
      pruneRecOnline(now);
      const onlineList = Array.from(recOnline.values()).sort((a, b) => b.lastPingAt - a.lastPingAt);
      const onlineSet = new Set(onlineList.map(p => p.deviceId));
      const usersArr = Object.values(rec.users);
      const locales = {};
      const patchVersions = {};
      for (const u of usersArr) {
        const loc = u.locale || 'pt_BR';
        locales[loc] = (locales[loc] || 0) + 1;
        const pv = String(u.patchVersion || 1);
        patchVersions[pv] = (patchVersions[pv] || 0) + 1;
      }
      const daily = Object.entries(rec.daily)
        .sort((a, b) => b[0].localeCompare(a[0]))
        .slice(0, 30)
        .map(([date, b]) => ({
          date,
          sessions: b.sessions || 0,
          uniqueCount: (b.uniqueUsers || []).length,
          peakOnline: b.peakOnline || 0,
          otaUpdates: b.otaUpdates || 0
        }));
      const recentUsers = usersArr
        .sort((a, b) => (b.lastSeen || 0) - (a.lastSeen || 0))
        .slice(0, 50)
        .map(u => Object.assign({}, u, { isOnline: onlineSet.has(u.deviceId) }));
      sendJson(res, 200, {
        onlineCount: onlineList.length,
        onlinePlayers: onlineList,
        totals: rec.totals,
        uniqueUsersCount: usersArr.length,
        locales,
        patchVersions,
        daily,
        recentUsers,
        recentEvents: (rec.recentEvents || []).slice(0, 80),
        bugReports: (rec.bugReports || []).slice(0, 60),
        latestPush: rec.latestPush || null
      });
      return;
    }

    if (pathname === '/api/admin/rec/push' && req.method === 'POST') {
      if (!store.rec) store.rec = createDefaultRecStore();
      const body = await readJsonBody(req);
      if (body.clear) {
        store.rec.latestPush = null;
        saveStoreNow();
        sendJson(res, 200, { ok: true, push: null });
        return;
      }
      const title = String(body.title || 'REC PT-BR • Aviso').trim().slice(0, 64);
      const message = String(body.body || '').trim().slice(0, 240);
      if (!message) {
        sendJson(res, 400, { ok: false, error: 'Mensagem vazia.' });
        return;
      }
      const pushObj = {
        id: 'push_' + Date.now(),
        title: title || 'REC PT-BR • Aviso',
        body: message,
        ts: Date.now()
      };
      store.rec.latestPush = pushObj;
      if (!Array.isArray(store.rec.recentEvents)) store.rec.recentEvents = [];
      store.rec.recentEvents.unshift({ ts: pushObj.ts, type: 'Push App', detail: `${pushObj.title}: ${pushObj.body}` });
      if (store.rec.recentEvents.length > 120) store.rec.recentEvents.length = 120;
      saveStoreNow();
      sendJson(res, 200, { ok: true, push: pushObj });
      return;
    }

    if (pathname === '/api/admin/rec/reset' && req.method === 'POST') {
      store.rec = createDefaultRecStore();
      recOnline.clear();
      saveStoreNow();
      sendJson(res, 200, { ok: true });
      return;
    }

    if (pathname === '/api/admin/miside/stats' && req.method === 'GET') {
      if (!store.miside) store.miside = createDefaultMisideStore();
      const ms = store.miside;
      const now = Date.now();
      for (const [did, p] of misideOnline.entries()) {
        if (now - p.lastPingAt > MISIDE_ONLINE_TTL_MS) misideOnline.delete(did);
      }
      const onlineList = Array.from(misideOnline.values()).sort((a, b) => b.lastPingAt - a.lastPingAt);
      const usersArr = Object.values(ms.users);
      const locales = {};
      const patchVersions = {};
      for (const u of usersArr) {
        const loc = u.locale || 'pt';
        locales[loc] = (locales[loc] || 0) + 1;
        const pv = String(u.patchVersion || 1);
        patchVersions[pv] = (patchVersions[pv] || 0) + 1;
      }
      const daily = Object.entries(ms.daily)
        .sort((a, b) => b[0].localeCompare(a[0]))
        .slice(0, 30)
        .map(([date, b]) => ({
          date,
          sessions: b.sessions || 0,
          uniqueCount: (b.uniqueUsers || []).length,
          peakOnline: b.peakOnline || 0,
          otaUpdates: b.otaUpdates || 0
        }));
      const recentUsers = usersArr
        .sort((a, b) => (b.lastSeen || 0) - (a.lastSeen || 0))
        .slice(0, 80);
      sendJson(res, 200, {
        onlineCount: onlineList.length,
        onlinePlayers: onlineList,
        totals: ms.totals,
        uniqueUsersCount: usersArr.length,
        locales,
        patchVersions,
        daily,
        recentUsers,
        recentEvents: (ms.recentEvents || []).slice(0, 80),
        latestPush: ms.latestPush || null,
        bonuses: (ms.bonuses || []).slice(0, 20),
        commands: (ms.commands || []).slice(0, 20),
        accountsCount: Object.keys(ms.accounts || {}).length,
        cloudSaves: Object.values(ms.cloudSaves || {}).sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0)).slice(0, 50),
        otaConfig: Object.assign({}, createDefaultMisideStore().otaConfig, ms.otaConfig || {}),
        backupStatus: ghSyncStatus
      });
      return;
    }

    if (pathname === '/api/admin/backup/sync' && req.method === 'POST') {
      saveStoreNow();
      const resSync = await syncToGithubNow(true);
      sendJson(res, resSync.ok ? 200 : 400, Object.assign({ backupStatus: ghSyncStatus }, resSync));
      return;
    }

    if (pathname === '/api/admin/backup/export' && req.method === 'GET') {
      sendJson(res, 200, { ok: true, exportedAt: Date.now(), store });
      return;
    }

    if (pathname === '/api/admin/backup/import' && req.method === 'POST') {
      const body = await readJsonBody(req, 6 * 1024 * 1024);
      const incoming = (body && body.store && typeof body.store === 'object') ? body.store : body;
      if (!incoming || typeof incoming !== 'object' || (!incoming.miside && !incoming.users && !incoming.rec)) {
        sendJson(res, 400, { ok: false, error: 'JSON de backup invalido.' });
        return;
      }
      mergeParsedIntoStore(incoming);
      saveStoreNow();
      syncToGithubNow(true);
      sendJson(res, 200, {
        ok: true,
        misideUsers: Object.keys((store.miside && store.miside.users) || {}).length,
        misideAccounts: Object.keys((store.miside && store.miside.accounts) || {}).length
      });
      return;
    }

    if (pathname === '/api/admin/miside/command' && req.method === 'POST') {
      if (!store.miside) store.miside = createDefaultMisideStore();
      if (!Array.isArray(store.miside.commands)) store.miside.commands = [];
      const body = await readJsonBody(req);
      if (body.clear) {
        store.miside.commands = [];
        saveStoreNow();
        sendJson(res, 200, { ok: true, commands: [] });
        return;
      }
      const type = String(body.type || '').trim().slice(0, 32);
      const target = String(body.target || 'ALL').trim().slice(0, 64) || 'ALL';
      const argStr = String(body.argStr || '').trim().slice(0, 240);
      const argNum = Number(body.argNum || 0) || 0;
      if (!type) {
        sendJson(res, 400, { ok: false, error: 'Tipo de comando obrigatorio.' });
        return;
      }
      const cmdObj = {
        id: 'ms_cmd_' + Date.now(),
        target,
        type,
        argStr,
        argNum,
        ts: Date.now(),
        executedBy: []
      };
      store.miside.commands.unshift(cmdObj);
      if (store.miside.commands.length > 50) store.miside.commands.length = 50;
      if (!Array.isArray(store.miside.recentEvents)) store.miside.recentEvents = [];
      store.miside.recentEvents.unshift({
        ts: cmdObj.ts,
        type: 'Comando Enviado',
        detail: `${type} (${argStr || argNum}) -> ${target}`
      });
      saveStoreNow();
      sendJson(res, 200, { ok: true, command: cmdObj });
      return;
    }

    if (pathname === '/api/admin/miside/bonus' && req.method === 'POST') {
      if (!store.miside) store.miside = createDefaultMisideStore();
      if (!Array.isArray(store.miside.bonuses)) store.miside.bonuses = [];
      const body = await readJsonBody(req);
      if (body.clear) {
        store.miside.bonuses = [];
        saveStoreNow();
        sendJson(res, 200, { ok: true, bonuses: [] });
        return;
      }
      const amount = parseInt(body.amount || '0', 10);
      if (!amount || amount <= 0 || amount > 1000000) {
        sendJson(res, 400, { ok: false, error: 'Quantidade de moedas inválida (1 a 1000000).' });
        return;
      }
      const targetDeviceId = String(body.targetDeviceId || 'ALL').trim().slice(0, 64) || 'ALL';
      const reason = String(body.reason || 'Bônus enviado pelo painel!').trim().slice(0, 120);
      const bonusObj = {
        id: 'ms_bonus_' + Date.now(),
        targetDeviceId,
        amount,
        reason,
        ts: Date.now(),
        claimedBy: []
      };
      store.miside.bonuses.unshift(bonusObj);
      if (store.miside.bonuses.length > 50) store.miside.bonuses.length = 50;
      if (!Array.isArray(store.miside.recentEvents)) store.miside.recentEvents = [];
      store.miside.recentEvents.unshift({
        ts: bonusObj.ts,
        type: 'Bônus Enviado',
        detail: `+${amount} moedas -> ${targetDeviceId} (${reason})`
      });
      saveStoreNow();
      sendJson(res, 200, { ok: true, bonus: bonusObj });
      return;
    }

    if (pathname === '/api/admin/miside/push' && req.method === 'POST') {
      if (!store.miside) store.miside = createDefaultMisideStore();
      const body = await readJsonBody(req);
      if (body.clear) {
        store.miside.latestPush = null;
        saveStoreNow();
        sendJson(res, 200, { ok: true, push: null });
        return;
      }
      const title = String(body.title || 'MiSide PT-BR/ES • Aviso').trim().slice(0, 64);
      const message = String(body.body || '').trim().slice(0, 240);
      const url = String(body.url || '').trim().slice(0, 256);
      if (!message) {
        sendJson(res, 400, { ok: false, error: 'Mensagem vazia.' });
        return;
      }
      const pushObj = {
        id: 'ms_push_' + Date.now(),
        title: title || 'MiSide PT-BR/ES • Aviso',
        body: message,
        url,
        ts: Date.now()
      };
      store.miside.latestPush = pushObj;
      if (!Array.isArray(store.miside.recentEvents)) store.miside.recentEvents = [];
      store.miside.recentEvents.unshift({ ts: pushObj.ts, type: 'Push App', detail: `${pushObj.title}: ${pushObj.body}` });
      if (store.miside.recentEvents.length > 150) store.miside.recentEvents.length = 150;
      saveStoreNow();
      sendJson(res, 200, { ok: true, push: pushObj });
      return;
    }

    if (pathname === '/api/admin/miside/ota' && req.method === 'POST') {
      if (!store.miside) store.miside = createDefaultMisideStore();
      const body = await readJsonBody(req);
      const cur = Object.assign({}, createDefaultMisideStore().otaConfig, store.miside.otaConfig || {});
      cur.patch_version = parseInt(body.patch_version || cur.patch_version, 10) || cur.patch_version;
      cur.version_name = String(body.version_name || cur.version_name).trim().slice(0, 48);
      cur.patch_url = String(body.patch_url !== undefined ? body.patch_url : cur.patch_url).trim().slice(0, 512);
      cur.patch_sha256 = String(body.patch_sha256 !== undefined ? body.patch_sha256 : cur.patch_sha256).trim().slice(0, 128);
      cur.changelog = String(body.changelog !== undefined ? body.changelog : cur.changelog).trim().slice(0, 400);
      cur.apk_version_code = parseInt(body.apk_version_code || cur.apk_version_code, 10) || cur.apk_version_code;
      cur.apk_version_name = String(body.apk_version_name !== undefined ? body.apk_version_name : cur.apk_version_name).trim().slice(0, 48);
      cur.apk_url = String(body.apk_url !== undefined ? body.apk_url : cur.apk_url).trim().slice(0, 512);
      cur.apk_sha256 = String(body.apk_sha256 !== undefined ? body.apk_sha256 : cur.apk_sha256).trim().slice(0, 128);
      cur.apk_changelog = String(body.apk_changelog !== undefined ? body.apk_changelog : cur.apk_changelog).trim().slice(0, 400);
      cur.apk_mandatory = !!body.apk_mandatory;
      store.miside.otaConfig = cur;
      if (!Array.isArray(store.miside.recentEvents)) store.miside.recentEvents = [];
      store.miside.recentEvents.unshift({
        ts: Date.now(),
        type: 'OTA Config',
        detail: `Patch v${cur.patch_version} | APK v${cur.apk_version_code} (${cur.apk_version_name}) atualizado`
      });
      saveStoreNow();
      sendJson(res, 200, { ok: true, otaConfig: cur });
      return;
    }

    if (pathname === '/api/admin/miside/reset' && req.method === 'POST') {
      store.miside = createDefaultMisideStore();
      misideOnline.clear();
      saveStoreNow();
      sendJson(res, 200, { ok: true });
      return;
    }

    // Admin RodoCam: estatisticas + configuracao OTA
    if (pathname === '/api/admin/rodocam/stats' && req.method === 'GET') {
      if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
      const rc = store.rodocam;
      const now = Date.now();
      for (const [k, v] of rodocamOnline.entries()) {
        if (now - v.lastPingAt > RODOCAM_ONLINE_TTL_MS) rodocamOnline.delete(k);
      }
      const onlineList = Array.from(rodocamOnline.values()).sort((a, b) => b.lastPingAt - a.lastPingAt);
      const usersList = Object.values(rc.users || {}).sort((a, b) => (b.lastSeen || 0) - (a.lastSeen || 0)).slice(0, 100);
      sendJson(res, 200, {
        totals: rc.totals,
        onlineCount: onlineList.length,
        totalUsers: Object.keys(rc.users || {}).length,
        online: onlineList,
        users: usersList,
        recentEvents: (rc.recentEvents || []).slice(0, 60),
        otaConfig: Object.assign({}, createDefaultRodocamStore().otaConfig, rc.otaConfig || {})
      });
      return;
    }

    if (pathname === '/api/admin/rodocam/ota' && req.method === 'POST') {
      if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
      const body = await readJsonBody(req);
      const cur = Object.assign({}, createDefaultRodocamStore().otaConfig, store.rodocam.otaConfig || {});
      cur.versionCode = parseInt(body.versionCode || cur.versionCode, 10) || cur.versionCode;
      cur.versionName = String(body.versionName !== undefined ? body.versionName : cur.versionName).trim().slice(0, 48);
      cur.apkUrl = String(body.apkUrl !== undefined ? body.apkUrl : cur.apkUrl).trim().slice(0, 512);
      cur.sha256 = String(body.sha256 !== undefined ? body.sha256 : cur.sha256).trim().slice(0, 128);
      cur.changelog = String(body.changelog !== undefined ? body.changelog : cur.changelog).trim().slice(0, 600);
      cur.mandatory = !!body.mandatory;
      store.rodocam.otaConfig = cur;
      if (!Array.isArray(store.rodocam.recentEvents)) store.rodocam.recentEvents = [];
      store.rodocam.recentEvents.unshift({
        ts: Date.now(),
        type: 'OTA Config',
        detail: `APK v${cur.versionName} (build ${cur.versionCode})${cur.mandatory ? ' [OBRIGATORIO]' : ''} atualizado pelo painel`
      });
      saveStoreNow();
      sendJson(res, 200, { ok: true, otaConfig: cur });
      return;
    }

    if (pathname === '/api/admin/rodocam/sync-github' && req.method === 'POST') {
      if (!store.rodocam) store.rodocam = createDefaultRodocamStore();
      try {
        const fetched = await new Promise((resolve, reject) => {
          https.get(
            'https://raw.githubusercontent.com/luh5826-byte/brasilrp-updates/main/rodocam_version.json?t=' + Date.now(),
            { headers: { 'User-Agent': 'BrasilRP-Server/1.0' } },
            (r) => {
              let d = '';
              r.on('data', (c) => (d += c));
              r.on('end', () => {
                if (r.statusCode !== 200) return reject(new Error('HTTP ' + r.statusCode));
                try { resolve(JSON.parse(d)); } catch (e) { reject(e); }
              });
            }
          ).on('error', reject);
        });
        const cur = Object.assign({}, createDefaultRodocamStore().otaConfig, store.rodocam.otaConfig || {});
        if (fetched.versionCode) cur.versionCode = parseInt(fetched.versionCode, 10) || cur.versionCode;
        if (fetched.versionName) cur.versionName = String(fetched.versionName);
        if (fetched.apkUrl) cur.apkUrl = String(fetched.apkUrl);
        if (fetched.sha256 !== undefined) cur.sha256 = String(fetched.sha256 || '');
        if (fetched.changelog) cur.changelog = String(fetched.changelog);
        cur.mandatory = !!fetched.mandatory;
        store.rodocam.otaConfig = cur;
        store.rodocam.recentEvents.unshift({
          ts: Date.now(),
          type: 'OTA Sync',
          detail: `Sincronizado com brasilrp-updates: v${cur.versionName} (build ${cur.versionCode})`
        });
        saveStoreNow();
        sendJson(res, 200, { ok: true, otaConfig: cur });
      } catch (err) {
        sendJson(res, 502, { error: 'Falha ao ler rodocam_version.json do GitHub: ' + err.message });
      }
      return;
    }

    if (pathname === '/api/admin/push' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (body.clear) {
        store.latestPush = null;
        saveStoreNow();
        logEvent('admin', 'Push limpo', 'Notificação push removida pelo painel', getClientIp(req));
        sendJson(res, 200, { ok: true, push: null, sentTo: 0 });
        return;
      }
      const title = String(body.title || 'Brasil RP • Novidade').trim().slice(0, 64) || 'Brasil RP • Novidade';
      const msgBody = String(body.body || '').trim().slice(0, 240);
      if (!msgBody) return sendJson(res, 400, { ok: false, error: 'Mensagem push vazia.' });
      const pushObj = {
        id: 'push_' + Date.now(),
        title,
        body: msgBody,
        ts: Date.now(),
        seenBy: [],
        readBy: []
      };
      store.latestPush = pushObj;
      saveStoreNow();
      broadcast({ type: 'push', push: pushObj });
      logEvent('admin', 'Push enviado', `${pushObj.title}: ${pushObj.body}`, getClientIp(req));
      sendJson(res, 200, { ok: true, push: pushObj, sentTo: players.size });
      return;
    }

    if (pathname === '/api/admin/native-push' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (body.clear) {
        store.latestNativePush = null;
        saveStoreNow();
        logEvent('admin', 'Push Android limpo', 'Notificação nativa Android removida pelo painel', getClientIp(req));
        sendJson(res, 200, { ok: true, push: null, sentTo: 0 });
        return;
      }
      const title = String(body.title || 'Brasil RP • Novidade').trim().slice(0, 64) || 'Brasil RP • Novidade';
      const msgBody = String(body.body || '').trim().slice(0, 240);
      if (!msgBody) return sendJson(res, 400, { ok: false, error: 'Mensagem push vazia.' });
      const pushObj = {
        id: 'npush_' + Date.now(),
        title,
        body: msgBody,
        ts: Date.now(),
        seenBy: [],
        readBy: []
      };
      store.latestNativePush = pushObj;
      saveStoreNow();
      broadcast({ type: 'native_push', push: pushObj });
      logEvent('admin', 'Push Android enviado', `${pushObj.title}: ${pushObj.body}`, getClientIp(req));
      sendJson(res, 200, { ok: true, push: pushObj, sentTo: players.size });
      return;
    }

    if (pathname === '/api/admin/bonus' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!Array.isArray(store.bonuses)) store.bonuses = [];
      if (body.clear) {
        store.bonuses = [];
        saveStoreNow();
        logEvent('admin', 'Bônus limpos', 'Fila de bônus removida pelo painel', getClientIp(req));
        sendJson(res, 200, { ok: true, bonuses: [] });
        return;
      }
      const targetDeviceId = String(body.targetDeviceId || 'ALL').trim().slice(0, 64) || 'ALL';
      const amount = Math.max(0, Math.min(9999999, parseInt(body.amount, 10) || 0));
      const xp = Math.max(0, Math.min(999999, parseInt(body.xp, 10) || 0));
      const reason = String(body.reason || 'Bônus especial do Admin!').trim().slice(0, 140);
      if (amount <= 0 && xp <= 0) {
        return sendJson(res, 400, { ok: false, error: 'Informe um valor de R$ ou XP maior que 0.' });
      }
      const bonusObj = {
        id: 'brp_bonus_' + Date.now(),
        targetDeviceId,
        amount,
        xp,
        reason,
        ts: Date.now(),
        claimedBy: [],
        seenDetails: []
      };
      store.bonuses.unshift(bonusObj);
      if (store.bonuses.length > 30) store.bonuses.length = 30;
      saveStoreNow();
      broadcast({ type: 'bonus', bonus: bonusObj });
      logEvent('admin', 'Bônus enviado', `+R$ ${amount} / +${xp} XP -> ${targetDeviceId} (${reason})`, getClientIp(req));
      sendJson(res, 200, { ok: true, bonus: bonusObj, sentTo: players.size });
      return;
    }

    if (pathname === '/api/admin/announce' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const text = String(body.text || '').trim().slice(0, 180);
      if (!text) return sendJson(res, 400, { ok: false, error: 'Mensagem vazia.' });
      const msgObj = {
        type: 'chat',
        from: 'admin',
        name: '📢 [ADMIN]',
        text,
        scope: 'global',
        x: 0,
        z: 0,
        ts: Date.now()
      };
      broadcast(msgObj);
      store.recentChats.unshift({ ts: msgObj.ts, from: 'admin', name: msgObj.name, text, scope: 'global' });
      if (store.recentChats.length > 100) store.recentChats.length = 100;
      logEvent('admin', 'Aviso global enviado', text, getClientIp(req));
      sendJson(res, 200, { ok: true, sentTo: players.size });
      return;
    }

    if (pathname === '/api/admin/kick' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const targetId = String(body.id || '');
      const reason = String(body.reason || 'Desconectado pelo administrador.').slice(0, 100);
      const target = players.get(targetId);
      if (!target) return sendJson(res, 404, { ok: false, error: 'Jogador nao encontrado online.' });
      safeSend(target.ws, { type: 'error', message: reason });
      try { target.ws.close(4000, reason); } catch (_) {}
      logEvent('admin', 'Jogador expulso', `${target.name} (${target.id}) • ${reason}`, getClientIp(req));
      sendJson(res, 200, { ok: true });
      return;
    }

    if (pathname === '/api/admin/rename-user' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const userKey = String(body.userKey || body.deviceId || '').trim().slice(0, 64);
      const newNick = String(body.newNick || '').replace(/[^\p{L}\p{N}_ .-]/gu, '').trim().slice(0, 18);
      if (!userKey || newNick.length < 2) {
        return sendJson(res, 400, { ok: false, error: 'userKey e newNick (min 2 caracteres) obrigatórios.' });
      }
      const u = store.users[userKey];
      if (!u) return sendJson(res, 404, { ok: false, error: 'Usuário não encontrado.' });
      const oldNick = u.name || 'Jogador';
      u.name = newNick;
      u.registered = true;
      u.nickUpdatedByAdminAt = Date.now();
      if (!Array.isArray(u.namesHistory)) u.namesHistory = [];
      if (!u.namesHistory.includes(newNick)) u.namesHistory.unshift(newNick);
      for (const p of players.values()) {
        if (p.userKey === userKey || p.deviceId === userKey) {
          p.name = newNick;
          safeSend(p.ws, { type: 'admin_rename', nick: newNick });
        }
      }
      storeDirty = true;
      logEvent('admin', 'Nick alterado', `${oldNick} -> ${newNick} (#${userKey})`, getClientIp(req));
      sendJson(res, 200, { ok: true, userKey, oldNick, newNick });
      return;
    }

    if (pathname === '/api/admin/export' && req.method === 'GET') {
      res.writeHead(200, {
        'Content-Type': 'application/json; charset=utf-8',
        'Content-Disposition': `attachment; filename="brasilrp-stats-${dayKey()}.json"`,
        'Access-Control-Allow-Origin': '*'
      });
      res.end(JSON.stringify(store, null, 2));
      return;
    }

    if (pathname === '/api/admin/reset-stats' && req.method === 'POST') {
      store = createDefaultStore();
      saveStoreNow();
      logEvent('admin', 'Estatisticas zeradas', 'Reset manual pelo painel', getClientIp(req));
      sendJson(res, 200, { ok: true });
      return;
    }

    if (pathname === '/api/admin/crashes/clear' && req.method === 'POST') {
      store.crashReports = [];
      saveStoreNow();
      logEvent('admin', 'Logs de crash limpos', 'Relatórios de travamento limpos pelo painel', getClientIp(req));
      sendJson(res, 200, { ok: true });
      return;
    }

    if (pathname === '/api/admin/anticheat/clear' && req.method === 'POST') {
      store.antiCheatAlerts = [];
      saveStoreNow();
      logEvent('admin', 'Alertas Anti-Cheat limpos', 'Logs do Anti-Cheat limpos pelo painel', getClientIp(req));
      sendJson(res, 200, { ok: true });
      return;
    }

    if (pathname === '/api/admin/ban' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!Array.isArray(store.bans)) store.bans = [];
      let target = String(body.target || '').trim().slice(0, 80);
      let name = String(body.name || '').trim().slice(0, 32);
      const reason = String(body.reason || 'Banido pela administração.').trim().slice(0, 140);
      const playerId = String(body.playerId || '').trim();
      if (playerId && players.has(playerId)) {
        const p = players.get(playerId);
        if (!target) target = p.deviceId || p.ip || p.id;
        if (!name) name = p.name;
        safeSend(p.ws, { type: 'error', message: 'Você foi banido: ' + reason });
        try { p.ws.close(4003, reason); } catch (_) {}
      }
      if (!target) return sendJson(res, 400, { ok: false, error: 'Informe um ID de dispositivo, IP ou jogador.' });
      // Desconectar qualquer jogador online com mesmo deviceId ou IP
      for (const [, op] of players.entries()) {
        if (op.deviceId === target || op.ip === target) {
          safeSend(op.ws, { type: 'error', message: 'Você foi banido: ' + reason });
          try { op.ws.close(4003, reason); } catch (_) {}
        }
      }
      const existing = store.bans.find((b) => b && b.target === target);
      if (!existing) {
        store.bans.unshift({ id: 'ban_' + Date.now(), target, name: name || target, reason, ts: Date.now() });
        if (store.bans.length > 200) store.bans.length = 200;
      } else {
        existing.reason = reason;
        existing.ts = Date.now();
      }
      saveStoreNow();
      logEvent('admin', 'Jogador banido', `${name || target} (${target}) • ${reason}`, getClientIp(req));
      sendJson(res, 200, { ok: true, bans: store.bans });
      return;
    }

    if (pathname === '/api/admin/unban' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const idOrTarget = String(body.id || body.target || '').trim();
      if (!Array.isArray(store.bans)) store.bans = [];
      const before = store.bans.length;
      store.bans = store.bans.filter((b) => b && b.id !== idOrTarget && b.target !== idOrTarget);
      saveStoreNow();
      logEvent('admin', 'Banimento removido', idOrTarget, getClientIp(req));
      sendJson(res, 200, { ok: true, removed: before - store.bans.length, bans: store.bans });
      return;
    }

    if (pathname === '/api/admin/maintenance' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const enabled = !!body.enabled;
      const message = String(body.message || (store.maintenance && store.maintenance.message) || 'Servidor em manutenção rápida. Voltamos em instantes!').trim().slice(0, 160);
      store.maintenance = { enabled, message, updatedAt: Date.now() };
      saveStoreNow();
      if (enabled) {
        broadcast({
          type: 'chat',
          from: 'admin',
          name: '🛠️ [MANUTENÇÃO]',
          text: message,
          scope: 'global',
          x: 0,
          z: 0,
          ts: Date.now()
        });
      }
      logEvent('admin', enabled ? 'Manutenção ATIVADA' : 'Manutenção DESATIVADA', message, getClientIp(req));
      sendJson(res, 200, { ok: true, maintenance: store.maintenance });
      return;
    }

    if (pathname === '/api/admin/dm' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const targetId = String(body.id || '').trim();
      const text = String(body.text || '').trim().slice(0, 180);
      if (!targetId || !text) return sendJson(res, 400, { ok: false, error: 'Informe jogador e mensagem.' });
      const target = players.get(targetId);
      if (!target) return sendJson(res, 404, { ok: false, error: 'Jogador não está online.' });
      safeSend(target.ws, {
        type: 'chat',
        from: 'admin',
        name: '📩 [ADMIN → VOCÊ]',
        text,
        scope: 'private',
        x: target.x || 0,
        z: target.z || 0,
        ts: Date.now()
      });
      logEvent('admin', 'DM enviada', `Para ${target.name}: ${text}`, getClientIp(req));
      sendJson(res, 200, { ok: true });
      return;
    }

    if (pathname === '/api/admin/chat/clear' && req.method === 'POST') {
      store.recentChats = [];
      saveStoreNow();
      logEvent('admin', 'Chat limpo', 'Histórico recente de chat limpo pelo painel', getClientIp(req));
      sendJson(res, 200, { ok: true });
      return;
    }
  }

  sendJson(res, 404, { error: 'Rota nao encontrada' });
});

// Servidor WebSocket Multiplayer
const wss = new WebSocketServer({ server });

wss.on('connection', (ws, req) => {
  const ip = getClientIp(req);
  if (store.maintenance && store.maintenance.enabled) {
    safeSend(ws, { type: 'error', message: store.maintenance.message || 'Servidor em manutenção.' });
    ws.close(4002, 'Manutenção');
    return;
  }
  const ipBan = (store.bans || []).find((b) => b && b.target === ip);
  if (ipBan) {
    safeSend(ws, { type: 'error', message: 'Você está banido: ' + (ipBan.reason || 'Acesso bloqueado.') });
    ws.close(4003, 'Banido');
    return;
  }
  if (players.size >= MAX_PLAYERS) {
    safeSend(ws, { type: 'error', message: 'Servidor lotado.' });
    ws.close();
    return;
  }

  const uaInfo = parseUserAgent(req.headers['user-agent'] || '');
  const id = 'p' + (nextId++);
  const now = Date.now();

  const player = {
    id,
    ws,
    name: 'Cidadao_' + id.slice(1),
    charId: 'cool_man',
    carType: '',
    deviceId: '',
    userKey: '',
    device: uaInfo.device,
    os: uaInfo.os,
    appVersion: '-',
    otaVersion: '-',
    ip,
    x: 0,
    y: 0,
    z: 0,
    rotY: 0,
    speed: 0,
    inCar: false,
    speaking: false,
    connectedAt: now,
    lastSeen: now,
    sessionCounted: false
  };
  players.set(id, player);
  updatePeakOnline();

  // Envia boas-vindas e lista de jogadores ja conectados
  const others = [];
  for (const [oid, op] of players.entries()) {
    if (oid !== id) others.push(publicPlayer(op));
  }
  safeSend(ws, {
    type: 'welcome',
    id,
    players: others,
    onlineCount: players.size,
    latestPush: store.latestPush || null,
    latestNativePush: store.latestNativePush || null,
    bonuses: (store.bonuses || []).slice(0, 10)
  });

  broadcast({
    type: 'player_join',
    player: publicPlayer(player),
    onlineCount: players.size
  }, id);

  ws.on('message', (raw) => {
    const nowPacket = Date.now();
    player.lastSeen = nowPacket;
    // Rate limit anti-flood: máximo 45 pacotes/seg por conexão
    if (!player._rlSec || nowPacket - player._rlSec >= 1000) {
      player._rlSec = nowPacket;
      player._rlCount = 1;
    } else {
      player._rlCount = (player._rlCount || 0) + 1;
      if (player._rlCount > 45) {
        if (player._rlCount === 46) {
          addCheatStrike(player, 35, 'packet_flood', 'high', `Flood WebSocket (${player._rlCount} msgs/s)`, ip);
        }
        return;
      }
    }
    if (raw && raw.length > 16384) {
      addCheatStrike(player, 25, 'oversize_packet', 'med', `Pacote gigante (${raw.length} bytes)`, ip);
      return;
    }
    let msg;
    try {
      msg = JSON.parse(raw.toString('utf8'));
    } catch (_) {
      return;
    }
    if (!msg || typeof msg.type !== 'string') return;

    switch (msg.type) {
      case 'join': {
        const clean = String(msg.name || '').trim().slice(0, 18);
        if (clean) player.name = clean;
        if (msg.charId) player.charId = String(msg.charId).trim().slice(0, 32);
        if (msg.deviceId) player.deviceId = String(msg.deviceId).trim().slice(0, 64);
        if (msg.device) player.device = String(msg.device).trim().slice(0, 48);
        if (msg.os) player.os = String(msg.os).trim().slice(0, 24);
        if (msg.gpu) player.gpu = String(msg.gpu).trim().slice(0, 80);
        if (msg.ramGb) player.ramGb = String(msg.ramGb).trim().slice(0, 16);
        if (msg.cpuCores) player.cpuCores = Number(msg.cpuCores) || undefined;
        if (msg.screen) player.screen = String(msg.screen).trim().slice(0, 32);
        if (msg.network) player.network = String(msg.network).trim().slice(0, 24);
        if (msg.appVersion) player.appVersion = String(msg.appVersion).trim().slice(0, 20);
        if (msg.otaVersion) player.otaVersion = String(msg.otaVersion).trim().slice(0, 20);
        player.minimized = false;

        const isNew = !player.sessionCounted;
        player.sessionCounted = true;
        upsertUserRecord(player, isNew);
        if (player.userKey) backgroundPlayers.delete(player.userKey);
        if (isNew) {
          logEvent('join', `${player.name} entrou`, `${player.device} • Online: ${players.size}`, ip);
        }

        broadcast({
          type: 'player_update',
          player: publicPlayer(player)
        }, id);
        break;
      }

      case 'app_state': {
        player.minimized = !!msg.minimized;
        if (player.minimized && player.userKey) {
          backgroundPlayers.set(player.userKey, Object.assign(adminPlayer(player), { minimizedAt: Date.now() }));
        } else if (!player.minimized && player.userKey) {
          backgroundPlayers.delete(player.userKey);
        }
        break;
      }

      case 'telemetry': {
        const prevTel = player.telemetry || (player.userKey && store.users[player.userKey] ? store.users[player.userKey].telemetry : null);
        const rawCash = Math.max(0, Math.min(50000000, Math.round(Number(msg.cash) || 0)));
        const rawBank = Math.max(0, Math.min(50000000, Math.round(Number(msg.bank) || 0)));
        const rawXp = Math.max(0, Math.min(10000000, Math.round(Number(msg.xp) || 0)));
        const rawLevel = Math.max(1, Math.min(200, Math.round(Number(msg.level) || 1)));
        const rawPkgs = Math.max(0, Math.min(12, Math.round(Number(msg.packagesCount) || 0)));

        // Validação Anti-Cheat de Economia & XP (descontando bônus oficiais do admin)
        if (prevTel && prevTel.updatedAt && (nowPacket - prevTel.updatedAt) < 45000) {
          const prevMoney = (prevTel.cash || 0) + (prevTel.bank || 0);
          const newMoney = rawCash + rawBank;
          const bonusCash = player.allowedBonusCash || 0;
          const moneyDelta = newMoney - prevMoney - bonusCash;
          if (moneyDelta > 250000) {
            addCheatStrike(player, 40, 'money_hack', 'high', `Salto suspeito de +R$ ${moneyDelta.toLocaleString('pt-BR')} em ${Math.round((nowPacket - prevTel.updatedAt) / 1000)}s`, ip);
          }
          if (bonusCash > 0 && newMoney > prevMoney) {
            player.allowedBonusCash = Math.max(0, bonusCash - (newMoney - prevMoney));
          }
          const bonusXp = player.allowedBonusXp || 0;
          const xpDelta = rawXp - (prevTel.xp || 0) - bonusXp;
          if (xpDelta > 15000) {
            addCheatStrike(player, 35, 'xp_hack', 'high', `Salto suspeito de +${xpDelta} XP em ${Math.round((nowPacket - prevTel.updatedAt) / 1000)}s`, ip);
          }
          if (bonusXp > 0 && rawXp > (prevTel.xp || 0)) {
            player.allowedBonusXp = Math.max(0, bonusXp - (rawXp - (prevTel.xp || 0)));
          }
        }

        const t = {
          hp: Math.max(0, Math.min(100, Math.round(Number(msg.hp) || 0))),
          armor: Math.max(0, Math.min(100, Math.round(Number(msg.armor) || 0))),
          wanted: Math.max(0, Math.min(5, Math.round(Number(msg.wanted) || 0))),
          cash: rawCash,
          bank: rawBank,
          xp: rawXp,
          level: rawLevel,
          ownedVehicles: Array.isArray(msg.ownedVehicles) ? msg.ownedVehicles.slice(0, 30).map((x) => String(x).slice(0, 36)) : [],
          currentCar: String(msg.currentCar || '').slice(0, 40),
          storyStep: Math.max(0, Math.min(50, Math.round(Number(msg.storyStep) || 0))),
          missionsDone: Math.max(0, Math.min(5000, Math.round(Number(msg.missionsDone) || 0))),
          activeMission: String(msg.activeMission || '').slice(0, 64),
          packagesCount: rawPkgs,
          city: String(msg.city || 'Liberty City').slice(0, 24),
          fps: Math.max(0, Math.min(240, Math.round(Number(msg.fps) || 0))),
          gfxQuality: String(msg.gfxQuality || '').slice(0, 16),
          items: (msg.items && typeof msg.items === 'object') ? {
            medkit: Math.max(0, Math.min(99, Number(msg.items.medkit) || 0)),
            energy: Math.max(0, Math.min(99, Number(msg.items.energy) || 0)),
            armor: Math.max(0, Math.min(100, Number(msg.items.armor) || 0)),
            taser: Math.max(0, Math.min(1, Number(msg.items.taser) || 0))
          } : null,
          updatedAt: nowPacket
        };
        player.telemetry = t;
        if (player.userKey && store.users[player.userKey]) {
          store.users[player.userKey].telemetry = t;
          markDirty();
        }
        break;
      }

      case 'device_info': {
        if (msg.device) player.device = resolveDeviceModelName(String(msg.device).trim().slice(0, 64));
        if (msg.os) player.os = String(msg.os).trim().slice(0, 24);
        if (msg.gpu) player.gpu = String(msg.gpu).trim().slice(0, 80);
        if (msg.ramGb) player.ramGb = String(msg.ramGb).trim().slice(0, 16);
        if (msg.screen) player.screen = String(msg.screen).trim().slice(0, 32);
        if (msg.network) player.network = String(msg.network).trim().slice(0, 24);
        upsertUserRecord(player, false);
        break;
      }

      case 'state': {
        const nextX = Number.isFinite(msg.x) ? Math.max(-6500, Math.min(6500, msg.x)) : player.x;
        const nextY = Number.isFinite(msg.y) ? Math.max(-60, Math.min(1150, msg.y)) : player.y;
        const nextZ = Number.isFinite(msg.z) ? Math.max(-6500, Math.min(6500, msg.z)) : player.z;
        const inCarNow = !!msg.inCar || !!msg.aboardShuttle;
        const carT = typeof msg.carType === 'string' ? msg.carType.slice(0, 40) : (player.carType || '');
        const isAirplaneNow = !!msg.aboardShuttle || carT === 'airplane';
        const maxPhysicalSpeedMps = isAirplaneNow ? 220 : (inCarNow ? (carT === 'helicopter' ? 140 : 120) : 24);

        // Validação de Speed Hack (ignora voo comercial/ponte aérea LC <-> LS e teleporte de troca de cidade)
        if (isAirplaneNow) {
          player._speedWarnCount = 0;
        } else if (player._lastStateMs && (nowPacket - player._lastStateMs) >= 40 && (nowPacket - player._lastStateMs) <= 2000) {
          const dtSec = (nowPacket - player._lastStateMs) / 1000;
          const horizDist = Math.hypot(nextX - (player.x || 0), nextZ - (player.z || 0));
          const realSpeed = horizDist / dtSec;
          if (horizDist < 450 && realSpeed > maxPhysicalSpeedMps * 1.45) {
            player._speedWarnCount = (player._speedWarnCount || 0) + 1;
            if (player._speedWarnCount >= 6) {
              player._speedWarnCount = 0;
              addCheatStrike(player, 25, 'speed_hack', 'high', `Velocidade impossível: ${Math.round(realSpeed * 3.6)} km/h (${inCarNow ? carT || 'carro' : 'a pé'})`, ip);
              break; // rejeita o estado abusivo
            }
          } else {
            player._speedWarnCount = Math.max(0, (player._speedWarnCount || 0) - 1);
          }
        }
        player._lastStateMs = nowPacket;

        player.x = nextX;
        player.y = nextY;
        player.z = nextZ;
        if (Number.isFinite(msg.rotY)) player.rotY = msg.rotY;
        if (typeof msg.charId === 'string' && msg.charId) player.charId = msg.charId.slice(0, 32);
        if (typeof msg.weapon === 'string') {
          const wClean = msg.weapon.slice(0, 32);
          if (VALID_WEAPONS.has(wClean)) {
            player.weapon = wClean;
          } else if (wClean) {
            addCheatStrike(player, 20, 'invalid_weapon', 'med', `Arma inválida enviada: ${wClean}`, ip);
          }
        }
        if (typeof msg.emote === 'string') player.emote = msg.emote.slice(0, 40);
        if (typeof msg.carType === 'string') player.carType = carT;
        if (typeof msg.carColor === 'string') player.carColor = msg.carColor.slice(0, 20);
        if (typeof msg.hasCar === 'boolean') player.hasCar = msg.hasCar;
        if (Number.isFinite(msg.carX)) player.carX = Math.max(-6500, Math.min(6500, msg.carX));
        if (Number.isFinite(msg.carY)) player.carY = Math.max(-60, Math.min(1150, msg.carY));
        if (Number.isFinite(msg.carZ)) player.carZ = Math.max(-6500, Math.min(6500, msg.carZ));
        if (Number.isFinite(msg.carRotY)) player.carRotY = msg.carRotY;
        if (Number.isFinite(msg.speed)) {
          const clampedSpd = Math.max(-maxPhysicalSpeedMps, Math.min(maxPhysicalSpeedMps, msg.speed));
          player.speed = clampedSpd;
          const kmh = Math.round(Math.abs(clampedSpd) * 3.6);
          if (kmh > (player.sessionMaxSpeed || 0)) player.sessionMaxSpeed = kmh;
          if (player.userKey && store.users[player.userKey] && kmh > (store.users[player.userKey].maxSpeed || 0)) {
            store.users[player.userKey].maxSpeed = kmh;
            markDirty();
          }
        }
        player.inCar = inCarNow;
        if (typeof msg.seatId === 'string') player.seatId = msg.seatId.slice(0, 16);
        player.speaking = !!msg.speaking;
        break;
      }

      case 'p2p_action': {
        const targetId = String(msg.to || '').trim();
        const action = String(msg.action || '').trim().slice(0, 24);
        if (!VALID_P2P_ACTIONS.has(action)) {
          addCheatStrike(player, 25, 'invalid_p2p', 'med', `Ação P2P desconhecida: ${action}`, ip);
          break;
        }
        const target = players.get(targetId);
        if (!target || target.id === id) break;
        const dist = Math.hypot((target.x || 0) - (player.x || 0), (target.z || 0) - (player.z || 0));
        const nowMs = Date.now();
        let amount = 0;
        let damage = 0;

        if (action === 'punch') {
          const hasWeapon = player.weapon && WEAPON_SERVER_STATS[player.weapon];
          const wStat = hasWeapon ? WEAPON_SERVER_STATS[player.weapon] : null;
          const maxDist = wStat ? wStat.maxRange : 6.0;
          const minCd = wStat ? wStat.minCdMs : 420;
          if (dist > maxDist) {
            if (dist > maxDist + 20) addCheatStrike(player, 20, 'reach_hack', 'high', `Ataque fora de alcance (${Math.round(dist)}m > ${maxDist}m)`, ip);
            safeSend(ws, { type: 'p2p_err', message: 'Jogador muito longe para atingir.' });
            break;
          }
          if (player.lastPvpAt && nowMs - player.lastPvpAt < minCd) break;
          player.lastPvpAt = nowMs;
          const rawDmg = Math.round(Number(msg.damage) || 18);
          const capDmg = wStat ? wStat.maxDmg : 20;
          if (rawDmg > 60) {
            addCheatStrike(player, 30, 'damage_hack', 'high', `Tentou enviar dano forjado (${rawDmg} HP)`, ip);
          }
          damage = Math.max(5, Math.min(capDmg, rawDmg));
          player.lastHitTarget = targetId;
          player.lastHitAt = nowMs;
        } else if (action === 'taser') {
          if (dist > 14.0) {
            safeSend(ws, { type: 'p2p_err', message: 'Alvo muito longe para Taser.' });
            break;
          }
          if (player.lastTaserAt && nowMs - player.lastTaserAt < 2800) break;
          player.lastTaserAt = nowMs;
          player.lastHitTarget = targetId;
          player.lastHitAt = nowMs;
        } else if (action === 'ko_reward') {
          // Só permite recompensa de nocaute se o jogador realmente atingiu esse alvo nos últimos 8s
          if (player.lastHitTarget !== targetId || !player.lastHitAt || (nowMs - player.lastHitAt) > 8000) {
            addCheatStrike(player, 35, 'ko_spoof', 'high', `Tentou forjar recompensa de KO sem combate prévio`, ip);
            break;
          }
          player.lastHitTarget = '';
        } else if (action === 'donate') {
          if (dist > 16.0) {
            safeSend(ws, { type: 'p2p_err', message: 'Aproxime-se para doar dinheiro.' });
            break;
          }
          if (player.lastDonateAt && nowMs - player.lastDonateAt < 4500) {
            safeSend(ws, { type: 'p2p_err', message: 'Aguarde alguns segundos para doar novamente.' });
            break;
          }
          amount = Math.max(0, Math.min(50000, Math.round(Number(msg.amount) || 0)));
          const knownBal = player.telemetry ? ((player.telemetry.cash || 0) + (player.telemetry.bank || 0)) : null;
          if (knownBal !== null && amount > knownBal + 5000) {
            addCheatStrike(player, 40, 'donate_dup', 'high', `Tentou doar R$ ${amount} com saldo R$ ${knownBal}`, ip);
            safeSend(ws, { type: 'p2p_err', message: 'Saldo insuficiente validado pelo servidor.' });
            break;
          }
          if (amount <= 0) break;
          player.lastDonateAt = nowMs;
        } else {
          if (dist > 16.0) {
            safeSend(ws, { type: 'p2p_err', message: 'Jogador muito longe para interagir.' });
            break;
          }
        }

        const ev = {
          type: 'p2p_event',
          from: id,
          fromName: player.name,
          action,
          amount,
          damage,
          ts: nowMs
        };
        safeSend(target.ws, ev);
        safeSend(ws, { type: 'p2p_ack', to: targetId, toName: target.name, action, amount, damage, ts: nowMs });
        if (action === 'donate' && amount > 0) {
          logEvent('rp', 'Doação entre jogadores', `${player.name} doou R$ ${amount} para ${target.name}`, ip);
        } else if (action === 'punch' || action === 'taser') {
          logEvent('pvp', action === 'taser' ? 'Taser PvP' : 'Briga PvP', `${player.name} atingiu ${target.name} (-${damage} HP)`, ip);
        }
        break;
      }

      case 'chat': {
        if (player.lastChatAt && (nowPacket - player.lastChatAt) < 1200) {
          safeSend(ws, { type: 'p2p_err', message: 'Aguarde 1s entre mensagens no chat.' });
          break;
        }
        player.lastChatAt = nowPacket;
        const text = String(msg.text || '').trim().slice(0, 160);
        if (!text) return;
        const scope = msg.scope === 'local' ? 'local' : 'global';
        const ts = Date.now();
        store.totals.chatMessages += 1;
        player.sessionMessages = (player.sessionMessages || 0) + 1;
        if (player.userKey && store.users[player.userKey]) {
          store.users[player.userKey].messagesSent = (store.users[player.userKey].messagesSent || 0) + 1;
        }
        store.recentChats.unshift({ ts, from: id, name: player.name, text, scope });
        if (store.recentChats.length > 100) store.recentChats.length = 100;
        markDirty();

        broadcast({
          type: 'chat',
          from: id,
          name: player.name,
          text,
          scope,
          x: player.x,
          z: player.z,
          ts
        });
        break;
      }

      // Sinalizacao WebRTC para chat de voz por proximidade
      case 'rtc_offer':
      case 'rtc_answer':
      case 'rtc_ice': {
        const target = players.get(msg.to);
        if (target) {
          safeSend(target.ws, {
            type: msg.type,
            from: id,
            data: msg.data
          });
        }
        break;
      }

      case 'ping': {
        safeSend(ws, { type: 'pong', ts: msg.ts || Date.now() });
        break;
      }
    }
  });

  function cleanupPlayer() {
    if (!players.has(id)) return;
    const now = Date.now();
    const durSec = Math.max(0, Math.floor((now - player.connectedAt) / 1000));
    if (!player.sessionCounted && durSec >= 2) {
      upsertUserRecord(player, true);
    }
    if (player.userKey && store.users[player.userKey]) {
      const u = store.users[player.userKey];
      u.totalPlaytimeSec = (u.totalPlaytimeSec || 0) + durSec;
      u.lastSeen = now;
      if (!Array.isArray(u.accessHistory)) u.accessHistory = [];
      let sessEntry = player.sessionId ? u.accessHistory.find((h) => h && h.id === player.sessionId) : null;
      if (!sessEntry) {
        sessEntry = {
          id: player.sessionId || ('sess_' + player.connectedAt),
          ts: player.connectedAt || now,
          type: 'session'
        };
        u.accessHistory.unshift(sessEntry);
        if (u.accessHistory.length > 40) u.accessHistory.length = 40;
      }
      const tel = u.telemetry || null;
      sessEntry.endedAt = now;
      sessEntry.durationSec = durSec;
      sessEntry.status = player.minimized ? 'minimized' : 'ended';
      sessEntry.label = player.minimized ? 'Sessão (Minimizou o jogo)' : 'Sessão encerrada';
      sessEntry.playerName = player.name || u.name;
      sessEntry.device = resolveDeviceModelName(u.lastDevice);
      sessEntry.os = u.lastOs;
      sessEntry.network = u.network || '';
      sessEntry.version = u.lastVersion;
      sessEntry.ota = u.lastOta;
      sessEntry.ip = u.lastIp;
      sessEntry.city = (tel && tel.city) || sessEntry.city || 'Liberty City';
      sessEntry.maxSpeed = Math.max(sessEntry.maxSpeed || 0, player.sessionMaxSpeed || 0);
      sessEntry.messages = Math.max(sessEntry.messages || 0, player.sessionMessages || 0);
      sessEntry.fps = (tel && tel.fps) || sessEntry.fps || null;
      sessEntry.money = tel ? ((tel.cash || 0) + (tel.bank || 0)) : null;
      sessEntry.hp = tel ? tel.hp : null;
      sessEntry.level = tel ? tel.level : null;
      sessEntry.detail = `${sessEntry.city} • ${sessEntry.device || 'Android'}`;
      saveStoreNow();
    }
    if (player.minimized && player.userKey) {
      backgroundPlayers.set(player.userKey, Object.assign(adminPlayer(player), { minimizedAt: Date.now() }));
    }
    players.delete(id);
    logEvent('leave', player.minimized ? `${player.name} minimizou` : `${player.name} saiu`, `Sessao: ${durSec}s • Online: ${players.size}`, ip);
    broadcast({
      type: 'player_leave',
      id,
      onlineCount: players.size
    });
  }

  ws.on('close', cleanupPlayer);
  ws.on('error', () => {
    try { ws.close(); } catch (_) {}
  });
});

// Broadcast consolidado de posicoes a 15 Hz (economiza bateria e dados no celular)
setInterval(() => {
  if (players.size <= 1) return;
  const list = [];
  for (const p of players.values()) {
    list.push(publicPlayer(p));
  }
  const payload = JSON.stringify({ type: 'snapshot', players: list });
  for (const p of players.values()) {
    if (p.ws && p.ws.readyState === 1) {
      try { p.ws.send(payload); } catch (_) {}
    }
  }
}, 66);

// Limpeza de conexoes travadas e sessoes admin expiradas
setInterval(() => {
  const now = Date.now();
  for (const [id, p] of players.entries()) {
    if (now - p.lastSeen > 60000) {
      if (p.minimized && p.userKey) {
        backgroundPlayers.set(p.userKey, Object.assign(adminPlayer(p), { minimizedAt: now }));
      }
      try { p.ws.terminate(); } catch (_) {}
      players.delete(id);
      broadcast({ type: 'player_leave', id, onlineCount: players.size });
    }
  }
  for (const [k, bp] of backgroundPlayers.entries()) {
    if (now - (bp.minimizedAt || 0) > 600000) backgroundPlayers.delete(k);
  }
  for (const [tok, exp] of adminSessions.entries()) {
    if (now > exp) adminSessions.delete(tok);
  }
  pruneRecOnline(now);
}, 20000);

server.listen(PORT, '0.0.0.0', () => {
  console.log(`[BrasilRP Server] Online na porta ${PORT} | Painel Admin: http://localhost:${PORT}/admin`);
});
