/**
 * DonutBolt Core Backend Server v12 — Powered by /backend/* modules (zero external runtime deps)
 * Run:  npm start  or  node server.js        (PORT env optional, default 8000)
 *
 * DonutSMP-only unified balance ($):
 *  - Shorthand amounts ("10k", "1m", "250m", "1b") supported everywhere
 *  - 500M ($500,000,000) Maximum Bet across all Originals & Arena
 *  - Instant Rakeback (< 8% VIP Cap: 5.0% -> 7.5%) with dedicated menu & zero cooldown
 *  - Server-Authoritative Provably Fair Engine (SHA-256 Server+Client Seed + Nonce)
 *  - Live Bet Ledger, Multi-Metric Leaderboard, Signed HMAC Session Tokens & SSE Realtime Stream
 */
const http = require("http");
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
const zlib = require("zlib");

const backendCfg = require("./backend/config");
const { issueSessionToken, extractRequestSession, checkRateLimit } = require("./backend/auth");
const {
  OWNER_MASTER_KEY,
  applySecurityHeaders,
  inspectWafRequest,
  recordWafStrike,
  readSafeJson,
  issueRoundToken,
  redeemRoundToken,
  withUserLock,
  verifyDeviceBinding
} = require("./backend/security");
const {
  ensureUserSeeds,
  pubSeeds,
  setClientSeed,
  rotateUserSeed,
  verifySeedRoll,
  computeInstantRound
} = require("./backend/provablyFair");
const {
  appendBetLedger,
  queryRecentBets,
  buildLeaderboard,
  buildBackendTelemetry
} = require("./backend/ledger");

const OWNER = backendCfg.OWNER;
const OWNERS = new Set([OWNER.toLowerCase()]);
let primaryWebOwnerIgn = OWNER;
const COOWNERS = new Set((process.env.COOWNERS_IGN || "").split(",").map(s => s.trim().toLowerCase()).filter(Boolean));
const ADMINS = new Set((process.env.ADMINS_IGN || "").split(",").map(s => s.trim().toLowerCase()).filter(Boolean));
const MODS = new Set((process.env.MODS_IGN || "").split(",").map(s => s.trim().toLowerCase()).filter(Boolean));

const VAULT_AMOUNT = 10_000_000;
const REF_DEPOSIT_REQ = 1_000_000;
const REF_WAGER_REQ = 3_000_000;
const REF_MILESTONE_STEP = 10;          // Every 10 verified referrals
const REF_MILESTONE_BONUS = 50_000_000; // $50M bonus per 10 verified referrals!
const MIN_DEPOSIT = backendCfg.MIN_DEPOSIT;
const MAX_DEPOSIT = backendCfg.MAX_DEPOSIT;
const DEPOSIT_WAGER_MULT = backendCfg.DEPOSIT_WAGER_MULT || 3;
const MIN_WITHDRAW = backendCfg.MIN_WITHDRAW;
const MAX_WITHDRAW = backendCfg.MAX_WITHDRAW;
const MAX_BET = backendCfg.MAX_BET; // $500M max bet across every game
const MIN_BET = backendCfg.MIN_BET || 10000; // $10K minimum bet (0 = Demo allowed)
const WITHDRAW_COOLDOWN_MS = 5 * 60 * 1000; // 5 minutes per individual player
const PENDING_VERIFY_TTL_MS = 30 * 60 * 1000; // 30-minute manual Owner /msg verification window
const pendingVerifications = new Map(); // ignLower -> { ign, expectedMsg, challengeId, deviceSecretHash, deviceId, ip, ref, avatar, createdAt, expiresAt, verified, verifiedAt, lastMismatch }

// Persistent shared secret between server.js and /home/user/bot/donut-bot.js (synced to data/.bot-secret too)
const BOT_SECRET_FILE = path.join(__dirname, "bot", ".bot-secret");
const DATA_BOT_SECRET_FILE = path.join(backendCfg.DATA_DIR, ".bot-secret");
function loadOrCreateBotSecret() {
  if (process.env.BOT_SECRET) return process.env.BOT_SECRET.trim();
  for (const f of [BOT_SECRET_FILE, DATA_BOT_SECRET_FILE]) {
    try {
      if (fs.existsSync(f)) {
        const s = fs.readFileSync(f, "utf8").trim();
        if (s.length >= 16) {
          try { fs.writeFileSync(BOT_SECRET_FILE, s + "\n", { mode: 0o600 }); } catch {}
          try { fs.writeFileSync(DATA_BOT_SECRET_FILE, s + "\n", { mode: 0o600 }); } catch {}
          return s;
        }
      }
    } catch {}
  }
  try {
    fs.mkdirSync(path.dirname(BOT_SECRET_FILE), { recursive: true });
    const generated = "dr_live_" + crypto.randomBytes(16).toString("hex");
    try { fs.writeFileSync(BOT_SECRET_FILE, generated + "\n", { mode: 0o600 }); } catch {}
    try { fs.writeFileSync(DATA_BOT_SECRET_FILE, generated + "\n", { mode: 0o600 }); } catch {}
    return generated;
  } catch {
    return "dr_live_default_change_me_9f8a7b6c";
  }
}
let BOT_SECRET = loadOrCreateBotSecret();

function parseAmt(v) {
  if (typeof v === "number") return Number.isFinite(v) ? Math.floor(v) : 0;
  const s = String(v ?? "").trim().replace(/[$,_\s]/g, "").toLowerCase();
  if (!s) return 0;
  const m = s.match(/^(\d+(?:\.\d+)?)([kmb])?$/);
  if (!m) return 0;
  const num = parseFloat(m[1]);
  const mult = m[2] === "k" ? 1e3 : m[2] === "m" ? 1e6 : m[2] === "b" ? 1e9 : 1;
  return Math.floor(num * mult);
}

const VPN_API_KEY = process.env.VPN_API_KEY || "";
const IPHUB_KEY = process.env.IPHUB_KEY || "";
const vpnCache = new Map();

function clientIp(req) {
  const xff = (req.headers["x-forwarded-for"] || "").split(",")[0].trim();
  return xff || req.socket.remoteAddress || "";
}
function isPrivateIp(ip) {
  return !ip || /^(127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|::1|::ffff:(127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.))/.test(ip) || ip === "::1";
}
async function vpnBlocked(req) {
  const ip = clientIp(req);
  if (req.headers["x-vpn-block"] === "1") return true;
  if (!ip || isPrivateIp(ip)) return false;
  if (vpnCache.has(ip)) return vpnCache.get(ip);
  try {
    if (VPN_API_KEY) {
      const r = await fetch(`https://pro.ip-api.com/json/${encodeURIComponent(ip)}?key=${VPN_API_KEY}&fields=proxy,hosting,status`);
      const j = await r.json();
      const blocked = !!(j && j.status === "success" && (j.proxy || j.hosting));
      vpnCache.set(ip, blocked);
      return blocked;
    }
    if (IPHUB_KEY) {
      const r = await fetch(`https://v2.api.iphub.info/ip/${encodeURIComponent(ip)}`, { headers: { "X-Key": IPHUB_KEY } });
      const j = await r.json();
      const blocked = !!(j && j.block === 1);
      vpnCache.set(ip, blocked);
      return blocked;
    }
  } catch {}
  return false;
}

const PORT = backendCfg.PORT;
let publicDomain = backendCfg.DEFAULT_DOMAIN;
const DB_FILE = backendCfg.DB_FILE;
const LEGACY_DB_FILE = backendCfg.LEGACY_DB_FILE;
const SERVER_BOOT_AT = Date.now();

const clients = new Set();
const users = new Map();
const betsLedger = [];
const deposits = [];
const withdraws = [];
const vaults = [];
const securityFlags = [];
const notifications = [];
const mutedIgns = new Set();
const chatHistory = [];
let ownerFund = 100_000_000;
const fundLog = [{ amount: 100_000_000, by: OWNER, at: Date.now() }];
let arenaLocked = true;
let seq = 1;
const DEFAULT_PAY_IGN = backendCfg.PAY_TARGET_IGN || "Vynn_Noir";
let payTargetIgn = DEFAULT_PAY_IGN;

const botState = {
  botIgn: DEFAULT_PAY_IGN,
  host: "donutsmp.net",
  lastSeenAt: 0,
  autoPayWithdraws: false, // Manual Owner payouts enabled
  pos: null,
  activity: "Manual Owner Cashier",
  depositsHandled: 0,
  withdrawsPaid: 0,
  logs: [],
};
const seenBotTx = new Map(); // dedupKey -> timestamp

const siteUpdate = {
  active: false,
  phase: "live", // "live" | "countdown" | "maintenance"
  countdownEndsAt: 0,
  startedAt: 0
};

function pubSiteUpdate() {
  const now = Date.now();
  if (siteUpdate.active && siteUpdate.phase === "countdown" && siteUpdate.countdownEndsAt > 0 && now >= siteUpdate.countdownEndsAt) {
    siteUpdate.phase = "maintenance";
  }
  return {
    active: Boolean(siteUpdate.active),
    phase: siteUpdate.active ? siteUpdate.phase : "live",
    countdownEndsAt: siteUpdate.active ? Number(siteUpdate.countdownEndsAt || 0) : 0,
    leftSec: (siteUpdate.active && siteUpdate.phase === "countdown")
      ? Math.max(0, Math.ceil((siteUpdate.countdownEndsAt - now) / 1000))
      : 0,
    startedAt: siteUpdate.startedAt || 0
  };
}

setInterval(() => {
  if (siteUpdate.active && siteUpdate.phase === "countdown" && siteUpdate.countdownEndsAt > 0 && Date.now() >= siteUpdate.countdownEndsAt) {
    siteUpdate.phase = "maintenance";
    savePersistedDb();
    broadcast({ type: "site_update", siteUpdate: pubSiteUpdate() });
  }
}, 1000);

function pushBotLog(kind, msg) {
  botState.logs.unshift({ kind, msg, at: Date.now() });
  if (botState.logs.length > 30) botState.logs.pop();
}

function pubBotState() {
  const online = (Date.now() - botState.lastSeenAt) < 25_000;
  return {
    online,
    payTargetIgn,
    botIgn: botState.botIgn || payTargetIgn,
    host: botState.host,
    lastSeenAt: botState.lastSeenAt,
    autoPayWithdraws: botState.autoPayWithdraws,
    pos: botState.pos,
    activity: online ? botState.activity : "Offline (Start donut-bot.js on your PC/VPS)",
    depositsHandled: botState.depositsHandled,
    withdrawsPaid: botState.withdrawsPaid,
    logs: botState.logs.slice(0, 15),
  };
}

function checkBotAuth(req, res) {
  const got = String(req.headers["x-bot-secret"] || "").trim();
  if (!got || got.length !== BOT_SECRET.length) {
    sendJson(res, 401, { ok: false, error: "Unauthorized bot secret" });
    return false;
  }
  const ok = crypto.timingSafeEqual(Buffer.from(got), Buffer.from(BOT_SECRET));
  if (!ok) {
    sendJson(res, 401, { ok: false, error: "Unauthorized bot secret" });
    return false;
  }
  return true;
}

function handleIncomingBotPayment({ payer, amount, rawChat, txId }) {
  const cleanPayer = String(payer || "").trim();
  const amt = parseAmt(amount);
  if (!IGN_RE.test(cleanPayer) || !amt || amt <= 0) {
    return { ok: false, error: "Invalid payer IGN or amount" };
  }
  // Deduplicate identical (payer, amount) within 4 seconds or exact txId
  const now = Date.now();
  for (const [k, ts] of seenBotTx.entries()) {
    if (now - ts > 60_000) seenBotTx.delete(k);
  }
  const dedupKey = txId || `${cleanPayer.toLowerCase()}:${amt}:${Math.floor(now / 4000)}`;
  if (seenBotTx.has(dedupKey)) {
    return { ok: true, duplicate: true };
  }
  seenBotTx.set(dedupKey, now);

  const u = ensureUser(cleanPayer);

  // Strictly enforce MIN_DEPOSIT ($1M) and MAX_DEPOSIT ($3B) — /pay is strictly for wallet deposits!
  if (amt < MIN_DEPOSIT) {
    pushBotLog("warn", `Payment $${amt.toLocaleString()} from ${u.ign} is below $${MIN_DEPOSIT.toLocaleString()} minimum`);
    notify(u.ign, `⚠️ Received $${amt.toLocaleString()} in-game, which is below the $${MIN_DEPOSIT.toLocaleString()} (1m) minimum deposit.`);
    return { ok: false, error: `Below minimum deposit ($${MIN_DEPOSIT.toLocaleString()})` };
  }
  if (amt > MAX_DEPOSIT) {
    pushBotLog("warn", `Payment $${amt.toLocaleString()} from ${u.ign} exceeds $${MAX_DEPOSIT.toLocaleString()} maximum`);
    notify("admins", `⚠️ Oversized /pay $${amt.toLocaleString()} from ${u.ign} exceeded $3B cap — review manually!`);
    return { ok: false, error: `Exceeds maximum deposit ($${MAX_DEPOSIT.toLocaleString()})` };
  }
  const cappedAmt = amt;

  // Match an existing pending ticket from this IGN if present, otherwise create a confirmed ticket
  let dep = deposits.find(d => d.status === "pending" && !d.isTestSeed && d.ign.toLowerCase() === u.ign.toLowerCase() && d.amount === cappedAmt);
  if (!dep) {
    dep = deposits.find(d => d.status === "pending" && !d.isTestSeed && d.ign.toLowerCase() === u.ign.toLowerCase());
  }
  if (dep) {
    dep.amount = cappedAmt;
    dep.status = "confirmed";
    dep.handledBy = `Bot (${botState.botIgn})`;
    dep.rawChat = String(rawChat || "").slice(0, 200);
    dep.confirmedAt = now;
  } else {
    dep = {
      id: "BOTDEP-" + (seq++),
      ign: u.ign,
      fromIgnRequired: u.ign,
      payCommand: `/pay ${payTargetIgn} ${cappedAmt}`,
      amount: cappedAmt,
      status: "confirmed",
      handledBy: `Bot (${botState.botIgn})`,
      rawChat: String(rawChat || "").slice(0, 200),
      at: now,
    };
    deposits.push(dep);
  }

  creditConfirmedDeposit(u, cappedAmt, true);
  botState.depositsHandled++;
  savePersistedDb();
  pushBotLog("deposit", `Auto-credited +$${cappedAmt.toLocaleString()} to ${u.ign}`);
  notify(u.ign, `✅ DonutSMP Bot verified your /pay: +$${cappedAmt.toLocaleString()} credited!`);
  broadcast({ type: "deposit_live", ign: u.ign, amount: cappedAmt, wallet: u.wallet, id: dep.id, at: now });
  broadcast({ type: "bot_status", bot: pubBotState() });

  return { ok: true, kind: "deposit", deposit: dep, user: pubUser(u) };
}

/**
 * Handles incoming private `/msg Vynn_Noir <message>` from Mineflayer Cashier Bot.
 * Verifies BOTH exact sender IGN (e.g. `ogtts7`) AND exact expected message!
 */
function handleIncomingBotVerifyMsg({ fromIgn, cleanIgn, message, rawChat }) {
  const now = Date.now();
  for (const [k, pv] of pendingVerifications.entries()) {
    if (now > pv.expiresAt && !pv.verified) pendingVerifications.delete(k);
  }
  const rawSender = String(fromIgn || "").trim();
  const strippedSender = String(cleanIgn || rawSender.replace(/^\./, "")).trim();
  if (!IGN_RE.test(rawSender) && !IGN_RE.test(strippedSender)) {
    return { ok: false, verified: false, status: "invalid_ign", error: "Invalid sender IGN" };
  }

  // Match exact pending IGN (supports both `ogtts7` and Bedrock `.ogtts7`)
  const pending = pendingVerifications.get(rawSender.toLowerCase()) || pendingVerifications.get(strippedSender.toLowerCase());
  if (!pending) {
    pushBotLog("info", `Ignored /msg from ${rawSender} — no active 5m verification request for ${rawSender}`);
    return { ok: false, verified: false, status: "no_pending_for_sender", error: `No active verification pending for ${rawSender}` };
  }
  if (now > pending.expiresAt) {
    pendingVerifications.delete(pending.ign.toLowerCase());
    savePersistedDb();
    return { ok: false, verified: false, status: "expired", error: "Verification window (5m) expired" };
  }

  // Strictly verify sender IGN matches pending.ign (case-insensitive, allowing leading Bedrock dot if same name)
  const senderBase = rawSender.replace(/^\./, "").toLowerCase();
  const targetBase = pending.ign.replace(/^\./, "").toLowerCase();
  if (senderBase !== targetBase) {
    return { ok: false, verified: false, status: "ign_mismatch", error: "Sender IGN does not match pending player" };
  }

  // Strictly check that the message sent by e.g. `ogtts7` matches the exact expected message!
  const gotMsg = String(message || "").trim();
  const expMsg = String(pending.expectedMsg || "").trim();
  if (!gotMsg) {
    return { ok: false, verified: false, status: "empty_message", error: "Empty /msg body" };
  }
  if (expMsg && gotMsg.toLowerCase() !== expMsg.toLowerCase()) {
    pending.lastMismatch = gotMsg.slice(0, 80);
    savePersistedDb();
    pushBotLog("warn", `/msg mismatch from ${pending.ign}: got "${pending.lastMismatch}", expected "${expMsg}"`);
    broadcast({
      type: "auth_verify_mismatch",
      ign: pending.ign,
      challengeId: pending.challengeId,
      receivedMsg: pending.lastMismatch,
      expectedMsg: expMsg,
      at: now
    });
    return {
      ok: false,
      verified: false,
      status: "message_mismatch",
      error: `Message mismatch for ${pending.ign}: expected "${expMsg}", received "${pending.lastMismatch}"`
    };
  }

  // BOTH sender IGN (`ogtts7`) AND message match! Mark verified & persist immediately!
  pending.verified = true;
  pending.verifiedAt = now;
  pending.lastMismatch = "";
  pending.rawChat = String(rawChat || "").slice(0, 200);

  const u = ensureUser(pending.ign);
  u.mcVerified = true;
  u.mcVerifiedAt = now;
  if (pending.deviceSecretHash) u.deviceSecretHash = pending.deviceSecretHash;
  if (pending.deviceId) u.deviceId = pending.deviceId;
  if (pending.ip) u.ip = pending.ip;
  if (pending.avatar && /^[a-z0-9_-]{2,24}$/i.test(pending.avatar)) {
    u.avatar = pending.avatar.toLowerCase();
  }
  ensureUserSeeds(u);

  if (pending.ref && IGN_RE.test(pending.ref) && !u.referredBy) {
    applyRefCodeToUser(u, pending.ref, pending.ip || "", pending.deviceId || "");
  }
  if (u.referredBy) {
    const refSummary = computeReferralSummary(u.referredBy);
    if (refSummary.claimableBonusAmount > 0) {
      notify(u.referredBy, `🎉 Milestone Unlocked! You reached ${refSummary.verifiedReferrals} verified referrals — claim your +$${refSummary.claimableBonusAmount.toLocaleString()} bonus in the Referrals tab!`);
    }
  }

  savePersistedDb();
  pushBotLog("verify", `Verified ${u.ign} via DonutSMP /msg ("${expMsg}")`);
  broadcast({
    type: "auth_verified",
    ign: u.ign,
    challengeId: pending.challengeId,
    at: now
  });
  broadcast({ type: "bot_status", bot: pubBotState(), payTargetIgn });

  return { ok: true, verified: true, status: "verified", ign: u.ign };
}

function seedTestAdminItems() {
  // Disabled in live production release — no fake queue items seeded!
}

/* ---- Official Owner-Created Promo Codes Only (Zero Demo Codes on Release!) ---- */
const LEGACY_DEMO_PROMOS = new Set(["BLITZ", "DONUT1M", "BLITZ10M", "COMET1B", "ROYALE", "KING10M", "ROYAL500K"]);
const promoCodes = new Map();

/* ---- Support Tickets & Player Suggestions ---- */
const tickets = [];
const suggestions = [];

const GAME_LABELS = {
  crash: "Crash", moles: "Whack-a-Mole", hilo: "HiLo", mines: "Mines",
  cases: "Cases", casebattle: "Case Battles", plinko: "Plinko", blackjack: "Blackjack",
  roulette: "Roulette", limbo: "Limbo", dice: "Dice", cf: "Coinflip", rps: "RPS",
  wheel: "Royal Wheel", keno: "Obsidian Keno", lavahop: "Lava Hop",
  chess: "1v1 Chess", geoguesser: "GeoGuesser", connect4: "Connect 4",
  minesweeper: "Minesweeper", colourfind: "Colour Find"
};

function computeFavGame(gamePlays) {
  const gp = gamePlays || {};
  let bestId = null, bestPlays = 0;
  for (const [gid, cnt] of Object.entries(gp)) {
    if (cnt > bestPlays) { bestPlays = cnt; bestId = gid; }
  }
  if (!bestId || bestPlays <= 0) return { id: "cf", name: "Coinflip", plays: 0 };
  return { id: bestId, name: GAME_LABELS[bestId] || bestId, plays: bestPlays };
}

function syncPeakBalance(u) {
  if (!u) return;
  if (typeof u.highestBalance !== "number") u.highestBalance = u.wallet || 0;
  if ((u.wallet || 0) > u.highestBalance) u.highestBalance = u.wallet;
}

/* ---- Legacy Rain Stub (Rain Removed from Chat per User Request) ---- */
let rain = { pot: 0, nextPot: 0, endsAt: 0, joined: new Set() };
function pubRain() { return { pot: 0, nextPot: 0, endsAt: 0, joinedCount: 0, disabled: true }; }

/* ---- 1v1 Arena Rooms ---- */
const arenaRooms = new Map();
function pubRoom(r) {
  return {
    id: r.id, game: r.game, stake: r.stake, host: r.host, guest: r.guest,
    status: r.status, turn: r.turn, winner: r.winner, reason: r.reason || "",
    moves: r.moves, scores: r.scores, seed: r.seed, createdAt: r.createdAt, updatedAt: r.updatedAt,
  };
}

const IGN_RE = /^\.?[A-Za-z0-9_.]{3,20}$/;

/* ---- Live Multiplayer Crash Engine (Real Players Only — Zero Bots) ---- */
const FAKE_BOT_NAMES = new Set(["kxngdonut", "nethervalk", "emeraldfox", "spirelord", "blazebaron", "obsidianace", "vaultdrifter", "crownseeker", "smp_whale99", "donutcoowner"]);
const liveCrash = {
  roundId: 1001,
  phase: "betting", // "betting" | "flying" | "crashed"
  phaseStart: Date.now(),
  betDuration: 5000,
  cooldownDuration: 3200,
  crashAt: 2.00,
  baseU: Math.random(),
  history: [2.41, 1.18, 6.84, 1.92, 14.30, 1.07, 3.27, 1.54],
  riders: new Map(), // key -> { ign, bet, auto, cashedAt, payout, lvl }
};

function crashMultAt(elapsedSec) {
  const t = Math.max(0, elapsedSec);
  return Math.floor(Math.pow(Math.E, 0.088 * t * (1 + t * 0.115)) * 100) / 100;
}

function clearCrashRiders() {
  liveCrash.riders.clear();
}

function _lvlEdgeFactor(lvl) {
  const lv = Math.max(1, Math.min(99, Number(lvl) || 1));
  if (lv < 25) return 0.15 + (lv / 25) * 0.07;          // 0.15 -> 0.22
  if (lv < 55) return 0.22 + ((lv - 25) / 30) * 0.12;   // 0.22 -> 0.34
  if (lv < 75) return 0.35 + ((lv - 55) / 20) * 0.20;   // 0.35 -> 0.55
  return 0.56 + ((lv - 75) / 24) * 0.28;                // 0.56 -> 0.84
}

function rollCrashPoint(edgeBias = 0) {
  const b = Math.max(0, Math.min(0.9, Number(edgeBias) || 0));
  if (b > 0 && Math.random() < b * 0.76) {
    // Smooth house-favored early bust distribution
    const r = Math.random();
    if (r < 0.24 + b * 0.22) return 1.00;
    const early = 1.01 + Math.pow(Math.random(), 1.65 + b * 0.9) * (1.62 - b * 0.38);
    return Math.max(1.01, Math.floor(early * 100) / 100);
  }
  const u = Math.random();
  if (Math.random() < 0.032 + b * 0.08) return 1.00;
  const scale = Math.max(0.56, 0.935 - b * 0.24);
  return Math.max(1.01, Math.min(250, Math.floor((scale / (1 - Math.min(0.996, u))) * 100) / 100));
}

function pubCrash() {
  const now = Date.now();
  const elapsed = (now - liveCrash.phaseStart) / 1000;
  const curMult = liveCrash.phase === "flying" ? Math.min(liveCrash.crashAt, crashMultAt(elapsed))
    : liveCrash.phase === "crashed" ? liveCrash.crashAt : 1.00;
  const bettingLeftMs = liveCrash.phase === "betting"
    ? Math.max(0, liveCrash.betDuration - (now - liveCrash.phaseStart))
    : 0;
  return {
    roundId: liveCrash.roundId,
    phase: liveCrash.phase,
    serverNow: now,
    phaseStart: liveCrash.phaseStart,
    betDuration: liveCrash.betDuration,
    bettingLeftMs,
    mult: curMult,
    curMult,
    crashAt: liveCrash.phase === "crashed" ? liveCrash.crashAt : null,
    history: liveCrash.history.slice(0, 10),
    riders: Array.from(liveCrash.riders.values()).map(r => ({
      ign: r.ign, bet: r.bet, cashedAt: r.cashedAt, payout: r.payout, isBot: false
    })),
  };
}

clearCrashRiders();
let crashTickCount = 0;
setInterval(() => {
  crashTickCount++;
  const now = Date.now();
  if (liveCrash.phase === "betting") {
    if (now - liveCrash.phaseStart >= liveCrash.betDuration) {
      let maxEdge = 0.14; // Baseline house edge even with 0 riders
      let totalPot = 0;
      for (const r of liveCrash.riders.values()) {
        if (r.bet > 0) {
          totalPot += r.bet;
          const ef = _lvlEdgeFactor(r.lvl || 1);
          if (ef > maxEdge) maxEdge = ef;
        }
      }
      if (totalPot >= 200_000_000) maxEdge = Math.min(0.88, maxEdge + 0.12);
      else if (totalPot >= 50_000_000) maxEdge = Math.min(0.88, maxEdge + 0.06);
      liveCrash.crashAt = rollCrashPoint(maxEdge);
      liveCrash.phase = "flying";
      liveCrash.phaseStart = now;
      broadcast({ type: "crash_state", crash: pubCrash() });
    } else if (crashTickCount % 2 === 0) {
      broadcast({ type: "crash_state", crash: pubCrash() });
    }
  } else if (liveCrash.phase === "flying") {
    const elapsed = (now - liveCrash.phaseStart) / 1000;
    const m = crashMultAt(elapsed);
    // Check auto-cashouts before crash
    for (const r of liveCrash.riders.values()) {
      if (!r.cashedAt && r.auto >= 1.02 && m >= r.auto && r.auto <= liveCrash.crashAt) {
        r.cashedAt = r.auto;
        r.payout = Math.floor(r.bet * r.auto);
        if (r.bet > 0) {
          const u = users.get(r.ign.toLowerCase());
          if (u) {
            u.wallet += r.payout;
            u.netProfit = (u.netProfit || 0) + r.payout;
            syncPeakBalance(u);
          }
        }
        broadcast({ type: "crash_cashout", roundId: liveCrash.roundId, ign: r.ign, mult: r.cashedAt, payout: r.payout, isBot: false });
      }
    }
    if (m >= liveCrash.crashAt) {
      liveCrash.phase = "crashed";
      liveCrash.phaseStart = now;
      liveCrash.history.unshift(liveCrash.crashAt);
      if (liveCrash.history.length > 14) liveCrash.history.pop();
      broadcast({ type: "crash_state", crash: pubCrash() });
    } else {
      broadcast({ type: "crash_state", crash: pubCrash() });
    }
  } else if (liveCrash.phase === "crashed") {
    if (now - liveCrash.phaseStart >= liveCrash.cooldownDuration) {
      liveCrash.roundId++;
      liveCrash.phase = "betting";
      liveCrash.phaseStart = now;
      clearCrashRiders();
      broadcast({ type: "crash_state", crash: pubCrash() });
    }
  }
}, 100);
function roleOf(ign) {
  if (!ign) return null;
  const n = String(ign).toLowerCase();
  if (COOWNERS.has(n)) return "coowner";
  if (ADMINS.has(n)) return "admin";
  if (MODS.has(n)) return "mod";
  if (OWNERS.has(n) || n === primaryWebOwnerIgn.toLowerCase()) return "owner";
  return null;
}
const rank = r => ({ owner: 4, coowner: 3, admin: 2, mod: 1 }[r] || 0);
function liveCount() { return clients.size; }
function broadcast(obj) {
  const line = "data: " + JSON.stringify(obj) + "\n\n";
  for (const res of clients) { try { res.write(line); } catch { clients.delete(res); } }
}
function pushChatObj(entry) {
  chatHistory.push(entry);
  if (chatHistory.length > 60) chatHistory.shift();
  broadcast(entry);
}
function pushChatSys(msg) {
  pushChatObj({ type: "sys", msg, at: Date.now() });
}
function notify(to, text) {
  const n = { text, at: Date.now(), to };
  notifications.push(n); if (notifications.length > 200) notifications.shift();
  broadcast({ type: "notify", to, text, at: n.at });
}
function flagSecurity(ign, reason, text) {
  const f = { ign, reason, text, at: Date.now() };
  securityFlags.push(f); if (securityFlags.length > 150) securityFlags.shift();
  notify("admins", `🚨 Security flag (${reason}): ${text}`);
}
function presence() { broadcast({ type: "presence", count: liveCount() }); }
function sendJson(res, code, obj) {
  const payload = JSON.stringify(obj);
  const ae = String(res._dbzReq?.headers?.["accept-encoding"] || "");
  if (payload.length > 1024) {
    if (ae.includes("br")) {
      const compressed = zlib.brotliCompressSync(Buffer.from(payload), {
        params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 4 }
      });
      res.writeHead(code, {
        "Content-Type": "application/json; charset=utf-8",
        "Cache-Control": "no-store",
        "Content-Encoding": "br",
        "Vary": "Accept-Encoding",
        "Content-Length": compressed.length
      });
      return res.end(compressed);
    }
    if (ae.includes("gzip")) {
      const compressed = zlib.gzipSync(Buffer.from(payload), { level: 5 });
      res.writeHead(code, {
        "Content-Type": "application/json; charset=utf-8",
        "Cache-Control": "no-store",
        "Content-Encoding": "gzip",
        "Vary": "Accept-Encoding",
        "Content-Length": compressed.length
      });
      return res.end(compressed);
    }
  }
  res.writeHead(code, { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store" });
  res.end(payload);
}
function readBody(req, cb, maxBytes = 40_000) {
  // Attach active res reference from req._dbzRes so oversized/malformed payloads get clean HTTP 400/413
  if (req._dbzRes) {
    return readSafeJson(req, req._dbzRes, maxBytes, cb);
  }
  let b = "";
  req.on("data", c => { b += c; if (b.length > maxBytes) req.destroy(); });
  req.on("end", () => { try { cb(JSON.parse(b || "{}")); } catch { cb({}); } });
}
function getPublicTunnelUrl() {
  if (process.env.PUBLIC_TUNNEL_URL) return process.env.PUBLIC_TUNNEL_URL.trim();
  try {
    const u = fs.readFileSync(backendCfg.PUBLIC_TUNNEL_FILE, "utf8").trim();
    if (/^https:\/\/[a-z0-9.-]+/i.test(u)) return u.replace(/\/+$/, "");
  } catch {}
  return "";
}
function hasValidOwnerKey(req, bodyObj) {
  const hdr = String(req.headers["x-owner-key"] || (bodyObj && bodyObj.ownerKey) || "").trim();
  return !!(hdr && hdr === OWNER_MASTER_KEY);
}
function requireUserSession(req, res, targetIgn) {
  if (hasValidOwnerKey(req)) return { ok: true, ign: targetIgn || primaryWebOwnerIgn };
  const sess = extractRequestSession(req);
  if (!sess || !sess.sub) {
    flagSecurity(targetIgn || "unknown", "AUTH_BLOCK", `Blocked unauthenticated mutation on ${req.url} from ${clientIp(req)}`);
    sendJson(res, 401, { ok: false, error: "Security Shield: valid DonutBolt session token required" });
    return null;
  }
  if (targetIgn && sess.sub.toLowerCase() !== String(targetIgn).toLowerCase()) {
    // Allow rank 4 Owner session to act if needed, otherwise block cross-account spoofing
    if (rank(roleOf(sess.sub)) < 4) {
      flagSecurity(sess.sub, "SPOOF_ATTEMPT", `Session ${sess.sub} attempted to mutate ${targetIgn} on ${req.url}`);
      sendJson(res, 403, { ok: false, error: "Security Shield: session identity mismatch" });
      return null;
    }
  }
  return { ok: true, ign: sess.sub, session: sess };
}
function requireStaffSession(req, res, minRank = 1, label = "Staff", bodyObj = null) {
  if (hasValidOwnerKey(req, bodyObj)) {
    return { ok: true, actor: primaryWebOwnerIgn || OWNER, role: "owner", rank: 4 };
  }
  const sess = extractRequestSession(req);
  if (!sess || !sess.sub) {
    flagSecurity("anonymous", "ADMIN_PROBE", `Blocked unauthenticated staff API attempt on ${req.url} from ${clientIp(req)}`);
    sendJson(res, 401, { ok: false, error: "Security Shield: authenticated staff token required" });
    return null;
  }
  const actualRole = roleOf(sess.sub);
  const rk = rank(actualRole);
  if (rk < minRank) {
    flagSecurity(sess.sub, "PRIVILEGE_ESCALATION", `Blocked ${sess.sub} (role=${actualRole || "none"}) on ${req.url}`);
    sendJson(res, 403, { ok: false, error: `Requires ${label} — verified role: ${actualRole || "none"}` });
    return null;
  }
  return { ok: true, actor: sess.sub, role: actualRole, rank: rk };
}
function xpTotalForLevel(lvl) {
  if (lvl <= 1) return 0;
  // Automatic XP progression curve from Level 1 to Level 99
  return Math.floor(120 * Math.pow(lvl - 1, 1.82));
}
function xpGainForWager(amt) {
  const w = Math.max(0, Number(amt) || 0);
  if (w <= 0) return 0; // $0 bet demo rounds award 0 XP in production
  return Math.min(2400, 22 + Math.floor(Math.pow(w / 100_000, 0.42) * 18));
}
function computeLevelInfo(u) {
  if (!u) return { level: 1, xp: 0, xpCur: 0, xpNeed: 120, pct: 0 };
  const xp = Math.max(0, Math.floor(u.xp || 0));
  let lv = 1;
  while (lv < 99 && xp >= xpTotalForLevel(lv + 1)) lv++;
  if (lv >= 99) return { level: 99, xp, xpCur: 0, xpNeed: 0, pct: 100 };
  const curBase = xpTotalForLevel(lv);
  const nextBase = xpTotalForLevel(lv + 1);
  const xpCur = xp - curBase;
  const xpNeed = Math.max(1, nextBase - curBase);
  return { level: lv, xp, xpCur, xpNeed, pct: Math.min(100, Math.floor((xpCur / xpNeed) * 100)) };
}
function levelOf(u) {
  return computeLevelInfo(u).level;
}

/* ---- Daily, Weekly & Monthly Wager Rewards ---- */
const REWARD_TIERS = {
  daily: [
    { id: "d1", period: "daily", name: "Bronze Glaze Chest", req: 2_500_000, reward: 50_000, xp: 45 },
    { id: "d2", period: "daily", name: "Emerald Glaze Chest", req: 15_000_000, reward: 300_000, xp: 100 },
    { id: "d3", period: "daily", name: "Diamond Glaze Chest", req: 75_000_000, reward: 1_500_000, xp: 220 },
    { id: "d4", period: "daily", name: "Obsidian Daily Vault", req: 300_000_000, reward: 6_000_000, xp: 480 },
  ],
  weekly: [
    { id: "w1", period: "weekly", name: "Squire Weekly Tribute", req: 15_000_000, reward: 350_000, xp: 130 },
    { id: "w2", period: "weekly", name: "Knight Weekly Tribute", req: 100_000_000, reward: 2_500_000, xp: 320 },
    { id: "w3", period: "weekly", name: "Duke Weekly Tribute", req: 500_000_000, reward: 12_500_000, xp: 750 },
    { id: "w4", period: "weekly", name: "Sovereign Weekly Vault", req: 2_000_000_000, reward: 50_000_000, xp: 1_600 },
  ],
  monthly: [
    { id: "m1", period: "monthly", name: "Iron Monthly Treasury", req: 50_000_000, reward: 1_250_000, xp: 260 },
    { id: "m2", period: "monthly", name: "Royal Gold Treasury", req: 350_000_000, reward: 9_000_000, xp: 680 },
    { id: "m3", period: "monthly", name: "Netherite Monthly Vault", req: 1_500_000_000, reward: 40_000_000, xp: 1_650 },
    { id: "m4", period: "monthly", name: "Eternal Crown Treasury", req: 5_000_000_000, reward: 150_000_000, xp: 3_600 },
  ],
};

function currentRewardWindows(now = Date.now()) {
  const d = new Date(now);
  const dayStart = Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate());
  const dayKey = `${d.getUTCFullYear()}-${String(d.getUTCMonth() + 1).padStart(2, "0")}-${String(d.getUTCDate()).padStart(2, "0")}`;
  const dailyResetAt = dayStart + 86_400_000;

  // Weekly window anchored to Monday 00:00 UTC
  const dow = (d.getUTCDay() + 6) % 7; // 0 = Mon .. 6 = Sun
  const weekStart = dayStart - dow * 86_400_000;
  const weekKey = `W-${Math.floor(weekStart / 86_400_000)}`;
  const weeklyResetAt = weekStart + 7 * 86_400_000;

  // Monthly window anchored to 1st of UTC month
  const monthKey = `${d.getUTCFullYear()}-${String(d.getUTCMonth() + 1).padStart(2, "0")}`;
  const monthlyResetAt = Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1);

  return { dayKey, dailyResetAt, weekKey, weeklyResetAt, monthKey, monthlyResetAt };
}

function syncUserPeriods(u) {
  if (!u) return currentRewardWindows();
  const win = currentRewardWindows();
  if (!u.rw || typeof u.rw !== "object") {
    u.rw = {
      dayKey: win.dayKey, dailyWager: 0, claimedDaily: [],
      weekKey: win.weekKey, weeklyWager: 0, claimedWeekly: [],
      monthKey: win.monthKey, monthlyWager: 0, claimedMonthly: [],
      totalClaimed: 0,
    };
  }
  if (u.rw.dayKey !== win.dayKey) { u.rw.dayKey = win.dayKey; u.rw.dailyWager = 0; u.rw.claimedDaily = []; }
  if (u.rw.weekKey !== win.weekKey) { u.rw.weekKey = win.weekKey; u.rw.weeklyWager = 0; u.rw.claimedWeekly = []; }
  if (u.rw.monthKey !== win.monthKey) { u.rw.monthKey = win.monthKey; u.rw.monthlyWager = 0; u.rw.claimedMonthly = []; }
  if (!Array.isArray(u.rw.claimedDaily)) u.rw.claimedDaily = [];
  if (!Array.isArray(u.rw.claimedWeekly)) u.rw.claimedWeekly = [];
  if (!Array.isArray(u.rw.claimedMonthly)) u.rw.claimedMonthly = [];
  return win;
}

const FLAT_RAKEBACK_PCT = 5.5;
const DAILY_RACE_DURATION_MS = 24 * 60 * 60 * 1000; // 24 Hours
const DAILY_RACE_PRIZES = [
  { rank: 1, label: "1st Place Champion", prize: 10_000_000, reward: 10_000_000 },
  { rank: 2, label: "2nd Place Runner-Up", prize: 5_000_000, reward: 5_000_000 },
  { rank: 3, label: "3rd Place Podium", prize: 2_500_000, reward: 2_500_000 },
  { rank: 4, label: "4th Place Contender", prize: 1_500_000, reward: 1_500_000 },
  { rank: 5, label: "5th Place Contender", prize: 1_000_000, reward: 1_000_000 },
];
const DAILY_RACE_TOTAL_POOL = DAILY_RACE_PRIZES.reduce((s, p) => s + p.prize, 0); // $20,000,000

const dailyRace = {
  raceId: 1,
  startedAt: Date.now(),
  endsAt: Date.now() + DAILY_RACE_DURATION_MS,
  entries: {}, // lowerIgn -> { ign, wager, bets, firstAt, updatedAt }
  history: [], // [{ raceId, endedAt, settledAt, totalPaid, winners: [{ rank, ign, avatar, wager, prize, reward }] }]
};

function rakebackRateForLevel() {
  return FLAT_RAKEBACK_PCT; // Strictly flat 5.5% Instant Rakeback for all players!
}

function pubRakeback(u) {
  const ratePct = FLAT_RAKEBACK_PCT;
  return {
    ratePct,
    maxRatePct: FLAT_RAKEBACK_PCT,
    available: Math.floor(u?.rbAvailable || 0),
    totalClaimed: Math.floor(u?.rbTotalClaimed || 0),
    totalEarned: Math.floor((u?.rbAvailable || 0) + (u?.rbTotalClaimed || 0)),
    wagered: Math.floor(u?.wagered || 0),
    history: Array.isArray(u?.rbHistory) ? u.rbHistory.slice(0, 14) : [],
    tiers: [
      { tier: "Official DonutBolt Instant Rakeback", levels: "ALL PLAYERS", minLvl: 1, maxLvl: 99, rate: FLAT_RAKEBACK_PCT, active: true, unlocked: true }
    ]
  };
}

function getSortedDailyRaceStandings() {
  const arr = Object.values(dailyRace.entries || {}).filter(e => e && Number(e.wager) > 0);
  arr.sort((a, b) => (b.wager - a.wager) || ((a.firstAt || 0) - (b.firstAt || 0)));
  return arr.map((e, idx) => {
    const rk = idx + 1;
    const prizeObj = DAILY_RACE_PRIZES.find(p => p.rank === rk);
    const u = users.get(String(e.ign || "").toLowerCase());
    const prizeAmt = prizeObj ? prizeObj.prize : 0;
    return {
      rank: rk,
      ign: u ? u.ign : e.ign,
      avatar: u ? (u.avatar || "crown") : "crown",
      level: u ? levelOf(u) : 1,
      role: roleOf(u ? u.ign : e.ign),
      wager: Math.floor(e.wager || 0),
      bets: Math.max(1, Math.floor(e.bets || 1)),
      prize: prizeAmt,
      projectedReward: prizeAmt,
    };
  });
}

function settleDailyWagerRaceIfDue(forceNow = false) {
  const now = Date.now();
  if (!forceNow && now < dailyRace.endsAt) return null;

  const standings = getSortedDailyRaceStandings();
  const winners = [];
  let totalPaid = 0;
  for (let i = 0; i < Math.min(DAILY_RACE_PRIZES.length, standings.length); i++) {
    const st = standings[i];
    const prize = DAILY_RACE_PRIZES[i].prize;
    const u = ensureUser(st.ign);
    if (u && prize > 0) {
      withUserLock(u.ign, () => {
        u.wallet = Math.floor((u.wallet || 0) + prize);
        u.netProfit = (u.netProfit || 0) + prize;
        u.raceTotalWon = Math.floor((u.raceTotalWon || 0) + prize);
        syncPeakBalance(u);
      });
      totalPaid += prize;
      notify(u.ign, `🏆 You placed #${st.rank} in the 24h Daily Wager Race and received +$${prize.toLocaleString()} in your DonutBolt balance!`);
      broadcast({ type: "deposit_live", ign: u.ign, amount: prize, wallet: u.wallet, id: `RACE-${dailyRace.raceId}-${st.rank}`, at: now });
      winners.push({
        rank: st.rank,
        ign: u.ign,
        avatar: u.avatar || "crown",
        wager: st.wager,
        prize,
        reward: prize,
      });
    }
  }

  const finishedRecord = {
    raceId: dailyRace.raceId,
    startedAt: dailyRace.startedAt,
    endedAt: now,
    settledAt: now,
    totalPaid,
    winners,
  };
  if (!Array.isArray(dailyRace.history)) dailyRace.history = [];
  if (winners.length > 0) {
    dailyRace.history.unshift(finishedRecord);
    if (dailyRace.history.length > 10) dailyRace.history.length = 10;
    const champ = winners[0];
    pushChatSys(`🏆👑 24h Daily Wager Race #${finishedRecord.raceId} Complete! 1st Place ${champ.ign} won +$${champ.prize.toLocaleString()} in site balance! New $20M 24h Race is LIVE!`);
  }

  dailyRace.raceId = Math.max(1, Number(dailyRace.raceId || 1)) + 1;
  dailyRace.startedAt = now;
  dailyRace.endsAt = now + DAILY_RACE_DURATION_MS;
  dailyRace.entries = {};
  savePersistedDb();
  broadcast({ type: "daily_race_settled", winners, totalPaid, race: pubDailyRace(null) });
  return finishedRecord;
}

setInterval(() => {
  try { settleDailyWagerRaceIfDue(false); } catch {}
}, 5000).unref?.();

function pubDailyRace(u) {
  settleDailyWagerRaceIfDue(false);
  const now = Date.now();
  const standings = getSortedDailyRaceStandings();
  const myLow = u ? u.ign.toLowerCase() : "";
  const myRow = myLow ? standings.find(r => r.ign.toLowerCase() === myLow) : null;
  let needForNextRank = 0;
  let nextRankTarget = 1;
  if (myRow) {
    if (myRow.rank > 1) {
      const above = standings[myRow.rank - 2];
      nextRankTarget = myRow.rank - 1;
      needForNextRank = Math.max(1, (above.wager - myRow.wager) + 1);
    } else {
      nextRankTarget = 1;
      needForNextRank = 0;
    }
  } else if (standings.length > 0) {
    const targetIdx = Math.min(standings.length - 1, DAILY_RACE_PRIZES.length - 1);
    nextRankTarget = targetIdx + 1;
    needForNextRank = Math.max(1, standings[targetIdx].wager + 1);
  } else {
    nextRankTarget = 1;
    needForNextRank = 1;
  }

  const msLeft = Math.max(0, dailyRace.endsAt - now);
  const proj = myRow ? myRow.prize : 0;
  return {
    now,
    raceId: dailyRace.raceId,
    startedAt: dailyRace.startedAt,
    endsAt: dailyRace.endsAt,
    msLeft,
    timeLeftMs: msLeft,
    totalPool: DAILY_RACE_TOTAL_POOL,
    firstPrize: DAILY_RACE_PRIZES[0].prize,
    prizes: DAILY_RACE_PRIZES,
    leaders: standings.slice(0, 10),
    leaderboard: standings.slice(0, 15),
    totalParticipants: standings.length,
    myWager: myRow ? myRow.wager : 0,
    myRank: myRow ? myRow.rank : null,
    myProjectedPrize: proj,
    myProjectedReward: proj,
    nextRankTarget,
    needForNextRank,
    myTotalRaceWon: Math.floor(u?.raceTotalWon || 0),
    history: Array.isArray(dailyRace.history) ? dailyRace.history.slice(0, 6) : [],
  };
}

function recordUserWager(u, amt, gameKey = "originals") {
  if (!u) return 0;
  const w = Math.max(0, Math.floor(Number(amt) || 0));
  syncUserPeriods(u);
  let rbEarned = 0;
  if (w > 0) {
    u.wagered = (u.wagered || 0) + w;
    u.rw.dailyWager = (u.rw.dailyWager || 0) + w;
    u.rw.weeklyWager = (u.rw.weeklyWager || 0) + w;
    u.rw.monthlyWager = (u.rw.monthlyWager || 0) + w;
    if (u.wagerReq > 0) {
      u.wagerReq = Math.max(0, u.wagerReq - w);
      if (u.wagerReq === 0) u.wagerReqTotal = 0;
    }

    // Record real balance wager into active 24h Daily Wager Race (exclude any legacy demoCredited accounts)
    if (!(u.demoCredited > 0)) {
      settleDailyWagerRaceIfDue(false);
      const key = u.ign.toLowerCase();
      const now = Date.now();
      if (!dailyRace.entries[key]) {
        dailyRace.entries[key] = { ign: u.ign, wager: 0, bets: 0, firstAt: now, updatedAt: now };
      }
      dailyRace.entries[key].ign = u.ign;
      dailyRace.entries[key].wager = Math.floor((dailyRace.entries[key].wager || 0) + w);
      dailyRace.entries[key].bets = Math.floor((dailyRace.entries[key].bets || 0) + 1);
      dailyRace.entries[key].updatedAt = now;
    }

    const ratePct = FLAT_RAKEBACK_PCT;
    rbEarned = Math.max(1, Math.floor(w * 0.025 * (ratePct / 100)));
    u.rbAvailable = Math.floor((u.rbAvailable || 0) + rbEarned);
    if (!Array.isArray(u.rbHistory)) u.rbHistory = [];
    u.rbHistory.unshift({
      id: "rb-" + Date.now() + "-" + Math.floor(Math.random() * 999),
      kind: "accrual",
      game: String(gameKey || "originals"),
      wager: w,
      amount: rbEarned,
      ratePct,
      at: Date.now()
    });
    if (u.rbHistory.length > 20) u.rbHistory.length = 20;
    checkVaultProgress(u.ign);
  }
  return rbEarned;
}

function pubRewards(u) {
  return pubDailyRace(u);
}

function pubUser(u) {
  if (!u) return null;
  u.role = roleOf(u.ign);
  delete u.levelOverride;
  syncPeakBalance(u);
  syncUserPeriods(u);
  const li = computeLevelInfo(u);
  const fav = computeFavGame(u.gamePlays);
  const raceEntry = dailyRace.entries[u.ign.toLowerCase()];
  return {
    ign: u.ign, role: u.role, wallet: u.wallet,
    deposited: u.deposited, wagered: u.wagered,
    netProfit: u.netProfit || 0,
    highestBalance: u.highestBalance || u.wallet || 0,
    favGame: fav,
    gamePlays: u.gamePlays || {},
    welcomed: !!u.welcomed,
    wagerReq: u.wagerReq || 0,
    wagerReqTotal: u.wagerReqTotal || 0,
    lastWithdrawAt: u.lastWithdrawAt || 0,
    nextWithdrawAt: u.lastWithdrawAt ? (u.lastWithdrawAt + WITHDRAW_COOLDOWN_MS) : 0,
    level: li.level, xp: li.xp, xpCur: li.xpCur, xpNeed: li.xpNeed, xpPct: li.pct,
    rewardsReadyCount: 0,
    rewardsReadyAmount: 0,
    rakebackRate: FLAT_RAKEBACK_PCT,
    rakebackAvailable: Math.floor(u.rbAvailable || 0),
    rakebackTotalClaimed: Math.floor(u.rbTotalClaimed || 0),
    raceWager24h: Math.floor(raceEntry?.wager || 0),
    raceTotalWon: Math.floor(u.raceTotalWon || 0),
    dailyWager: u.rw?.dailyWager || 0,
    weeklyWager: u.rw?.weeklyWager || 0,
    monthlyWager: u.rw?.monthlyWager || 0,
    discord: u.discord || "", referredBy: u.referredBy || "", refFlag: u.refFlag || "",
    mcVerified: !!u.mcVerified,
    mcVerifiedAt: u.mcVerifiedAt || 0,
    refMilestonesClaimed: Array.isArray(u.refMilestonesClaimed) ? u.refMilestonesClaimed.slice() : [],
    refMilestoneTotalClaimed: Math.floor(u.refMilestoneTotalClaimed || 0),
    avatar: u.avatar || "crown", muted: mutedIgns.has(u.ign.toLowerCase()),
    seeds: pubSeeds(u),
    createdAt: u.createdAt,
  };
}
function ensureUser(ign) {
  const key = String(ign || "").toLowerCase();
  if (!IGN_RE.test(ign || "")) return null;
  let u = users.get(key);
  if (!u) {
    u = {
      ign, role: roleOf(ign), wallet: 0,
      deposited: 0, realDeposited: 0, demoCredited: 0,
      wagered: 0, netProfit: 0, highestBalance: 0,
      gamePlays: {}, welcomed: false,
      wagerReq: 0, wagerReqTotal: 0, lastWithdrawAt: 0,
      xp: 0,
      mcVerified: rank(roleOf(ign)) >= 1,
      mcVerifiedAt: rank(roleOf(ign)) >= 1 ? Date.now() : 0,
      refMilestonesClaimed: [],
      refMilestoneTotalClaimed: 0,
      discord: "", referredBy: "", refFlag: "",
      avatar: "crown", ip: "", deviceId: "", createdAt: Date.now(),
    };
    syncUserPeriods(u);
    users.set(key, u);
  } else {
    if (!Array.isArray(u.refMilestonesClaimed)) u.refMilestonesClaimed = [];
    if (rank(roleOf(u.ign)) >= 1 && !u.mcVerified) u.mcVerified = true;
  }
  return u;
}

// Ensure primary Owner account exists (zero fake bots or fake chat messages)
(function initOwnerProfile() {
  const u = ensureUser(OWNER);
  if (u && u.wallet === 0 && u.deposited === 0) {
    Object.assign(u, {
      ign: OWNER,
      wallet: 250_000_000,
      deposited: 250_000_000,
      wagered: 0,
      netProfit: 0,
      highestBalance: 250_000_000,
      xp: 0,
      mcVerified: true,
      avatar: "crown",
      welcomed: false
    });
  } else if (u) {
    u.mcVerified = true;
  }
})();

/* ---- Referral Vaults + Every-10-Referrals $50M Milestone + Top 10 Leaderboard ---- */
function isReferralVerifiedUser(uObj) {
  if (!uObj || uObj.refFlag) return false;
  return !!(uObj.mcVerified || (uObj.deposited || 0) >= REF_DEPOSIT_REQ);
}

function computeTop10Referrers() {
  const counts = new Map(); // lower -> { ign, verifiedCount, totalCount }
  for (const u of users.values()) {
    if (!u || !u.referredBy || u.refFlag) continue;
    const refLow = String(u.referredBy).toLowerCase();
    if (FAKE_BOT_NAMES.has(refLow)) continue;
    const refOwner = users.get(refLow);
    const displayIgn = refOwner ? refOwner.ign : u.referredBy;
    if (!counts.has(refLow)) {
      counts.set(refLow, { key: refLow, ign: displayIgn, verifiedCount: 0, totalCount: 0 });
    }
    const rec = counts.get(refLow);
    rec.totalCount += 1;
    if (isReferralVerifiedUser(u)) rec.verifiedCount += 1;
  }
  // Also include vault records so legacy vault referrals are counted accurately
  for (const v of vaults) {
    if (!v || !v.referrer) continue;
    const refLow = String(v.referrer).toLowerCase();
    if (FAKE_BOT_NAMES.has(refLow)) continue;
    const refOwner = users.get(refLow);
    if (!counts.has(refLow)) {
      counts.set(refLow, { key: refLow, ign: refOwner ? refOwner.ign : v.referrer, verifiedCount: 0, totalCount: 0 });
    }
    const rec = counts.get(refLow);
    const referredU = users.get(String(v.referred || "").toLowerCase());
    if (!referredU || String(referredU.referredBy || "").toLowerCase() !== refLow) {
      rec.totalCount += 1;
      if (v.status === "awaiting_release" || v.status === "released") rec.verifiedCount += 1;
    }
  }

  const rows = Array.from(counts.values()).map(r => {
    const ru = users.get(r.key);
    const relVaults = vaults.filter(v => v.referrer.toLowerCase() === r.key && v.status === "released").length;
    const milestoneEarned = ru ? Math.floor(ru.refMilestoneTotalClaimed || 0) : 0;
    const vaultEarned = relVaults * VAULT_AMOUNT;
    return {
      ign: r.ign,
      avatar: ru?.avatar || "crown",
      level: ru ? levelOf(ru) : 1,
      role: roleOf(r.ign),
      verifiedReferrals: r.verifiedCount,
      totalReferrals: r.totalCount,
      milestonesUnlocked: Math.floor(r.verifiedCount / REF_MILESTONE_STEP),
      milestoneEarned,
      vaultEarned,
      totalEarned: milestoneEarned + vaultEarned
    };
  });

  rows.sort((a, b) =>
    (b.verifiedReferrals - a.verifiedReferrals) ||
    (b.totalReferrals - a.totalReferrals) ||
    (b.totalEarned - a.totalEarned) ||
    a.ign.localeCompare(b.ign)
  );

  return rows.slice(0, 10).map((r, idx) => ({ rank: idx + 1, ...r }));
}

function computeReferralSummary(meIgn) {
  const cleanMe = String(meIgn || "").trim();
  const meLow = cleanMe.toLowerCase();
  const u = meLow ? users.get(meLow) : null;
  if (u && !Array.isArray(u.refMilestonesClaimed)) u.refMilestonesClaimed = [];

  // Gather all referred users + vaults for this referrer
  const vaultList = meLow ? vaults.filter(v => v.referrer.toLowerCase() === meLow) : [];
  const seenReferred = new Set();
  const detailedList = [];

  for (const v of vaultList) {
    const rLow = String(v.referred || "").toLowerCase();
    seenReferred.add(rLow);
    const r = users.get(rLow);
    const verified = r ? isReferralVerifiedUser(r) : (v.status === "awaiting_release" || v.status === "released");
    detailedList.push({
      ...v,
      mcVerified: verified,
      referredVerified: verified,
      referredDeposit: r ? r.deposited : 0,
      referredWager: r ? r.wagered : 0,
      referredDiscord: r ? r.discord : "",
      referredWallet: r ? r.wallet : 0,
    });
  }

  if (meLow) {
    for (const r of users.values()) {
      if (!r || !r.referredBy || r.referredBy.toLowerCase() !== meLow) continue;
      const rLow = r.ign.toLowerCase();
      if (seenReferred.has(rLow)) continue;
      seenReferred.add(rLow);
      const ver = isReferralVerifiedUser(r);
      detailedList.push({
        id: "REF-" + r.ign,
        referrer: u ? u.ign : cleanMe,
        referred: r.ign,
        amount: VAULT_AMOUNT,
        status: r.refFlag ? "flagged" : "in_progress",
        mcVerified: ver,
        referredVerified: ver,
        referredDeposit: r.deposited || 0,
        referredWager: r.wagered || 0,
        referredDiscord: r.discord || "",
        referredWallet: r.wallet || 0,
        at: r.createdAt || Date.now()
      });
    }
  }

  const verifiedReferrals = detailedList.filter(x => x.mcVerified && x.status !== "flagged").length;
  const totalReferrals = detailedList.filter(x => x.status !== "flagged").length;
  const awaitingCount = vaultList.filter(v => v.status === "awaiting_release").length;
  const releasedCount = vaultList.filter(v => v.status === "released").length;
  const inProgressCount = vaultList.filter(v => v.status === "in_progress").length;

  const claimedSet = new Set(u ? u.refMilestonesClaimed.map(Number) : []);
  const unlockedMilestones = [];
  const claimableMilestones = [];
  const totalMilestoneTiers = Math.floor(verifiedReferrals / REF_MILESTONE_STEP);
  for (let i = 1; i <= totalMilestoneTiers; i++) {
    const thresh = i * REF_MILESTONE_STEP;
    unlockedMilestones.push(thresh);
    if (!claimedSet.has(thresh)) claimableMilestones.push(thresh);
  }

  const nextMilestoneTarget = (totalMilestoneTiers + 1) * REF_MILESTONE_STEP;
  const intoCurrentTier = verifiedReferrals % REF_MILESTONE_STEP;
  const claimableBonusAmount = claimableMilestones.length * REF_MILESTONE_BONUS;
  const totalMilestoneEarned = u ? Math.floor(u.refMilestoneTotalClaimed || (claimedSet.size * REF_MILESTONE_BONUS)) : 0;
  const awaitingVaultBalance = awaitingCount * VAULT_AMOUNT;
  const releasedVaultBalance = releasedCount * VAULT_AMOUNT;
  const inProgressVaultBalance = inProgressCount * VAULT_AMOUNT;

  return {
    ok: true,
    ign: u ? u.ign : cleanMe,
    personalCode: u ? u.ign : cleanMe,
    personalLink: `https://${publicDomain}/?ref=${encodeURIComponent(u ? u.ign : (cleanMe || OWNER))}`,
    referredBy: u ? u.referredBy : "",
    refFlag: u ? u.refFlag : "",
    verifiedReferrals,
    totalReferrals,
    vaultAmount: VAULT_AMOUNT,
    depositReq: REF_DEPOSIT_REQ,
    wagerReq: REF_WAGER_REQ,
    awaitingCount,
    releasedCount,
    inProgressCount,
    awaitingVaultBalance,
    releasedVaultBalance,
    inProgressVaultBalance,
    totalVaultBalance: awaitingVaultBalance + claimableBonusAmount,
    milestoneStep: REF_MILESTONE_STEP,
    milestoneBonus: REF_MILESTONE_BONUS,
    unlockedMilestones,
    claimedMilestones: Array.from(claimedSet).sort((a, b) => a - b),
    claimableMilestones,
    claimableBonusAmount,
    totalMilestoneEarned,
    nextMilestoneTarget,
    progressToNext: intoCurrentTier,
    progressPct: Math.min(100, Math.round((intoCurrentTier / REF_MILESTONE_STEP) * 100)),
    list: detailedList.sort((a, b) => (b.at || 0) - (a.at || 0)),
    top10Referrers: computeTop10Referrers(),
  };
}
function applyRefCodeToUser(u, ref, ip, did) {
  if (!ref || !IGN_RE.test(ref)) return { ok: false, error: "Enter a valid 3–16 character referral code (IGN)" };
  if (u.referredBy) return { ok: false, error: `Already referred by ${u.referredBy}` };
  const key = u.ign.toLowerCase();
  const refLower = ref.toLowerCase();
  const refUser = users.get(refLower);
  const sameSelf = refLower === key;
  const sameDevice = !!(did && Array.from(users.values()).some(other =>
    other.ign.toLowerCase() !== key && other.deviceId === did && (other.ign.toLowerCase() === refLower || !!other.referredBy)
  ));
  const samePublicIp = !!(!isPrivateIp(ip) && Array.from(users.values()).some(other =>
    other.ign.toLowerCase() !== key && other.ip === ip && (other.ign.toLowerCase() === refLower || !!other.referredBy)
  ));
  if (sameSelf) {
    u.refFlag = "Self-referral blocked";
    flagSecurity(u.ign, "ALT-REF", `${u.ign} tried to use their own referral code`);
    return { ok: false, error: "You cannot apply your own referral code" };
  }
  if (sameDevice || samePublicIp) {
    u.refFlag = "Alt account detected — referral vault blocked";
    flagSecurity(u.ign, "ALT-REF", `Blocked alt referral: ${u.ign} -> ${ref} (${sameDevice ? "same device" : "same IP"})`);
    return { ok: false, error: "Alt account detected — referral code blocked" };
  }
  u.referredBy = refUser ? refUser.ign : ref;
  u.refFlag = "";
  if (!vaults.some(v => v.referred.toLowerCase() === key)) {
    vaults.push({ id: "VLT-" + (seq++), referrer: u.referredBy, referred: u.ign, amount: VAULT_AMOUNT, status: "in_progress", at: Date.now() });
  }
  notify(u.referredBy, `🎁 ${u.ign} applied your referral code! Their $10M vault unlocks after $1M deposit, $3M wager & Discord.`);
  checkVaultProgress(u.ign);
  return { ok: true, referredBy: u.referredBy };
}
function checkVaultProgress(referredIgn) {
  const u = users.get(String(referredIgn).toLowerCase());
  if (!u) return;
  for (const v of vaults) {
    if (v.referred.toLowerCase() === u.ign.toLowerCase() && v.status === "in_progress") {
      if (u.deposited >= REF_DEPOSIT_REQ && u.wagered >= REF_WAGER_REQ && u.discord) {
        v.status = "awaiting_release";
        notify("admins", `🏆 Vault ready: ${v.referrer} earned $${VAULT_AMOUNT.toLocaleString()} from ${v.referred} (deposit $1M ✓ wager $3M ✓ Discord ✓) — awaiting owner release`);
        notify(v.referrer, `🎉 Your referral ${v.referred} completed all requirements! Your $10M vault is awaiting owner release.`);
      }
    }
  }
}
function creditConfirmedDeposit(u, amount, isReal = true) {
  u.wallet += amount;
  u.deposited += amount;
  if (isReal) {
    u.realDeposited = (u.realDeposited || 0) + amount;
  } else {
    u.demoCredited = (u.demoCredited || 0) + amount;
  }
  const reqAdd = Math.round(amount * DEPOSIT_WAGER_MULT);
  u.wagerReq = (u.wagerReq || 0) + reqAdd;
  u.wagerReqTotal = (u.wagerReqTotal || 0) + reqAdd;
  checkVaultProgress(u.ign);
  if (amount >= 1_000_000_000) {
    const tier = amount === 1_000_000_000 ? "1b" : (amount >= 5_000_000_000 ? "5b" : "over1b");
    broadcast({ type: "big_deposit", ign: u.ign, amount, tier, wallet: u.wallet, at: Date.now() });
    pushChatSys(`👑💎 WHALE DEPOSIT! ${u.ign} just deposited $${amount.toLocaleString()} into DonutBolt!`);
  }
}
function groupAwaitingByReferrer() {
  const map = new Map();
  for (const v of vaults) {
    if (v.status !== "awaiting_release") continue;
    const k = v.referrer.toLowerCase();
    if (!map.has(k)) map.set(k, { referrer: v.referrer, count: 0, total: 0, referred: [], ids: [] });
    const g = map.get(k);
    g.count += 1; g.total += v.amount; g.referred.push(v.referred); g.ids.push(v.id);
  }
  return Array.from(map.values());
}
function adminStateFor(role) {
  const rk = rank(role);
  const now = Date.now();
  const activeVerifications = [];
  for (const [k, pv] of pendingVerifications.entries()) {
    if (!pv.verified && pv.expiresAt > now) {
      activeVerifications.push({
        ign: pv.ign,
        expectedMsg: pv.expectedMsg,
        command: `/msg ${payTargetIgn || OWNER} ${pv.expectedMsg}`,
        createdAt: pv.createdAt,
        expiresAt: pv.expiresAt
      });
    }
  }
  activeVerifications.sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
  return {
    role, ownerFund, arenaLocked, payTargetIgn, vpnEnabled: !!(VPN_API_KEY || IPHUB_KEY),
    siteUpdate: pubSiteUpdate(),
    pendingVerifications: activeVerifications,
    fundLog: rk >= 3 ? fundLog.slice(-10).reverse() : [],
    deposits: deposits.filter(d => d.status === "pending").reverse(),
    withdraws: withdraws.filter(w => w.status === "pending" || w.status === "paying" || w.status === "manual_review").reverse(),
    vaultsAwaiting: vaults.filter(v => v.status === "awaiting_release"),
    vaultsByUser: groupAwaitingByReferrer(),
    vaultsInProgress: vaults.filter(v => v.status === "in_progress"),
    vaultsReleased: vaults.filter(v => v.status === "released").slice(-20).reverse(),
    promos: Array.from(promoCodes.values()).map(p => ({ code: p.code, amount: p.amount, uses: p.usedBy.size, maxUses: p.maxUses })),
    securityFlags: securityFlags.slice(-30).reverse(),
    muted: Array.from(mutedIgns),
    staff: { owner: OWNER, coowners: Array.from(COOWNERS), admins: Array.from(ADMINS), mods: Array.from(MODS) },
    bot: pubBotState(),
    botSecret: rk >= 4 ? BOT_SECRET : undefined,
    ownerMasterKey: rk >= 4 ? OWNER_MASTER_KEY : undefined,
    publicTunnelUrl: getPublicTunnelUrl(),
    notifications: notifications.slice(-30).reverse(),
    stats: { users: users.size, online: liveCount(), vaultAmount: VAULT_AMOUNT },
  };
}

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".js": "application/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".jpg": "image/jpeg",
  ".jpeg": "image/jpeg",
  ".png": "image/png",
  ".webp": "image/webp",
  ".svg": "image/svg+xml",
};

const APP_ICON_SVG = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 128 128">
  <rect width="128" height="128" rx="28" fill="#0d1124"/>
  <rect x="6" y="6" width="116" height="116" rx="23" fill="#151c38" stroke="#38bdf8" stroke-width="3"/>
  <circle cx="64" cy="70" r="34" fill="#d97706" stroke="#0d1124" stroke-width="3"/>
  <path d="M32 67 C32 47,47 36,64 36 C81 36,96 47,96 67 C96 75,89 77,84 74 C78 71,74 79,67 76 C60 73,56 79,49 74 C42 69,36 76,32 67 Z" fill="#38bdf8"/>
  <circle cx="64" cy="70" r="12" fill="#151c38" stroke="#0d1124" stroke-width="2.5"/>
  <polygon points="72,12 46,56 64,56 54,96 86,46 67,46" fill="#fde047" stroke="#0d1124" stroke-width="3" stroke-linejoin="round"/>
</svg>`;

/* ---- Atomic Full-State Persistent JSON Database (Zero Data Loss Across Restarts!) ---- */
function loadPersistedDb() {
  try {
    const bakFile = DB_FILE + ".bak";
    const candidates = [DB_FILE, bakFile, LEGACY_DB_FILE].filter(f => fs.existsSync(f));
    if (!candidates.length) return;
    let raw = null;
    for (const src of candidates) {
      try {
        raw = JSON.parse(fs.readFileSync(src, "utf8"));
        if (raw && typeof raw === "object") break;
      } catch {}
    }
    if (!raw) return;

    if (raw.publicDomain && !raw.publicDomain.includes("donutroyale")) publicDomain = raw.publicDomain;
    primaryWebOwnerIgn = OWNER;
    OWNERS.clear();
    OWNERS.add(OWNER.toLowerCase());
    if (raw.payTargetIgn && String(raw.payTargetIgn).toLowerCase() !== "spongebob.zip") {
      payTargetIgn = raw.payTargetIgn;
      botState.botIgn = raw.payTargetIgn;
    } else {
      payTargetIgn = DEFAULT_PAY_IGN;
      botState.botIgn = DEFAULT_PAY_IGN;
    }
    if (typeof raw.ownerFund === "number") ownerFund = raw.ownerFund;
    if (typeof raw.arenaLocked === "boolean") arenaLocked = raw.arenaLocked;
    if (typeof raw.seq === "number" && raw.seq > seq) seq = raw.seq;

    if (raw.staff && typeof raw.staff === "object") {
      COOWNERS.clear(); ADMINS.clear(); MODS.clear();
      if (Array.isArray(raw.staff.muted)) { mutedIgns.clear(); raw.staff.muted.forEach(s => mutedIgns.add(String(s).toLowerCase())); }
    }

    if (raw.siteUpdate && typeof raw.siteUpdate === "object") {
      siteUpdate.active = Boolean(raw.siteUpdate.active);
      siteUpdate.phase = raw.siteUpdate.phase || (siteUpdate.active ? "maintenance" : "live");
      siteUpdate.countdownEndsAt = Number(raw.siteUpdate.countdownEndsAt || 0);
      siteUpdate.startedAt = Number(raw.siteUpdate.startedAt || 0);
    }

    if (raw.botConfig && typeof raw.botConfig === "object") {
      botState.autoPayWithdraws = false;
      if (typeof raw.botConfig.depositsHandled === "number") botState.depositsHandled = raw.botConfig.depositsHandled;
      if (typeof raw.botConfig.withdrawsPaid === "number") botState.withdrawsPaid = raw.botConfig.withdrawsPaid;
      if (Array.isArray(raw.botConfig.logs)) botState.logs = raw.botConfig.logs.slice(0, 30);
    }

    if (Array.isArray(raw.users)) {
      for (const u of raw.users) {
        if (u && u.ign && !FAKE_BOT_NAMES.has(String(u.ign).toLowerCase())) {
          delete u.levelOverride;
          if (!Array.isArray(u.refMilestonesClaimed)) u.refMilestonesClaimed = [];
          if (String(u.ign).toLowerCase() === "vynn_noir") {
            u.ign = OWNER;
          }
          u.role = String(u.ign).toLowerCase() === OWNER.toLowerCase() ? "owner" : "none";
          syncUserPeriods(u);
          ensureUserSeeds(u);
          users.set(u.ign.toLowerCase(), u);
        }
      }
    }
    if (Array.isArray(raw.deposits)) {
      deposits.splice(0, deposits.length, ...raw.deposits);
    }
    if (Array.isArray(raw.withdraws)) {
      withdraws.splice(0, withdraws.length, ...raw.withdraws);
    }
    if (Array.isArray(raw.vaults)) {
      vaults.splice(0, vaults.length, ...raw.vaults);
    }
    if (Array.isArray(raw.promos)) {
      for (const p of raw.promos) {
        if (p && p.code && !LEGACY_DEMO_PROMOS.has(String(p.code).toUpperCase())) {
          promoCodes.set(String(p.code).toUpperCase(), {
            code: String(p.code).toUpperCase(),
            amount: Number(p.amount) || 0,
            maxUses: Number(p.maxUses) || 100,
            usedBy: new Set(Array.isArray(p.usedBy) ? p.usedBy : [])
          });
        }
      }
    }
    if (raw.dailyRace && typeof raw.dailyRace === "object") {
      if (typeof raw.dailyRace.raceId === "number") dailyRace.raceId = raw.dailyRace.raceId;
      if (typeof raw.dailyRace.startedAt === "number") dailyRace.startedAt = raw.dailyRace.startedAt;
      if (typeof raw.dailyRace.endsAt === "number") dailyRace.endsAt = raw.dailyRace.endsAt;
      if (raw.dailyRace.entries && typeof raw.dailyRace.entries === "object") dailyRace.entries = raw.dailyRace.entries;
      if (Array.isArray(raw.dailyRace.history)) dailyRace.history = raw.dailyRace.history.slice(0, 10);
    }
    if (Array.isArray(raw.betsLedger) && raw.betsLedger.length) {
      betsLedger.splice(0, betsLedger.length, ...raw.betsLedger.slice(0, 500));
    }
    if (Array.isArray(raw.tickets) && raw.tickets.length) {
      const realTickets = raw.tickets.filter(t => t && !FAKE_BOT_NAMES.has(String(t.ign || "").toLowerCase()));
      tickets.splice(0, tickets.length, ...realTickets);
    }
    if (Array.isArray(raw.chatHistory) && raw.chatHistory.length) {
      const migratedChat = raw.chatHistory.slice(-80).map(m => {
        if (!m) return m;
        if (m.ign && String(m.ign).toLowerCase() === "vynn_noir") {
          return { ...m, ign: OWNER, role: "owner" };
        }
        return m;
      });
      chatHistory.splice(0, chatHistory.length, ...migratedChat);
    }
    if (Array.isArray(raw.suggestions) && raw.suggestions.length) {
      suggestions.splice(0, suggestions.length, ...raw.suggestions.slice(0, 200));
    }
    if (Array.isArray(raw.fundLog) && raw.fundLog.length) {
      fundLog.splice(0, fundLog.length, ...raw.fundLog.slice(-100));
    }
    if (Array.isArray(raw.securityFlags) && raw.securityFlags.length) {
      securityFlags.splice(0, securityFlags.length, ...raw.securityFlags.slice(-150));
    }
    if (Array.isArray(raw.pendingVerifications)) {
      const now = Date.now();
      for (const pv of raw.pendingVerifications) {
        if (pv && pv.ign && pv.expiresAt > now) {
          pendingVerifications.set(String(pv.ign).toLowerCase(), pv);
        }
      }
    }
  } catch (e) {
    console.error("DB load warning:", e.message);
  }
}

function savePersistedDb() {
  try {
    fs.mkdirSync(path.dirname(DB_FILE), { recursive: true });
    const now = Date.now();
    const activePending = [];
    for (const [k, pv] of pendingVerifications.entries()) {
      if (pv.expiresAt > now) activePending.push(pv);
      else if (!pv.verified) pendingVerifications.delete(k);
    }
    const snapshot = {
      brand: "DonutBolt",
      version: backendCfg.APP_VERSION,
      savedAt: now,
      publicDomain,
      primaryWebOwnerIgn,
      payTargetIgn,
      ownerFund,
      arenaLocked,
      siteUpdate: pubSiteUpdate(),
      seq,
      staff: {
        owners: Array.from(OWNERS),
        coowners: Array.from(COOWNERS),
        admins: Array.from(ADMINS),
        mods: Array.from(MODS),
        muted: Array.from(mutedIgns),
      },
      botConfig: {
        autoPayWithdraws: botState.autoPayWithdraws,
        depositsHandled: botState.depositsHandled,
        withdrawsPaid: botState.withdrawsPaid,
        logs: botState.logs.slice(0, 30),
      },
      users: Array.from(users.values()),
      deposits,
      withdraws,
      vaults,
      promos: Array.from(promoCodes.values()).map(p => ({
        code: p.code,
        amount: p.amount,
        maxUses: p.maxUses,
        usedBy: Array.from(p.usedBy || [])
      })),
      betsLedger: betsLedger.slice(0, 500),
      tickets,
      chatHistory: chatHistory.slice(-80),
      suggestions: suggestions.slice(0, 200),
      fundLog: fundLog.slice(-100),
      securityFlags: securityFlags.slice(-150),
      pendingVerifications: activePending,
      dailyRace: {
        raceId: dailyRace.raceId,
        startedAt: dailyRace.startedAt,
        endsAt: dailyRace.endsAt,
        entries: dailyRace.entries,
        history: (dailyRace.history || []).slice(0, 10),
      },
    };
    const jsonStr = JSON.stringify(snapshot);
    const tmpFile = DB_FILE + ".tmp";
    fs.writeFileSync(tmpFile, jsonStr);
    if (fs.existsSync(DB_FILE)) {
      try { fs.copyFileSync(DB_FILE, DB_FILE + ".bak"); } catch {}
    }
    fs.renameSync(tmpFile, DB_FILE);
  } catch (e) {
    console.error("DB save warning:", e.message);
  }
}

loadPersistedDb();
setInterval(savePersistedDb, 5000).unref?.();
process.on("SIGTERM", () => { savePersistedDb(); process.exit(0); });
process.on("SIGINT", () => { savePersistedDb(); process.exit(0); });
process.on("SIGHUP", () => { savePersistedDb(); process.exit(0); });
process.on("beforeExit", () => { savePersistedDb(); });
process.on("uncaughtException", (err) => { console.error("Uncaught error:", err); savePersistedDb(); });

const server = http.createServer((req, res) => {
  req._dbzRes = res;
  res._dbzReq = req;
  applySecurityHeaders(res);
  res.setHeader("Access-Control-Allow-Origin", "*");
  res.setHeader("Access-Control-Allow-Methods", "GET, POST, OPTIONS");
  res.setHeader("Access-Control-Allow-Headers", "Content-Type, Authorization, X-Session-Token, X-Bot-Secret, X-Device-Secret, X-Owner-Key");
  if (req.method === "OPTIONS") { res.writeHead(204); return res.end(); }

  const ip = clientIp(req);
  const waf = inspectWafRequest(req, ip);
  if (waf.blocked) {
    flagSecurity("WAF", waf.reason, `Blocked ${req.method} ${String(req.url).slice(0, 120)} from ${ip}`);
    return sendJson(res, waf.code, { ok: false, error: waf.message });
  }

  const url = new URL(req.url, "http://localhost");
  const p = url.pathname;
  if (req.method === "POST") {
    if (!checkRateLimit(ip, "post", 300)) {
      return sendJson(res, 429, { ok: false, error: "Too many requests — please slow down" });
    }
    res.on("finish", () => {
      if (res.statusCode >= 200 && res.statusCode < 400) savePersistedDb();
    });
  }

  /* ---------- Cloud Healthcheck, DonutBolt Backend Status, PWA Manifest & Domain API ---------- */
  if (p === "/healthz") {
    return sendJson(res, 200, {
      ok: true,
      brand: "DonutBolt",
      version: backendCfg.APP_VERSION,
      status: "live",
      domain: publicDomain,
      uptimeSec: Math.floor((Date.now() - SERVER_BOOT_AT) / 1000)
    });
  }
  if ((p === "/api/status" || p === "/api/backend/status") && req.method === "GET") {
    return sendJson(res, 200, buildBackendTelemetry({
      appName: backendCfg.APP_NAME,
      version: backendCfg.APP_VERSION,
      domain: publicDomain,
      bootAt: SERVER_BOOT_AT,
      usersMap: users,
      betsLedger,
      deposits,
      withdraws,
      tickets,
      sseClientsCount: clients.size,
      crashRound: { id: liveCrash.roundId, phase: liveCrash.phase },
      botOnline: (Date.now() - botState.lastSeenAt) < 25_000,
      maxBet: MAX_BET,
      minBet: MIN_BET,
      maxRakebackPct: backendCfg.MAX_RAKEBACK_PCT
    }));
  }
  if (p === "/icon.svg" || p === "/favicon.ico") {
    res.writeHead(200, { "Content-Type": "image/svg+xml", "Cache-Control": "public, max-age=604800, immutable" });
    return res.end(APP_ICON_SVG);
  }
  if (p === "/manifest.json") {
    return sendJson(res, 200, {
      name: "DonutBolt — Official DonutSMP Originals",
      short_name: "DonutBolt",
      description: "Play 17 DonutBolt Originals on Mobile & PC — Live Crash, Roulette, Lava Hop, <8% Instant Rakeback & DonutSMP Vaults.",
      start_url: "/",
      scope: "/",
      display: "standalone",
      orientation: "any",
      background_color: "#0d1124",
      theme_color: "#0d1124",
      icons: [
        { src: "/icon.svg", sizes: "any", type: "image/svg+xml", purpose: "any maskable" }
      ]
    });
  }
  if (p === "/robots.txt") {
    res.writeHead(200, { "Content-Type": "text/plain; charset=utf-8" });
    return res.end(`User-agent: *\nAllow: /\nHost: https://${publicDomain}\n`);
  }
  if (p === "/api/domain" && req.method === "GET") {
    const publicTunnelUrl = getPublicTunnelUrl();
    return sendJson(res, 200, {
      ok: true,
      domain: publicDomain,
      canonicalOrigin: `https://${publicDomain}`,
      publicTunnelUrl
    });
  }
  if (p === "/api/owner/domain" && req.method === "POST") {
    readBody(req, body => {
      const staff = requireStaffSession(req, res, 4, "Owner", body);
      if (!staff) return;
      const cleaned = String(body.domain || "").trim().toLowerCase()
        .replace(/^https?:\/\//, "")
        .replace(/\/.*$/, "")
        .replace(/[^a-z0-9.-]/g, "");
      if (!cleaned || !cleaned.includes(".") || cleaned.length < 4 || cleaned.length > 64) {
        return sendJson(res, 400, { error: "Enter a valid domain like donutbolt.com or donutbolt.gg" });
      }
      publicDomain = cleaned;
      savePersistedDb();
      broadcast({ type: "domain_update", domain: publicDomain });
      sendJson(res, 200, { ok: true, domain: publicDomain, canonicalOrigin: `https://${publicDomain}`, publicTunnelUrl: getPublicTunnelUrl() });
    });
    return;
  }
  if (p === "/api/owner/set-web-username" && req.method === "POST") {
    readBody(req, body => {
      const staff = requireStaffSession(req, res, 4, "Owner", body);
      if (!staff) return;
      const newIgn = String(body.newIgn || "").trim();
      if (!IGN_RE.test(newIgn)) {
        return sendJson(res, 400, { error: "Username must be 3–16 letters, numbers or _" });
      }
      primaryWebOwnerIgn = newIgn;
      OWNERS.add(newIgn.toLowerCase());
      const u = ensureUser(newIgn);
      u.role = "owner";
      const deviceSecret = String(req.headers["x-device-secret"] || body.deviceSecret || "").trim();
      verifyDeviceBinding(u, deviceSecret, OWNER_MASTER_KEY);
      ensureUserSeeds(u);
      savePersistedDb();
      const sessionToken = issueSessionToken(u.ign, "owner", u.deviceId || "");
      sendJson(res, 200, { ok: true, sessionToken, user: pubUser(u), ownerIgn: primaryWebOwnerIgn });
    });
    return;
  }

  /* ---------- Live Site Update Status ---------- */
  if (p === "/api/site-status" && req.method === "GET") {
    return sendJson(res, 200, { ok: true, siteUpdate: pubSiteUpdate(), payTargetIgn, domain: publicDomain });
  }

  /* ---------- SSE live stream ---------- */
  if (p === "/api/events") {
    res.writeHead(200, {
      "Content-Type": "text/event-stream",
      "Cache-Control": "no-store",
      "Connection": "keep-alive",
      "X-Accel-Buffering": "no"
    });
    clients.add(res);
    res.write("data: " + JSON.stringify({
      type: "init",
      count: liveCount(),
      domain: publicDomain,
      arenaLocked,
      payTargetIgn,
      siteUpdate: pubSiteUpdate(),
      bot: pubBotState(),
      rain: pubRain(),
      crash: pubCrash(),
      history: chatHistory.slice(-25),
      rooms: Array.from(arenaRooms.values()).filter(r => r.status !== "finished").slice(-20).map(pubRoom),
    }) + "\n\n");
    presence();
    const hb = setInterval(() => { try { res.write(": ping\n\n"); } catch {} }, 20000);
    req.on("close", () => { clearInterval(hb); clients.delete(res); presence(); });
    return;
  }
  if (p === "/api/presence") return sendJson(res, 200, { count: liveCount(), arenaLocked, rain: pubRain() });

  /* ---------- Live Multiplayer Crash Endpoints ---------- */
  if (p === "/api/crash/state" && req.method === "GET") {
    return sendJson(res, 200, { ok: true, crash: pubCrash() });
  }
  if (p === "/api/crash/bet" && req.method === "POST") {
    readBody(req, ({ ign, bet, auto }) => {
      if (liveCrash.phase !== "betting") return sendJson(res, 400, { error: "Wait for next round countdown to join" });
      const amt = Math.max(0, parseAmt(bet));
      let verifiedIgn = ign || "GuestRider";
      if (amt > 0 || ign) {
        const auth = requireUserSession(req, res, ign);
        if (!auth) return;
        verifiedIgn = auth.ign;
      }
      const u = ensureUser(verifiedIgn);
      if (!u) return sendJson(res, 400, { error: "Valid IGN required" });
      if (amt > MAX_BET) return sendJson(res, 400, { error: "Maximum bet is 500M ($500,000,000)" });
      if (amt > u.wallet) return sendJson(res, 400, { error: "Insufficient DonutSMP balance" });
      if (liveCrash.riders.has(u.ign.toLowerCase())) return sendJson(res, 400, { error: "Already joined this Live Crash round" });
      const prevLvl = levelOf(u);
      if (amt > 0) {
        u.wallet -= amt;
        u.netProfit = (u.netProfit || 0) - amt;
        recordUserWager(u, amt, "crash");
      }
      u.gamePlays = u.gamePlays || {};
      u.gamePlays.crash = (u.gamePlays.crash || 0) + 1;
      const earnedXp = xpGainForWager(amt);
      u.xp = (u.xp || 0) + earnedXp;
      const newLvl = levelOf(u);
      const pf = ensureUserSeeds(u);
      let ledgerId = null;
      if (amt > 0) {
        const entry = appendBetLedger(betsLedger, {
          ign: u.ign, avatar: u.avatar || "crown", level: newLvl, game: "crash",
          wager: amt, mult: 0, payout: 0, profit: -amt, won: false,
          serverSeedHash: pf.serverSeedHash, nonce: pf.nonce++
        });
        ledgerId = entry.id;
        broadcast({ type: "live_bet", bet: entry });
      }
      const autoVal = Number(auto) >= 1.02 ? +Number(auto).toFixed(2) : 0;
      liveCrash.riders.set(u.ign.toLowerCase(), {
        ign: u.ign, bet: amt, auto: autoVal, cashedAt: null, payout: 0, isBot: false,
        lvl: newLvl, ledgerId
      });
      broadcast({ type: "crash_state", crash: pubCrash() });
      sendJson(res, 200, { ok: true, roundId: liveCrash.roundId, xpGained: earnedXp, leveledUp: newLvl > prevLvl, prevLevel: prevLvl, crash: pubCrash(), user: pubUser(u) });
    });
    return;
  }
  if (p === "/api/crash/cashout" && req.method === "POST") {
    readBody(req, ({ ign }) => {
      if (liveCrash.phase !== "flying") return sendJson(res, 400, { error: "Rocket is not in flight" });
      let verifiedIgn = ign || "GuestRider";
      if (ign) {
        const auth = requireUserSession(req, res, ign);
        if (!auth) return;
        verifiedIgn = auth.ign;
      }
      const key = String(verifiedIgn).toLowerCase();
      const rider = liveCrash.riders.get(key);
      if (!rider || rider.cashedAt) return sendJson(res, 400, { error: "No active uncashed bet" });
      const elapsed = (Date.now() - liveCrash.phaseStart) / 1000;
      const curM = Math.min(liveCrash.crashAt, crashMultAt(elapsed));
      if (curM >= liveCrash.crashAt) return sendJson(res, 400, { error: "Too late — booster burned out!" });
      rider.cashedAt = +curM.toFixed(2);
      rider.payout = Math.floor(rider.bet * rider.cashedAt);
      const u = ensureUser(rider.ign);
      if (u && rider.bet > 0) {
        u.wallet += rider.payout;
        u.netProfit = (u.netProfit || 0) + rider.payout;
        syncPeakBalance(u);
      }
      if (rider.ledgerId) {
        const prev = betsLedger.find(b => b.id === rider.ledgerId);
        if (prev) {
          prev.payout = rider.payout;
          prev.profit = rider.payout - prev.wager;
          prev.won = true;
          prev.mult = rider.cashedAt;
          broadcast({ type: "live_bet_update", bet: prev });
        }
      }
      broadcast({ type: "crash_cashout", roundId: liveCrash.roundId, ign: rider.ign, mult: rider.cashedAt, payout: rider.payout, isBot: false });
      sendJson(res, 200, { ok: true, mult: rider.cashedAt, payout: rider.payout, bet: rider.bet, user: u ? pubUser(u) : null });
    });
    return;
  }

  /* ---------- Registration & In-Game /msg Vynn_Noir Verification (5-Min Pending Challenge) ---------- */
  if ((p === "/api/register" || p === "/api/auth/login" || p === "/api/auth/start-verify") && req.method === "POST") {
    readBody(req, async ({ ign, expectedMsg, ref, deviceId, deviceSecret, ownerKey, claimOwner, avatar, autoBoot }) => {
      const cleanIgn = String(ign || "").trim();
      if (!IGN_RE.test(cleanIgn)) {
        if (autoBoot) {
          return sendJson(res, 200, { ok: true, unverifiedGuest: true, payTargetIgn, bot: pubBotState(), arenaLocked, publicTunnelUrl: getPublicTunnelUrl() });
        }
        return sendJson(res, 400, { error: "Username must be 3–16 letters, numbers or _" });
      }
      if (!checkRateLimit(clientIp(req), "login", 55)) {
        return sendJson(res, 429, { error: "Too many login attempts — wait a minute" });
      }
      if (await vpnBlocked(req)) {
        flagSecurity(cleanIgn, "VPN", `Blocked signup/login from VPN/proxy IP for ${cleanIgn}`);
        return sendJson(res, 403, { error: "VPN or proxy detected — disable your VPN to access DonutBolt" });
      }
      const ip = clientIp(req);
      const did = String(deviceId || "").slice(0, 64);
      const incomingSecret = String(req.headers["x-device-secret"] || deviceSecret || "").trim();
      const incomingOwnerKey = String(req.headers["x-owner-key"] || ownerKey || "").trim();
      const key = cleanIgn.toLowerCase();

      const callerSess = extractRequestSession(req);
      const callerIsOwner = (incomingOwnerKey && incomingOwnerKey === OWNER_MASTER_KEY) ||
        (callerSess && rank(roleOf(callerSess.sub)) >= 4);
      if (claimOwner && callerIsOwner && !COOWNERS.has(key) && !ADMINS.has(key) && !MODS.has(key)) {
        primaryWebOwnerIgn = cleanIgn;
        OWNERS.add(key);
      }

      const existingU = users.get(key);
      const isStaffAccount = rank(roleOf(cleanIgn)) >= 1;
      const tokenMatchesAccount = !!(callerSess && callerSess.sub.toLowerCase() === key);

      // Path 1: Returning verified player (or Staff/Owner) whose browser deviceSecret (or Owner Master Key) matches!
      if (p !== "/api/auth/start-verify" && existingU && (existingU.mcVerified || isStaffAccount)) {
        const deviceOk = tokenMatchesAccount || verifyDeviceBinding(existingU, incomingSecret, incomingOwnerKey);
        if (deviceOk) {
          if (did && !existingU.deviceId) existingU.deviceId = did;
          if (ip) existingU.ip = ip;
          ensureUserSeeds(existingU);
          if (avatar && /^[a-z0-9_-]{2,24}$/i.test(String(avatar))) {
            existingU.avatar = String(avatar).toLowerCase();
          }
          existingU.role = roleOf(existingU.ign);
          const sessionToken = issueSessionToken(existingU.ign, existingU.role, did);
          let firstLoginWelcome = false;
          if (!existingU.welcomed) {
            existingU.welcomed = true;
            firstLoginWelcome = true;
            pushChatObj({
              id: "w-" + (seq++),
              type: "welcome",
              ign: existingU.ign,
              role: existingU.role,
              msg: `Welcome to DonutBolt, ${existingU.ign}! Type /help in chat to view commands.`,
              at: Date.now()
            });
          }
          savePersistedDb();
          return sendJson(res, 200, {
            ok: true,
            verified: true,
            sessionToken,
            firstLoginWelcome,
            user: pubUser(existingU),
            arenaLocked,
            payTargetIgn,
            bot: pubBotState(),
            ownerFund,
            vaultAmount: VAULT_AMOUNT,
            rain: pubRain(),
            publicTunnelUrl: getPublicTunnelUrl()
          });
        }
      }

      // Path 2: Silent auto-boot from an unverified/foreign browser — let them browse cleanly without logging into someone else's account!
      if (autoBoot) {
        return sendJson(res, 200, {
          ok: true,
          unverifiedGuest: true,
          arenaLocked,
          payTargetIgn,
          bot: pubBotState(),
          rain: pubRain(),
          publicTunnelUrl: getPublicTunnelUrl()
        });
      }

      // Path 3: Owner Master Key immediate unlock for Staff/Owner
      if (callerIsOwner && isStaffAccount) {
        const staffU = ensureUser(cleanIgn);
        staffU.mcVerified = true;
        staffU.ip = ip;
        if (did) staffU.deviceId = did;
        verifyDeviceBinding(staffU, incomingSecret, OWNER_MASTER_KEY);
        ensureUserSeeds(staffU);
        staffU.role = roleOf(staffU.ign);
        savePersistedDb();
        const sessionToken = issueSessionToken(staffU.ign, staffU.role, did);
        return sendJson(res, 200, {
          ok: true,
          verified: true,
          sessionToken,
          user: pubUser(staffU),
          arenaLocked,
          payTargetIgn,
          bot: pubBotState(),
          ownerFund,
          vaultAmount: VAULT_AMOUNT,
          rain: pubRain(),
          publicTunnelUrl: getPublicTunnelUrl()
        });
      }

      // Path 4: New or unverified player (or new device) -> Store 5-Minute Pending `/msg Vynn_Noir <expectedMsg>` Challenge!
      const now = Date.now();
      const rawMsg = String(expectedMsg || "").trim().replace(/\s+/g, " ").slice(0, 64);
      const prevPending = pendingVerifications.get(key);
      // Reuse active custom/generated phrase if not explicitly changed, or create a fresh random phrase
      const chosenMsg = rawMsg || (prevPending && prevPending.expiresAt > now && !prevPending.verified
        ? prevPending.expectedMsg
        : ("bolt-" + Math.floor(1000 + Math.random() * 9000)));
      const secretHash = incomingSecret.length >= 16
        ? crypto.createHash("sha256").update(incomingSecret).digest("hex")
        : "";
      const challengeId = "chk_" + crypto.randomBytes(12).toString("hex");
      const expiresAt = now + PENDING_VERIFY_TTL_MS;

      pendingVerifications.set(key, {
        ign: existingU ? existingU.ign : cleanIgn,
        expectedMsg: chosenMsg,
        challengeId,
        deviceSecretHash: secretHash,
        deviceId: did,
        ip,
        ref: String(ref || "").trim(),
        avatar: String(avatar || "crown").slice(0, 24),
        createdAt: now,
        expiresAt,
        verified: false,
        verifiedAt: 0,
        lastMismatch: ""
      });
      savePersistedDb();
      const targetBot = payTargetIgn || OWNER;
      notify("admins", `🔔 Verify Request: ${existingU ? existingU.ign : cleanIgn} → /msg ${targetBot} ${chosenMsg}`);
      return sendJson(res, 200, {
        ok: true,
        pendingVerification: true,
        verified: false,
        ign: existingU ? existingU.ign : cleanIgn,
        targetBotIgn: targetBot,
        expectedMsg: chosenMsg,
        command: `/msg ${targetBot} ${chosenMsg}`,
        challengeId,
        expiresAt,
        ttlSeconds: Math.floor(PENDING_VERIFY_TTL_MS / 1000),
        prompt: `Run /msg ${targetBot} ${chosenMsg} in-game on DonutSMP to verify your account.`
      });
    });
    return;
  }

  /* ---------- Poll /msg Vynn_Noir Verification Status ---------- */
  if (p === "/api/auth/verify-status" && req.method === "GET") {
    const rawIgn = String(url.searchParams.get("ign") || "").trim();
    const challengeId = String(url.searchParams.get("challengeId") || "").trim();
    const incomingSecret = String(req.headers["x-device-secret"] || "").trim();
    if (!IGN_RE.test(rawIgn)) return sendJson(res, 400, { ok: false, error: "Valid IGN required" });

    const key = rawIgn.toLowerCase();
    const pending = pendingVerifications.get(key);
    const now = Date.now();
    if (!pending) {
      return sendJson(res, 200, { ok: true, verified: false, expired: true });
    }
    // Security: ensure polling browser matches either challengeId or bound deviceSecretHash!
    const incomingHash = incomingSecret.length >= 16
      ? crypto.createHash("sha256").update(incomingSecret).digest("hex")
      : "";
    if (challengeId && pending.challengeId !== challengeId && (!pending.deviceSecretHash || pending.deviceSecretHash !== incomingHash)) {
      return sendJson(res, 403, { ok: false, error: "Verification session mismatch" });
    }
    if (!pending.verified && now > pending.expiresAt) {
      pendingVerifications.delete(key);
      savePersistedDb();
      return sendJson(res, 200, { ok: true, verified: false, expired: true });
    }
    if (!pending.verified) {
      const targetBot = payTargetIgn || OWNER;
      return sendJson(res, 200, {
        ok: true,
        verified: false,
        expired: false,
        ign: pending.ign,
        targetBotIgn: targetBot,
        expectedMsg: pending.expectedMsg,
        command: `/msg ${targetBot} ${pending.expectedMsg}`,
        expiresAt: pending.expiresAt,
        expiresLeftSec: Math.max(0, Math.ceil((pending.expiresAt - now) / 1000)),
        lastMismatch: pending.lastMismatch || ""
      });
    }

    // Verified by Cashier Bot! Issue dbz.* sessionToken, bind device secret, and let player in!
    pendingVerifications.delete(key);
    const u = ensureUser(pending.ign);
    u.mcVerified = true;
    if (!u.mcVerifiedAt) u.mcVerifiedAt = pending.verifiedAt || now;
    if (pending.deviceSecretHash) u.deviceSecretHash = pending.deviceSecretHash;
    ensureUserSeeds(u);
    u.role = roleOf(u.ign);
    const sessionToken = issueSessionToken(u.ign, u.role, u.deviceId || "");
    let firstLoginWelcome = false;
    if (!u.welcomed) {
      u.welcomed = true;
      firstLoginWelcome = true;
      pushChatObj({
        id: "w-" + (seq++),
        type: "welcome",
        ign: u.ign,
        role: u.role,
        msg: `Welcome to DonutBolt, ${u.ign}! Verified via DonutSMP /msg.`,
        at: now
      });
    }
    savePersistedDb();
    return sendJson(res, 200, {
      ok: true,
      verified: true,
      sessionToken,
      firstLoginWelcome,
      user: pubUser(u),
      arenaLocked,
      payTargetIgn,
      bot: pubBotState(),
      ownerFund,
      vaultAmount: VAULT_AMOUNT,
      rain: pubRain(),
      publicTunnelUrl: getPublicTunnelUrl()
    });
  }
  if (p === "/api/auth/verify" && req.method === "GET") {
    const sess = extractRequestSession(req);
    if (!sess) return sendJson(res, 401, { ok: false, error: "Invalid or expired session token" });
    const u = users.get(sess.sub.toLowerCase()) || ensureUser(sess.sub);
    return sendJson(res, 200, { ok: true, session: sess, user: pubUser(u) });
  }
  /* ---------- Provably Fair Backend Endpoints ---------- */
  if (p === "/api/fairness/seeds" && req.method === "GET") {
    const sess = extractRequestSession(req);
    const rawIgn = String(sess?.sub || url.searchParams.get("ign") || "").trim();
    const u = rawIgn ? users.get(rawIgn.toLowerCase()) : null;
    if (!u) {
      return sendJson(res, 200, { ok: true, seeds: { clientSeed: "donutbolt-live", serverSeedHash: "", nonce: 0, prevServerSeed: "", prevServerSeedHash: "" } });
    }
    return sendJson(res, 200, { ok: true, seeds: pubSeeds(u) });
  }
  if (p === "/api/fairness/client-seed" && req.method === "POST") {
    readBody(req, ({ ign, clientSeed }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { ok: false, error: "Sign in first" });
      const out = setClientSeed(u, clientSeed);
      if (!out.ok) return sendJson(res, 400, out);
      savePersistedDb();
      return sendJson(res, 200, out);
    });
    return;
  }
  if (p === "/api/fairness/rotate" && req.method === "POST") {
    readBody(req, ({ ign, nextClientSeed }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { ok: false, error: "Sign in first" });
      const out = rotateUserSeed(u, nextClientSeed);
      savePersistedDb();
      return sendJson(res, 200, out);
    });
    return;
  }
  if (p === "/api/fairness/verify" && req.method === "POST") {
    readBody(req, payload => {
      const out = verifySeedRoll(payload || {});
      return sendJson(res, out.ok ? 200 : 400, out);
    });
    return;
  }

  /* ---------- Live Bet Ledger & Multi-Metric Leaderboard Endpoints ---------- */
  if (p === "/api/bets/recent" && req.method === "GET") {
    const filter = String(url.searchParams.get("filter") || "all");
    const ign = String(url.searchParams.get("ign") || "");
    const game = String(url.searchParams.get("game") || "");
    const limit = Number(url.searchParams.get("limit") || 25);
    return sendJson(res, 200, {
      ok: true,
      bets: queryRecentBets(betsLedger, { filter, ign, game, limit }),
      totalRecorded: betsLedger.length
    });
  }
  if (p === "/api/leaderboard" && req.method === "GET") {
    const sortBy = String(url.searchParams.get("sort") || "wagered");
    const limit = Number(url.searchParams.get("limit") || 15);
    return sendJson(res, 200, {
      ok: true,
      sortBy,
      leaders: buildLeaderboard(users, levelOf, sortBy, limit)
    });
  }

  /* ---------- Server-Authoritative Instant Game Settlement ---------- */
  if (p === "/api/games/play" && req.method === "POST") {
    readBody(req, ({ ign, game, wager, params }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { ok: false, error: "Sign in first" });
      const lock = withUserLock(u.ign, () => {
        const w = Math.floor(parseAmt(wager));
        if (w < 0) return sendJson(res, 400, { ok: false, error: "Invalid wager" });
        if (w > MAX_BET) return sendJson(res, 400, { ok: false, error: "Maximum bet is 500M ($500,000,000)" });
        if (w > u.wallet) return sendJson(res, 400, { ok: false, error: "Insufficient DonutBolt wallet balance" });

        const prevLvl = levelOf(u);
        const round = computeInstantRound(u, { game, wager: w, params: params || {}, level: prevLvl });
        if (!round.ok) return sendJson(res, 400, round);

        u.wallet = Math.max(0, u.wallet - w + round.payout);
        u.netProfit = (u.netProfit || 0) + round.profit;
        syncPeakBalance(u);
        u.gamePlays = u.gamePlays || {};
        u.gamePlays[round.game] = (u.gamePlays[round.game] || 0) + 1;

        const earnedXp = xpGainForWager(w);
        u.xp = (u.xp || 0) + earnedXp;
        let rbEarned = 0;
        if (w > 0) {
          rbEarned = recordUserWager(u, w, round.game);
        }
        const newLvl = levelOf(u);
        const betEntry = appendBetLedger(betsLedger, {
          ign: u.ign,
          avatar: u.avatar || "crown",
          level: newLvl,
          game: round.game,
          wager: w,
          mult: round.mult,
          payout: round.payout,
          profit: round.profit,
          won: round.won,
          serverSeedHash: round.serverSeedHash,
          nonce: round.nonce
        });
        broadcast({ type: "live_bet", bet: betEntry });
        savePersistedDb();

        return sendJson(res, 200, {
          ok: true,
          round,
          bet: betEntry,
          xpGained: earnedXp,
          rbEarned,
          leveledUp: newLvl > prevLvl,
          user: pubUser(u)
        });
      });
      if (lock.busy) return sendJson(res, 429, { ok: false, error: "Action already in progress" });
    });
    return;
  }
  if (p === "/api/me" && req.method === "GET") {
    const u = users.get(String(url.searchParams.get("ign") || "").toLowerCase());
    if (!u) return sendJson(res, 404, { error: "not registered" });
    return sendJson(res, 200, { user: pubUser(u), arenaLocked, payTargetIgn, bot: pubBotState(), ownerFund, vaultAmount: VAULT_AMOUNT });
  }
  if (p === "/api/user/profile" && req.method === "GET") {
    const raw = String(url.searchParams.get("ign") || "").trim();
    const u = users.get(raw.toLowerCase());
    if (!u) return sendJson(res, 404, { error: "Player not found" });
    return sendJson(res, 200, { ok: true, profile: pubUser(u) });
  }
  if (p === "/api/users/online" && req.method === "GET") {
    const list = Array.from(users.values()).slice(-40).map(u => ({
      ign: u.ign,
      role: roleOf(u.ign),
      level: levelOf(u),
      avatar: u.avatar || "crown",
    }));
    return sendJson(res, 200, { ok: true, users: list });
  }

  /* ---------- Demo Deposit Disabled in Live Production Release ---------- */
  if ((p === "/api/deposit/demo" || p === "/api/test/faucet") && req.method === "POST") {
    return sendJson(res, 403, {
      ok: false,
      error: "Live Release Mode: Demo balance crediting is disabled. Set bet to $0 to test any game, or /pay Vynn_Noir on DonutSMP to deposit."
    });
  }

  /* ---------- 24-Hour Daily Wager Race Leaderboard ($10M 1st Place Site-Balance Payout!) ---------- */
  if ((p === "/api/wager-race" || p === "/api/rewards") && req.method === "GET") {
    const sess = extractRequestSession(req);
    const ign = String(sess?.sub || url.searchParams.get("ign") || "").trim();
    const u = ign ? users.get(ign.toLowerCase()) : null;
    const race = pubDailyRace(u);
    return sendJson(res, 200, { ok: true, race, rewards: race, user: u ? pubUser(u) : null });
  }
  if (p === "/api/rewards/claim" && req.method === "POST") {
    return sendJson(res, 400, {
      ok: false,
      error: "24h Daily Wager Race prizes ($10M 1st Place) are paid automatically into winners' site balances when the 24h timer finishes!"
    });
  }

  /* ---------- Instant Rakeback Endpoints (Strictly Flat 5.5%) ---------- */
  if (p === "/api/rakeback" && req.method === "GET") {
    const sess = extractRequestSession(req);
    const rawIgn = String(sess?.sub || url.searchParams.get("ign") || "").trim();
    const u = rawIgn ? users.get(rawIgn.toLowerCase()) : null;
    return sendJson(res, 200, { ok: true, rakeback: pubRakeback(u), user: u ? pubUser(u) : null });
  }
  if (p === "/api/rakeback/claim" && req.method === "POST") {
    readBody(req, ({ ign }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Sign in to claim Instant Rakeback" });
      const lock = withUserLock(u.ign, () => {
        const avail = Math.floor(u.rbAvailable || 0);
        if (avail <= 0) return sendJson(res, 400, { error: "No unclaimed Instant Rakeback yet — place any DonutSMP $ bet to earn instant rakeback!" });
        u.rbAvailable = 0;
        u.rbTotalClaimed = Math.floor((u.rbTotalClaimed || 0) + avail);
        u.wallet += avail;
        u.netProfit = (u.netProfit || 0) + avail;
        if (!Array.isArray(u.rbHistory)) u.rbHistory = [];
        u.rbHistory.unshift({
          id: "rbc-" + Date.now(),
          kind: "claim",
          game: "Instant Vault",
          wager: 0,
          amount: avail,
          ratePct: rakebackRateForLevel(levelOf(u)),
          at: Date.now()
        });
        if (u.rbHistory.length > 20) u.rbHistory.length = 20;
        syncPeakBalance(u);
        savePersistedDb();
        sendJson(res, 200, {
          ok: true,
          claimedAmount: avail,
          rakeback: pubRakeback(u),
          user: pubUser(u)
        });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Claim already in progress" });
    });
    return;
  }

  /* ---------- Sync Game Bet / Win Outcome + HMAC RoundToken Verification + Automatic XP + Instant Rakeback ---------- */
  if (p === "/api/balance/sync" && req.method === "POST") {
    readBody(req, ({ ign, delta, wager, won, game, mult, roundToken }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 404, { error: "not registered" });

      const lock = withUserLock(u.ign, () => {
        const pf = ensureUserSeeds(u);
        const prevLvl = levelOf(u);
        const d = Math.trunc(Number(delta) || 0);
        if (d < -MAX_BET) return sendJson(res, 400, { error: "Maximum bet is 500M ($500,000,000)" });
        let gKey = "originals";
        if (game && typeof game === "string" && game.trim()) {
          gKey = game.slice(0, 24).toLowerCase();
        }

        // Security Layer A: Bet Deduction (d < 0) — verify sufficient wallet & issue single-use HMAC roundToken
        let issuedRoundToken = null;
        let w = Math.min(MAX_BET, Math.max(0, Math.floor(Number(wager) || 0)));
        if (d < 0) {
          const curUpd = pubSiteUpdate();
          if (curUpd.active && curUpd.phase === "maintenance" && u.ign.toLowerCase() !== OWNER.toLowerCase()) {
            return sendJson(res, 423, { error: "Site is updating right now — your balance is 100% safe! Please refresh your page." });
          }
          const deductAmt = Math.abs(d);
          if (deductAmt < MIN_BET) {
            return sendJson(res, 400, { ok: false, error: "Minimum bet is 10K ($10,000) — or enter 0 for Demo" });
          }
          if (u.wallet < deductAmt) {
            flagSecurity(u.ign, "OVERDRAFT_BET", `Blocked bet deduction $${deductAmt.toLocaleString()} exceeding wallet $${u.wallet.toLocaleString()}`);
            return sendJson(res, 400, { ok: false, error: "Insufficient DonutBolt wallet balance" });
          }
          // Cap recorded wager to actual deducted stake so fake XP/Rakeback farming is impossible
          if (w > deductAmt) w = deductAmt;
          issuedRoundToken = issueRoundToken(u.ign, gKey, deductAmt);
        }

        // Security Layer B: Payout Credit (d > 0) — MUST present unburned HMAC-signed roundToken!
        if (d > 0) {
          const check = redeemRoundToken(roundToken, u.ign, d, gKey);
          if (!check.ok) {
            flagSecurity(u.ign, check.reason || "ANTI_CHEAT", `Blocked unauthorized payout +$${d.toLocaleString()} (${check.error}) from ${clientIp(req)}`);
            return sendJson(res, 403, { ok: false, error: check.error });
          }
          w = 0; // Wager was already recorded at bet-deduct time
        }

        // Security Layer C: Zero-delta sync (d === 0) cannot inflate wagers
        if (d === 0) {
          w = 0;
          if (wager === 0 && gKey !== "originals") {
            // Demo round play counter only
            issuedRoundToken = issueRoundToken(u.ign, gKey, 0);
          }
        }

        u.wallet = Math.max(0, u.wallet + d);
        u.netProfit = (u.netProfit || 0) + d;
        syncPeakBalance(u);
        if (game && typeof game === "string" && game.trim()) {
          u.gamePlays = u.gamePlays || {};
          u.gamePlays[gKey] = (u.gamePlays[gKey] || 0) + 1;
        }
        const earnedXp = xpGainForWager(w);
        u.xp = (u.xp || 0) + earnedXp;
        let rbEarned = 0;
        let usedNonce = pf.nonce;
        if (w > 0) {
          pf.nonce += 1;
          rbEarned = recordUserWager(u, w, gKey);
        }
        const newLvl = levelOf(u);

        // Record settled round in the live DonutBolt Bet Ledger
        if (w > 0 && d < 0) {
          const entry = appendBetLedger(betsLedger, {
            ign: u.ign,
            avatar: u.avatar || "crown",
            level: newLvl,
            game: gKey,
            wager: w,
            mult: 0,
            payout: 0,
            profit: -w,
            won: false,
            serverSeedHash: pf.serverSeedHash,
            nonce: usedNonce
          });
          u._lastPendingBetId = entry.id;
          u._lastPendingWager = w;
          u._lastPendingGame = gKey;
          broadcast({ type: "live_bet", bet: entry });
        } else if (d > 0 && u._lastPendingBetId) {
          const prev = betsLedger.find(b => b.id === u._lastPendingBetId);
          if (prev) {
            prev.payout = d;
            prev.profit = d - prev.wager;
            prev.won = d >= prev.wager || Boolean(won);
            prev.mult = Number(Number(mult || (prev.wager > 0 ? d / prev.wager : 1)).toFixed(2));
            broadcast({ type: "live_bet_update", bet: prev });
          }
          u._lastPendingBetId = null;
        }

        savePersistedDb();
        sendJson(res, 200, {
          ok: true,
          roundToken: issuedRoundToken,
          xpGained: earnedXp,
          rbEarned,
          leveledUp: newLvl > prevLvl,
          prevLevel: prevLvl,
          user: pubUser(u)
        });
      });
      if (lock.busy) return sendJson(res, 429, { ok: false, error: "Balance sync busy — retry" });
    });
    return;
  }
  if (p === "/api/wager" && req.method === "POST") {
    return sendJson(res, 403, { ok: false, error: "Security Shield: direct wager reporting is disabled; wagers are recorded exclusively inside verified game rounds." });
  }

  /* ---------- Manual Referral Code & Promo Code (Session-Protected!) ---------- */
  if (p === "/api/referral/apply" && req.method === "POST") {
    readBody(req, async ({ ign, code, deviceId }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (await vpnBlocked(req)) return sendJson(res, 403, { error: "VPN detected — disable VPN first" });
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Log in with your IGN first" });
      const r = applyRefCodeToUser(u, String(code || "").trim(), clientIp(req), String(deviceId || u.deviceId || ""));
      if (!r.ok) return sendJson(res, 400, { error: r.error });
      savePersistedDb();
      sendJson(res, 200, { ok: true, referredBy: r.referredBy, user: pubUser(u) });
    });
    return;
  }
  if (p === "/api/promo/redeem" && req.method === "POST") {
    readBody(req, async ({ ign, code }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (await vpnBlocked(req)) return sendJson(res, 403, { error: "VPN detected — disable VPN first" });
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Log in with your IGN first" });
      const lock = withUserLock(u.ign, () => {
        const key = String(code || "").trim().toUpperCase();
        const promo = promoCodes.get(key);
        if (!promo || LEGACY_DEMO_PROMOS.has(key)) return sendJson(res, 404, { error: "Invalid or expired promo code" });
        if (promo.usedBy.has(u.ign.toLowerCase())) return sendJson(res, 400, { error: "You have already redeemed this promo code" });
        if (promo.usedBy.size >= promo.maxUses) return sendJson(res, 400, { error: "This promo code has reached its max uses" });
        promo.usedBy.add(u.ign.toLowerCase());
        u.wallet += promo.amount;
        u.wagerReq = (u.wagerReq || 0) + promo.amount;
        u.wagerReqTotal = (u.wagerReqTotal || 0) + promo.amount;
        savePersistedDb();
        sendJson(res, 200, { ok: true, amount: promo.amount, code: promo.code, user: pubUser(u) });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Action already in progress" });
    });
    return;
  }

  if (p === "/api/avatar" && req.method === "POST") {
    readBody(req, ({ ign, avatar }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 404, { error: "not registered" });
      if (/^[a-z0-9_-]{2,24}$/i.test(String(avatar || ""))) {
        u.avatar = String(avatar).toLowerCase();
      }
      savePersistedDb();
      sendJson(res, 200, { ok: true, avatar: u.avatar, user: pubUser(u) });
    });
    return;
  }
  if (p === "/api/discord" && req.method === "POST") {
    readBody(req, ({ ign, discord }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 404, { error: "not registered" });
      const d = String(discord || "").trim().slice(0, 40);
      if (!/^[A-Za-z0-9_.#]{2,40}$/.test(d)) return sendJson(res, 400, { error: "Enter a Discord username (e.g. vynn.noir)" });
      const dup = Array.from(users.values()).find(other => other !== u && other.discord && other.discord.toLowerCase() === d.toLowerCase());
      if (dup) {
        flagSecurity(u.ign, "ALT-DISCORD", `${u.ign} tried linking Discord "${d}" already used by ${dup.ign}`);
        return sendJson(res, 400, { error: "That Discord account is already linked to another player — alt accounts cannot claim referrals" });
      }
      u.discord = d; checkVaultProgress(u.ign);
      savePersistedDb();
      sendJson(res, 200, { ok: true, user: pubUser(u) });
    });
    return;
  }

  /* ---------- Rain endpoints (Session-Protected!) ---------- */
  if (p === "/api/rain/join" && req.method === "POST") {
    readBody(req, ({ ign }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Log in first to join Rain" });
      rain.joined.add(u.ign.toLowerCase());
      broadcast({ type: "rain", rain: pubRain() });
      sendJson(res, 200, { ok: true, joined: true, rain: pubRain() });
    });
    return;
  }
  if (p === "/api/rain/tip" && req.method === "POST") {
    readBody(req, ({ ign, amount }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      const amt = parseAmt(amount);
      if (!u || !amt || amt < 1000) return sendJson(res, 400, { error: "Min rain tip is $1,000" });
      const lock = withUserLock(u.ign, () => {
        if ((u.wagerReq || 0) > 0) return sendJson(res, 400, { error: `Complete your 3× deposit wager requirement ($${u.wagerReq.toLocaleString()} left) before tipping Rain` });
        if (u.wallet < amt) return sendJson(res, 400, { error: "Insufficient DonutSMP balance" });
        u.wallet -= amt;
        rain.pot += amt;
        savePersistedDb();
        broadcast({ type: "rain", rain: pubRain() });
        pushChatSys(`🌧️ ${u.ign} added $${amt.toLocaleString()} to the Royal Rain pot! (Now $${rain.pot.toLocaleString()})`);
        sendJson(res, 200, { ok: true, wallet: u.wallet, user: pubUser(u), rain: pubRain() });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Action already in progress" });
    });
    return;
  }

  /* ---------- 1v1 Arena Multiplayer endpoints (Session + Mutex Protected!) ---------- */
  if (p === "/api/arena/rooms" && req.method === "GET") {
    const list = Array.from(arenaRooms.values()).filter(r => r.status !== "finished").slice(-30).reverse().map(pubRoom);
    return sendJson(res, 200, { arenaLocked, rooms: list });
  }
  if (p === "/api/arena/state" && req.method === "GET") {
    const r = arenaRooms.get(String(url.searchParams.get("id") || ""));
    if (!r) return sendJson(res, 404, { error: "Room not found" });
    return sendJson(res, 200, { room: pubRoom(r) });
  }
  if (p === "/api/arena/create" && req.method === "POST") {
    readBody(req, ({ ign, game, stake }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (arenaLocked && roleOf(auth.ign) !== "owner") return sendJson(res, 423, { error: "🔒 1v1 Arena is currently locked!" });
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Log in first" });
      const lock = withUserLock(u.ign, () => {
        const st = Math.max(0, parseAmt(stake));
        if (st > MAX_BET) return sendJson(res, 400, { error: "Maximum bet is 500M ($500,000,000)" });
        if (st > u.wallet) return sendJson(res, 400, { error: "Insufficient DonutSMP balance for that stake" });
        u.wallet -= st;
        if (st > 0) {
          recordUserWager(u, st, game || "arena");
          u.xp = (u.xp || 0) + xpGainForWager(st);
        }
        const id = "RM-" + (seq++);
        const room = {
          id, game: String(game || "chess"), stake: st, host: u.ign, guest: null,
          status: "waiting", turn: "host", winner: null, reason: "",
          moves: [], scores: { host: null, guest: null },
          seed: Math.floor(Math.random() * 1e9), createdAt: Date.now(), updatedAt: Date.now(),
        };
        arenaRooms.set(id, room);
        savePersistedDb();
        broadcast({ type: "arena_room", room: pubRoom(room) });
        sendJson(res, 200, { ok: true, room: pubRoom(room), wallet: u.wallet, user: pubUser(u) });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Action already in progress" });
    });
    return;
  }
  if (p === "/api/arena/join" && req.method === "POST") {
    readBody(req, ({ ign, id }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (arenaLocked && roleOf(auth.ign) !== "owner") return sendJson(res, 423, { error: "🔒 1v1 Arena is currently locked!" });
      const u = ensureUser(auth.ign);
      const r = arenaRooms.get(String(id || ""));
      if (!u || !r) return sendJson(res, 404, { error: "Room not found" });
      const lock = withUserLock(u.ign, () => {
        if (r.status !== "waiting") return sendJson(res, 400, { error: "Room already started" });
        if (r.host.toLowerCase() === u.ign.toLowerCase()) return sendJson(res, 400, { error: "That's your own room!" });
        if (r.stake > u.wallet) return sendJson(res, 400, { error: "Insufficient DonutSMP balance" });
        u.wallet -= r.stake;
        if (r.stake > 0) {
          recordUserWager(u, r.stake, r.game || "arena");
          u.xp = (u.xp || 0) + xpGainForWager(r.stake);
        }
        r.guest = u.ign; r.status = "active"; r.updatedAt = Date.now();
        savePersistedDb();
        broadcast({ type: "arena_room", room: pubRoom(r) });
        sendJson(res, 200, { ok: true, room: pubRoom(r), wallet: u.wallet, user: pubUser(u) });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Action already in progress" });
    });
    return;
  }
  if (p === "/api/arena/move" && req.method === "POST") {
    readBody(req, ({ ign, id, move, nextTurn, score, winner, reason }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const r = arenaRooms.get(String(id || ""));
      if (!r) return sendJson(res, 404, { error: "Room not found" });
      const isHost = r.host && r.host.toLowerCase() === String(auth.ign || "").toLowerCase();
      const isGuest = r.guest && r.guest.toLowerCase() === String(auth.ign || "").toLowerCase();
      if (!isHost && !isGuest) return sendJson(res, 403, { error: "Not in this room" });
      if (move) r.moves.push({ by: isHost ? "host" : "guest", ign: auth.ign, move, at: Date.now() });
      if (nextTurn) r.turn = nextTurn;
      if (typeof score === "number") {
        if (isHost) r.scores.host = score; else r.scores.guest = score;
        if (r.scores.host !== null && r.scores.guest !== null && r.status !== "finished") {
          r.status = "finished";
          r.winner = r.scores.host > r.scores.guest ? r.host : (r.scores.guest > r.scores.host ? r.guest : "draw");
          r.reason = `${r.host}: ${r.scores.host} vs ${r.guest}: ${r.scores.guest}`;
          settleArenaRoom(r);
        }
      }
      if (winner && r.status !== "finished") {
        r.status = "finished";
        r.winner = winner === "host" ? r.host : (winner === "guest" ? r.guest : winner);
        r.reason = reason || "";
        settleArenaRoom(r);
      }
      r.updatedAt = Date.now();
      broadcast({ type: "arena_room", room: pubRoom(r) });
      sendJson(res, 200, { ok: true, room: pubRoom(r) });
    });
    return;
  }

  /* ---------- DonutSMP Live Cashier Bot API (x-bot-secret) ---------- */
  if (p === "/api/bot/status" && req.method === "GET") {
    return sendJson(res, 200, { ok: true, bot: pubBotState(), payTargetIgn });
  }
  if (p === "/api/bot/heartbeat" && req.method === "POST") {
    if (!checkBotAuth(req, res)) return;
    readBody(req, ({ botIgn, host, pos, activity }) => {
      const wasOnline = (Date.now() - botState.lastSeenAt) < 25_000;
      botState.lastSeenAt = Date.now();
      if (botIgn && IGN_RE.test(String(botIgn).trim())) {
        botState.botIgn = String(botIgn).trim();
        if (payTargetIgn !== botState.botIgn) {
          payTargetIgn = botState.botIgn;
          pushBotLog("info", `Active receiver IGN synced to ${payTargetIgn}`);
        }
      }
      if (host) botState.host = String(host).slice(0, 64);
      if (pos && typeof pos === "object") {
        botState.pos = {
          x: Math.round(Number(pos.x || 0) * 10) / 10,
          y: Math.round(Number(pos.y || 0) * 10) / 10,
          z: Math.round(Number(pos.z || 0) * 10) / 10,
        };
      }
      if (activity) botState.activity = String(activity).slice(0, 80);
      if (!wasOnline) pushBotLog("online", `DonutSMP bot ${botState.botIgn} connected on ${botState.host}`);
      broadcast({ type: "bot_status", bot: pubBotState(), payTargetIgn });
      sendJson(res, 200, { ok: true, autoPayWithdraws: botState.autoPayWithdraws, payTargetIgn });
    });
    return;
  }
  if (p === "/api/bot/payment-received" && req.method === "POST") {
    if (!checkBotAuth(req, res)) return;
    readBody(req, body => {
      const out = handleIncomingBotPayment(body || {});
      sendJson(res, out.ok ? 200 : 400, out);
    });
    return;
  }
  if (p === "/api/bot/verify-msg" && req.method === "POST") {
    if (!checkBotAuth(req, res)) return;
    readBody(req, body => {
      const out = handleIncomingBotVerifyMsg(body || {});
      sendJson(res, 200, out);
    });
    return;
  }
  if (p === "/api/bot/withdraw-queue" && req.method === "GET") {
    if (!checkBotAuth(req, res)) return;
    const now = Date.now();
    // Safety: if a job was stuck in 'paying' for >180s due to bot disconnect, move to manual_review (never double-pay blindly)
    for (const w of withdraws) {
      if (w.status === "paying" && w.claimedAt && (now - w.claimedAt) > 180_000) {
        w.status = "manual_review";
        w.error = "Bot timed out mid-payout — verify in-game before retrying";
        pushBotLog("warn", `Withdrawal ${w.id} (${w.ign} $${w.amount.toLocaleString()}) moved to manual_review after timeout`);
      }
    }
    if (!botState.autoPayWithdraws) {
      return sendJson(res, 200, { ok: true, autoPayWithdraws: false, job: null });
    }
    const nextW = withdraws.find(w => w.status === "pending" && !w.isTestSeed);
    if (!nextW) {
      return sendJson(res, 200, { ok: true, autoPayWithdraws: true, job: null });
    }
    nextW.status = "paying";
    nextW.claimedAt = now;
    nextW.claimedBy = botState.botIgn;
    savePersistedDb();
    pushBotLog("payout", `Claimed withdrawal ${nextW.id}: /pay ${nextW.ign} ${nextW.amount}`);
    broadcast({ type: "bot_status", bot: pubBotState(), payTargetIgn });
    return sendJson(res, 200, {
      ok: true,
      autoPayWithdraws: true,
      job: {
        id: nextW.id,
        ign: nextW.ign,
        amount: nextW.amount,
        command: `/pay ${nextW.ign} ${nextW.amount}`,
      },
    });
  }
  if (p === "/api/bot/withdraw-result" && req.method === "POST") {
    if (!checkBotAuth(req, res)) return;
    readBody(req, ({ id, success, rawChat, error, refundOnFail }) => {
      const w = withdraws.find(x => x.id === id);
      if (!w) return sendJson(res, 404, { ok: false, error: "Withdrawal not found" });
      if (w.status === "paid" || w.status === "rejected") {
        return sendJson(res, 200, { ok: true, alreadyFinalized: true });
      }
      const u = users.get(w.ign.toLowerCase());
      if (success) {
        w.status = "paid";
        w.paidAt = Date.now();
        w.handledBy = `Bot (${botState.botIgn})`;
        w.rawChat = String(rawChat || "").slice(0, 200);
        botState.withdrawsPaid++;
        pushBotLog("paid", `Paid ${w.ign} $${w.amount.toLocaleString()} (${w.id})`);
        notify(w.ign, `✅ DonutSMP Bot paid your withdrawal in-game: $${w.amount.toLocaleString()}!`);
        broadcast({ type: "withdraw_paid", ign: w.ign, amount: w.amount, id: w.id, at: w.paidAt });
      } else if (refundOnFail) {
        w.status = "rejected";
        w.handledBy = `Bot (${botState.botIgn})`;
        w.error = String(error || "Player not found / offline on DonutSMP").slice(0, 160);
        if (u) {
          withUserLock(u.ign, () => {
            u.wallet += w.amount;
            u.lastWithdrawAt = 0;
          });
        }
        pushBotLog("warn", `Refunded ${w.id} (${w.ign}): ${w.error}`);
        notify(w.ign, `⚠️ Bot could not /pay ${w.ign} (${w.error}) — $${w.amount.toLocaleString()} refunded to your balance!`);
        if (u) broadcast({ type: "deposit_live", ign: u.ign, amount: 0, wallet: u.wallet, refunded: w.amount, id: w.id, at: Date.now() });
      } else {
        w.status = "manual_review";
        w.error = String(error || "Unconfirmed chat receipt").slice(0, 160);
        pushBotLog("warn", `Held ${w.id} (${w.ign} $${w.amount.toLocaleString()}) for staff check: ${w.error}`);
        notify("admins", `⚠️ Bot payout ${w.id} (${w.ign} $${w.amount.toLocaleString()}) needs manual check: ${w.error}`);
      }
      savePersistedDb();
      broadcast({ type: "bot_status", bot: pubBotState(), payTargetIgn });
      sendJson(res, 200, { ok: true, status: w.status });
    });
    return;
  }

  /* ---------- Deposits & Withdrawals (250M Max, Per-User 5m Cooldown, 1x Wager Lock) ---------- */
  if (p === "/api/deposit" && req.method === "POST") {
    readBody(req, async ({ ign, amount }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (await vpnBlocked(req)) return sendJson(res, 403, { error: "VPN detected — turn off VPN to deposit" });
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 404, { error: "Login with your IGN first" });
      const amt = parseAmt(amount);
      if (!amt || amt < MIN_DEPOSIT) return sendJson(res, 400, { error: `Minimum deposit is $${MIN_DEPOSIT.toLocaleString()} (1k)` });
      if (amt > MAX_DEPOSIT) return sendJson(res, 400, { error: `Maximum per transaction is $${MAX_DEPOSIT.toLocaleString()} (3B)` });
      const d = { id: "DEP-" + (seq++), ign: u.ign, fromIgnRequired: u.ign, payCommand: `/pay ${payTargetIgn} ${amt}`, amount: amt, status: "pending", at: Date.now() };
      deposits.push(d);
      savePersistedDb();
      const botOnline = (Date.now() - botState.lastSeenAt) < 25_000;
      notify("admins", `💰 Deposit request: ${u.ign} wants to deposit $${amt.toLocaleString()} via /pay ${payTargetIgn} ${amt}`);
      sendJson(res, 200, { ok: true, deposit: d, botOnline, payTargetIgn });
    });
    return;
  }
  if (p === "/api/mydeposits" && req.method === "GET") {
    const ign = String(url.searchParams.get("ign") || "").toLowerCase();
    return sendJson(res, 200, { deposits: deposits.filter(d => d.ign.toLowerCase() === ign).slice(-20).reverse() });
  }
  if (p === "/api/withdraw" && req.method === "POST") {
    readBody(req, async ({ ign, amount }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (await vpnBlocked(req)) return sendJson(res, 403, { error: "VPN detected — turn off VPN to withdraw" });
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 404, { error: "Login with your IGN first" });
      const lock = withUserLock(u.ign, () => {
        const amt = parseAmt(amount);
        if (!amt || amt < MIN_WITHDRAW) {
          return sendJson(res, 400, { error: `Minimum withdrawal is $${MIN_WITHDRAW.toLocaleString()} (1k)` });
        }
        if (amt > MAX_WITHDRAW) {
          return sendJson(res, 400, { error: `Max withdraw per request is $${MAX_WITHDRAW.toLocaleString()} (250M)` });
        }
        // Per-user 5-minute cooldown check
        const now = Date.now();
        const nextAt = u.lastWithdrawAt ? (u.lastWithdrawAt + WITHDRAW_COOLDOWN_MS) : 0;
        if (nextAt > now) {
          const leftSec = Math.ceil((nextAt - now) / 1000);
          const mm = String(Math.floor(leftSec / 60)).padStart(2, "0");
          const ss = String(leftSec % 60).padStart(2, "0");
          return sendJson(res, 429, {
            error: `Withdraw cooldown for ${u.ign}: please wait ${mm}:${ss} before your next withdrawal`,
            nextWithdrawAt: nextAt,
          });
        }
        // 3x Deposit Wager requirement check
        if ((u.wagerReq || 0) > 0) {
          return sendJson(res, 400, {
            error: `3× Deposit Wager Lock: you must wager $${u.wagerReq.toLocaleString()} more before withdrawing (3× deposit requirement)`,
            wagerReq: u.wagerReq,
            wagerReqTotal: u.wagerReqTotal || u.wagerReq,
          });
        }
        if (u.wallet < amt) return sendJson(res, 400, { error: "Insufficient DonutSMP balance" });

        u.wallet -= amt;
        u.lastWithdrawAt = now;
        // Security: Only auto-queue to the live Mineflayer Cashier Bot if the player has real DonutSMP deposits and zero unbacked demo funds!
        const eligibleForAutoBot = (u.realDeposited || 0) > 0 && !(u.demoCredited > 0);
        const initStatus = eligibleForAutoBot ? "pending" : "manual_review";
        const w = {
          id: "WDR-" + (seq++),
          ign: u.ign,
          amount: amt,
          status: initStatus,
          hasDemoFunds: !eligibleForAutoBot,
          at: now
        };
        withdraws.push(w);
        savePersistedDb();
        const botOnline = (Date.now() - botState.lastSeenAt) < 25_000;
        const canAutoPay = eligibleForAutoBot && botOnline && botState.autoPayWithdraws;
        notify("admins", `🏧 Withdrawal requested: ${u.ign} — $${amt.toLocaleString()} (${canAutoPay ? "queued for instant Bot /pay" : `held for Owner review — /pay ${u.ign} ${amt}`})`);
        sendJson(res, 200, { ok: true, withdraw: w, wallet: u.wallet, nextWithdrawAt: now + WITHDRAW_COOLDOWN_MS, botAutoPay: canAutoPay, user: pubUser(u) });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Withdrawal already in progress" });
    });
    return;
  }
  if (p === "/api/mywithdraws" && req.method === "GET") {
    const ign = String(url.searchParams.get("ign") || "").toLowerCase();
    return sendJson(res, 200, { withdraws: withdraws.filter(w => w.ign.toLowerCase() === ign).slice(-20).reverse() });
  }

  /* ---------- Dedicated Referrals Tab, $50M Every-10-Referrals Milestones & Top 10 Leaderboard ---------- */
  if (p === "/api/referrals" && req.method === "GET") {
    const sess = extractRequestSession(req);
    const me = String(url.searchParams.get("ign") || sess?.sub || "").trim();
    return sendJson(res, 200, computeReferralSummary(me));
  }
  if (p === "/api/referrals/leaderboard" && req.method === "GET") {
    return sendJson(res, 200, { ok: true, top10Referrers: computeTop10Referrers() });
  }
  if (p === "/api/referrals/claim-milestone" && req.method === "POST") {
    readBody(req, ({ ign }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 404, { error: "Sign in first" });

      const lock = withUserLock(u.ign, () => {
        if (!Array.isArray(u.refMilestonesClaimed)) u.refMilestonesClaimed = [];
        const snap = computeReferralSummary(u.ign);
        if (!snap.claimableMilestones.length || snap.claimableBonusAmount <= 0) {
          const needMore = snap.nextMilestoneTarget - snap.verifiedReferrals;
          return sendJson(res, 400, {
            ok: false,
            error: `Need ${needMore} more verified referral${needMore === 1 ? "" : "s"} to unlock the ${snap.nextMilestoneTarget}-Referrals +$${REF_MILESTONE_BONUS.toLocaleString()} ($50M) bonus!`
          });
        }
        const claimedNow = snap.claimableMilestones.slice();
        const totalBonus = claimedNow.length * REF_MILESTONE_BONUS;
        for (const m of claimedNow) {
          if (!u.refMilestonesClaimed.includes(m)) u.refMilestonesClaimed.push(m);
        }
        u.refMilestoneTotalClaimed = Math.floor((u.refMilestoneTotalClaimed || 0) + totalBonus);
        u.wallet += totalBonus;
        u.netProfit = (u.netProfit || 0) + totalBonus;
        syncPeakBalance(u);
        savePersistedDb();

        pushChatSys(`🏆🎁 ${u.ign} unlocked the ${claimedNow[claimedNow.length - 1]}-Referrals Milestone and claimed +$${totalBonus.toLocaleString()}!`);
        broadcast({ type: "deposit_live", ign: u.ign, amount: totalBonus, wallet: u.wallet, id: "REFM-" + (seq++), at: Date.now() });

        return sendJson(res, 200, {
          ok: true,
          claimedMilestones: claimedNow,
          claimedAmount: totalBonus,
          referrals: computeReferralSummary(u.ign),
          user: pubUser(u)
        });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Milestone claim already in progress" });
    });
    return;
  }

  /* ---------- admin / staff menus (Cryptographic Staff Session Required!) ---------- */
  if (p === "/api/admin/state" && req.method === "GET") {
    const staff = requireStaffSession(req, res, 1, "Staff");
    if (!staff) return;
    return sendJson(res, 200, adminStateFor(staff.role));
  }
  if (p.startsWith("/api/admin/") && req.method === "POST") {
    readBody(req, body => {
      const staff = requireStaffSession(req, res, 1, "Staff", body);
      if (!staff) return;
      body.by = staff.actor; // Enforce cryptographically verified actor identity, never raw body.by!
      const role = staff.role;
      const need = (min, label) => {
        if (rank(role) < min) {
          sendJson(res, 403, { error: `Requires ${label || "higher rank"} — your role: ${role || "none"}` });
          return false;
        }
        return true;
      };
      if (p === "/api/admin/seed") {
        if (!need(1, "Staff")) return;
        seedTestAdminItems();
        return sendJson(res, 200, { ok: true, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/verify/approve" || p === "/api/admin/verify/reject") {
        if (!need(4, "Owner")) return;
        const targetIgn = String(body.ign || "").trim();
        const key = targetIgn.toLowerCase();
        const pv = pendingVerifications.get(key);
        if (!pv) return sendJson(res, 404, { error: "Verification request not found or already handled" });
        if (p.endsWith("reject")) {
          pendingVerifications.delete(key);
          savePersistedDb();
          return sendJson(res, 200, { ok: true, rejected: pv.ign, admin: adminStateFor(role) });
        }
        pv.verified = true;
        pv.verifiedAt = Date.now();
        const u = ensureUser(pv.ign);
        if (u) {
          u.mcVerified = true;
          if (!u.mcVerifiedAt) u.mcVerifiedAt = pv.verifiedAt;
          if (pv.deviceSecretHash) u.deviceSecretHash = pv.deviceSecretHash;
          if (pv.avatar) u.avatar = pv.avatar;
          if (pv.ref && IGN_RE.test(pv.ref) && !u.referredBy && pv.ref.toLowerCase() !== u.ign.toLowerCase()) {
            u.referredBy = pv.ref;
          }
          ensureUserSeeds(u);
        }
        savePersistedDb();
        broadcast({ type: "mc_verify_complete", ign: pv.ign, verifiedAt: pv.verifiedAt });
        notify(pv.ign, `✅ Your account ${pv.ign} was verified by ${OWNER}!`);
        return sendJson(res, 200, { ok: true, verifiedIgn: pv.ign, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/site-update") {
        if (!need(4, "Owner")) return;
        const action = String(body.action || "").toLowerCase();
        const now = Date.now();
        if (action === "countdown") {
          const secs = Math.max(10, Math.min(600, Math.floor(Number(body.seconds) || 60)));
          siteUpdate.active = true;
          siteUpdate.phase = "countdown";
          siteUpdate.startedAt = now;
          siteUpdate.countdownEndsAt = now + secs * 1000;
          pushChatSys(`⚡ Site update starting in ${secs}s! Your balance is 100% safe — please finish your current bet and refresh right after.`);
        } else if (action === "lock" || action === "maintenance") {
          siteUpdate.active = true;
          siteUpdate.phase = "maintenance";
          siteUpdate.startedAt = siteUpdate.startedAt || now;
          siteUpdate.countdownEndsAt = now;
        } else {
          siteUpdate.active = false;
          siteUpdate.phase = "live";
          siteUpdate.countdownEndsAt = 0;
          siteUpdate.startedAt = 0;
          pushChatSys(`✅ Update complete! DonutBolt is back live.`);
        }
        savePersistedDb();
        const pubUpd = pubSiteUpdate();
        broadcast({ type: "site_update", siteUpdate: pubUpd });
        return sendJson(res, 200, { ok: true, siteUpdate: pubUpd, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/arena-lock") {
        if (!need(4, "Owner")) return;
        arenaLocked = typeof body.locked === "boolean" ? body.locked : !arenaLocked;
        broadcast({ type: "arena_lock", arenaLocked });
        return sendJson(res, 200, { ok: true, arenaLocked, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/bot-config") {
        if (!need(4, "Owner")) return;
        if (typeof body.autoPayWithdraws === "boolean") {
          botState.autoPayWithdraws = body.autoPayWithdraws;
          pushBotLog("config", `Owner set Auto-Pay Withdrawals → ${botState.autoPayWithdraws ? "ON" : "OFF"}`);
        }
        if (body.payTargetIgn !== undefined) {
          const nextIgn = String(body.payTargetIgn || "").trim();
          if (!IGN_RE.test(nextIgn)) return sendJson(res, 400, { error: "Receiver IGN must be a valid 3–16 char Minecraft username" });
          payTargetIgn = nextIgn;
          botState.botIgn = nextIgn;
          pushBotLog("config", `Owner updated /pay receiver IGN → ${payTargetIgn}`);
        }
        if (body.rotateSecret) {
          BOT_SECRET = "dr_live_" + crypto.randomBytes(16).toString("hex");
          try { fs.writeFileSync(BOT_SECRET_FILE, BOT_SECRET + "\n", { mode: 0o600 }); } catch {}
          pushBotLog("config", "Owner rotated BOT_SECRET");
        }
        broadcast({ type: "bot_status", bot: pubBotState(), payTargetIgn });
        return sendJson(res, 200, { ok: true, payTargetIgn, bot: pubBotState(), admin: adminStateFor(role) });
      }
      if (p === "/api/admin/bot-simulate") {
        if (!need(4, "Owner")) return;
        const payer = String(body.payer || body.fromIgn || OWNER).trim();
        const amount = parseAmt(body.amount || "10m");
        const out = handleIncomingBotPayment({
          payer,
          amount,
          rawChat: `[Test Simulation] ${payer} paid you $${amount.toLocaleString()}.`,
          txId: "SIM-" + Date.now() + "-" + Math.random().toString(36).slice(2, 7),
        });
        if (!out.ok) return sendJson(res, 400, out);
        savePersistedDb();
        return sendJson(res, 200, { ok: true, simulated: out, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/bot-verify-simulate") {
        if (!need(4, "Owner")) return;
        const fromIgn = String(body.fromIgn || body.ign || "").trim();
        const message = String(body.message || "").trim();
        const out = handleIncomingBotVerifyMsg({
          fromIgn,
          cleanIgn: fromIgn.replace(/^\./, ""),
          message,
          rawChat: `[${fromIgn} -> me] ${message}`,
        });
        if (!out.ok) return sendJson(res, 400, out);
        savePersistedDb();
        return sendJson(res, 200, { ok: true, simulated: out, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/wager-race/settle") {
        if (!need(4, "Owner")) return;
        const settled = settleDailyWagerRaceIfDue(true);
        savePersistedDb();
        return sendJson(res, 200, { ok: true, settled, race: pubDailyRace(null), admin: adminStateFor(role) });
      }
      if (p === "/api/admin/promo") {
        if (!need(4, "Owner")) return;
        const code = String(body.code || "").trim().toUpperCase();
        const amount = parseAmt(body.amount);
        const maxUses = Math.max(1, Math.floor(Number(body.maxUses) || 100));
        if (!/^[A-Z0-9_-]{3,20}$/.test(code) || amount < 1) return sendJson(res, 400, { error: "Enter valid code (3–20 chars) and amount" });
        if (LEGACY_DEMO_PROMOS.has(code)) return sendJson(res, 400, { error: "Legacy demo promo code names are reserved; pick a new code name" });
        promoCodes.set(code, { code, amount, maxUses, usedBy: new Set() });
        savePersistedDb();
        return sendJson(res, 200, { ok: true, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/role") {
        if (!need(4, "Owner")) return;
        const target = String(body.target || "").trim();
        const setRole = String(body.role || "none").toLowerCase();
        if (!IGN_RE.test(target)) return sendJson(res, 400, { error: "Valid Minecraft IGN required" });
        const tl = target.toLowerCase();
        if (tl === OWNER.toLowerCase()) return sendJson(res, 400, { error: "Cannot change primary Owner role" });
        COOWNERS.delete(tl); ADMINS.delete(tl); MODS.delete(tl);
        if (setRole === "coowner") COOWNERS.add(tl);
        else if (setRole === "admin") ADMINS.add(tl);
        else if (setRole === "mod") MODS.add(tl);
        const u = users.get(tl); if (u) u.role = roleOf(u.ign);
        notify("admins", `👑 ${body.by} updated ${target}'s staff role → ${setRole.toUpperCase()}`);
        if (setRole !== "none") notify(target, `🛡️ You were assigned staff role: ${setRole.toUpperCase()} by ${body.by}`);
        return sendJson(res, 200, { ok: true, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/mute") {
        if (!need(1, "Mod+")) return;
        const target = String(body.target || "").trim().toLowerCase();
        if (!target) return sendJson(res, 400, { error: "Target IGN required" });
        if (rank(roleOf(target)) >= rank(role)) return sendJson(res, 403, { error: "Cannot mute equal/higher staff" });
        if (mutedIgns.has(target)) mutedIgns.delete(target); else mutedIgns.add(target);
        notify("admins", `🔧 ${body.by} ${mutedIgns.has(target) ? "muted" : "unmuted"} ${body.target} in chat`);
        return sendJson(res, 200, { ok: true, muted: mutedIgns.has(target), admin: adminStateFor(role) });
      }
      if (p === "/api/admin/fund") {
        if (!need(3, "Owner/Co-Owner")) return;
        const amt = parseAmt(body.amount);
        if (!amt || amt < 1) return sendJson(res, 400, { error: "Bad amount" });
        ownerFund += amt; fundLog.push({ amount: amt, by: body.by, at: Date.now() });
        notify("admins", `🏦 Vault fund topped up by ${body.by}: +$${amt.toLocaleString()} (fund now $${ownerFund.toLocaleString()})`);
        return sendJson(res, 200, { ok: true, ownerFund, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/deposit/confirm" || p === "/api/admin/deposit/reject") {
        if (!need(2, "Admin+")) return;
        const d = deposits.find(x => x.id === body.id && x.status === "pending");
        if (!d) return sendJson(res, 404, { error: "Deposit not found" });
        d.status = p.endsWith("confirm") ? "confirmed" : "rejected"; d.handledBy = body.by;
        const u = ensureUser(d.ign);
        if (d.status === "confirmed" && u) {
          creditConfirmedDeposit(u, d.amount, true);
          savePersistedDb();
          broadcast({ type: "deposit_live", ign: u.ign, amount: d.amount, wallet: u.wallet, id: d.id, at: Date.now() });
          notify(u.ign, `✅ Deposit verified: +$${d.amount.toLocaleString()} added to your site balance!`);
        } else {
          savePersistedDb();
          notify(d.ign, `❌ Deposit of $${d.amount.toLocaleString()} was rejected.`);
        }
        return sendJson(res, 200, { ok: true, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/withdraw/paid" || p === "/api/admin/withdraw/reject") {
        if (!need(2, "Admin+")) return;
        const w = withdraws.find(x => x.id === body.id && (x.status === "pending" || x.status === "manual_review" || w.status === "paying"));
        if (!w) return sendJson(res, 404, { error: "Withdrawal not found" });
        const u = users.get(w.ign.toLowerCase());
        if (p.endsWith("reject")) {
          w.status = "rejected";
          if (u) { u.wallet += w.amount; u.lastWithdrawAt = 0; }
          notify(w.ign, `❌ Withdrawal $${w.amount.toLocaleString()} rejected — funds returned to your balance`);
        } else {
          w.status = "paid";
          notify(w.ign, `✅ Withdrawal verified & paid: $${w.amount.toLocaleString()}`);
        }
        w.handledBy = body.by;
        savePersistedDb();
        broadcast({ type: "withdraw_verified", ign: w.ign, amount: w.amount, status: w.status, wallet: u ? u.wallet : undefined, id: w.id, at: Date.now() });
        return sendJson(res, 200, { ok: true, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/vault/release") {
        if (!need(3, "Owner/Co-Owner")) return;
        const v = vaults.find(x => x.id === body.id && x.status === "awaiting_release");
        if (!v) return sendJson(res, 404, { error: "Vault not found" });
        if (ownerFund < v.amount) return sendJson(res, 400, { error: `Vault fund insufficient: need $${v.amount.toLocaleString()}, fund has $${ownerFund.toLocaleString()}` });
        ownerFund -= v.amount; v.status = "released"; v.releasedBy = body.by; v.releasedAt = Date.now();
        const ref = ensureUser(v.referrer);
        if (ref) ref.wallet += v.amount;
        notify(v.referrer, `🏆💰 Your $10M referral vault (from ${v.referred}) was RELEASED by ${body.by}!`);
        return sendJson(res, 200, { ok: true, ownerFund, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/vault/release-user") {
        if (!need(3, "Owner/Co-Owner")) return;
        const target = String(body.referrer || "").toLowerCase();
        const ready = vaults.filter(v => v.status === "awaiting_release" && v.referrer.toLowerCase() === target);
        if (!ready.length) return sendJson(res, 404, { error: "No ready vaults for that username" });
        const total = ready.length * VAULT_AMOUNT;
        if (ownerFund < total) return sendJson(res, 400, { error: `Vault fund insufficient: need $${total.toLocaleString()}, fund has $${ownerFund.toLocaleString()}` });
        ownerFund -= total;
        const refName = ready[0].referrer;
        const ref = ensureUser(refName);
        for (const v of ready) { v.status = "released"; v.releasedBy = body.by; v.releasedAt = Date.now(); if (ref) ref.wallet += v.amount; }
        notify(refName, `🏆💰 ${ready.length} referral vault(s) = $${total.toLocaleString()} RELEASED to your balance by ${body.by}!`);
        return sendJson(res, 200, { ok: true, released: ready.length, total, ownerFund, admin: adminStateFor(role) });
      }
      if (p === "/api/admin/vault/release-all") {
        if (!need(3, "Owner/Co-Owner")) return;
        const awaiting = vaults.filter(v => v.status === "awaiting_release");
        const total = awaiting.length * VAULT_AMOUNT;
        if (!awaiting.length) return sendJson(res, 200, { ok: true, released: 0, total: 0, admin: adminStateFor(role) });
        if (ownerFund < total) return sendJson(res, 400, { error: `Release-all needs $${total.toLocaleString()} (${awaiting.length} × $10M) but fund has $${ownerFund.toLocaleString()}`, needed: total, fund: ownerFund, count: awaiting.length });
        ownerFund -= total;
        for (const v of awaiting) {
          v.status = "released"; v.releasedBy = body.by; v.releasedAt = Date.now();
          const ref = ensureUser(v.referrer);
          if (ref) ref.wallet += v.amount;
          notify(v.referrer, `🏆💰 Your $10M referral vault (from ${v.referred}) was RELEASED by ${body.by}!`);
        }
        return sendJson(res, 200, { ok: true, released: awaiting.length, total, ownerFund, admin: adminStateFor(role) });
      }
      sendJson(res, 404, { error: "unknown admin endpoint" });
    });
    return;
  }

  /* ---------- Support Tickets & Player Suggestions ---------- */
  if (p === "/api/tickets" && req.method === "GET") {
    const sess = extractRequestSession(req);
    const ign = String(sess?.sub || url.searchParams.get("ign") || "").trim();
    // Only grant staff ticket visibility if verified via cryptographic staff session token!
    const isStaff = !!(sess && rank(roleOf(sess.sub)) >= 1);
    const list = isStaff
      ? tickets.slice().sort((a, b) => b.updatedAt - a.updatedAt)
      : (sess && sess.sub ? tickets.filter(t => t.ign.toLowerCase() === sess.sub.toLowerCase()).sort((a, b) => b.updatedAt - a.updatedAt) : []);
    return sendJson(res, 200, { ok: true, isStaff, tickets: list });
  }
  if (p === "/api/tickets/create" && req.method === "POST") {
    readBody(req, ({ ign, category, priority, subject, txRef, message }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Log in with your username first" });
      const subj = String(subject || "").trim().slice(0, 90) || `${category || "Support"} Request`;
      const msg = String(message || "").trim().slice(0, 800);
      if (!msg) return sendJson(res, 400, { error: "Please describe how we can help" });
      const now = Date.now();
      const tkt = {
        id: "TKT-" + (1001 + tickets.length),
        ign: u.ign,
        category: String(category || "General Support").slice(0, 40),
        priority: ["low", "normal", "high", "urgent"].includes(priority) ? priority : "normal",
        subject: subj,
        txRef: String(txRef || "").trim().slice(0, 48),
        status: "open",
        createdAt: now,
        updatedAt: now,
        messages: [
          { id: "m-" + (seq++), author: u.ign, role: roleOf(u.ign), text: msg, at: now }
        ]
      };
      tickets.unshift(tkt);
      notify("admins", `🎫 New Support Ticket ${tkt.id} from ${u.ign} [${tkt.category}]: ${tkt.subject}`);
      broadcast({ type: "ticket_update", ticket: tkt });
      sendJson(res, 200, { ok: true, ticket: tkt });
    });
    return;
  }
  if (p === "/api/tickets/reply" && req.method === "POST") {
    readBody(req, ({ ign, id, message, status, grantAmount }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "Log in first" });
      const tkt = tickets.find(x => x.id === id);
      if (!tkt) return sendJson(res, 404, { error: "Ticket not found" });
      const rRole = roleOf(u.ign);
      const isStaff = rank(rRole) >= 1;
      if (!isStaff && tkt.ign.toLowerCase() !== u.ign.toLowerCase()) {
        return sendJson(res, 403, { error: "Access denied" });
      }
      const msg = String(message || "").trim().slice(0, 800);
      const now = Date.now();
      let granted = 0;
      if (isStaff && grantAmount) {
        const gAmt = parseAmt(grantAmount);
        if (gAmt > 0 && rank(rRole) >= 3) {
          const targetU = ensureUser(tkt.ign);
          if (targetU) {
            targetU.wallet += gAmt;
            targetU.demoCredited = (targetU.demoCredited || 0) + gAmt;
            syncPeakBalance(targetU);
            granted = gAmt;
            broadcast({ type: "deposit_live", ign: targetU.ign, amount: gAmt, wallet: targetU.wallet, id: "SUP-" + (seq++), at: now });
          }
        }
      }
      if (msg || granted > 0) {
        tkt.messages.push({
          id: "m-" + (seq++),
          author: u.ign,
          role: rRole,
          text: msg || `Credited +$${granted.toLocaleString()} support resolution bonus.`,
          granted,
          at: now
        });
      }
      if (isStaff && status && ["open", "in_progress", "resolved"].includes(status)) {
        tkt.status = status;
      } else if (isStaff && tkt.status === "open") {
        tkt.status = "in_progress";
      } else if (!isStaff && tkt.status === "resolved") {
        tkt.status = "open";
      }
      tkt.updatedAt = now;
      broadcast({ type: "ticket_update", ticket: tkt });
      sendJson(res, 200, { ok: true, ticket: tkt });
    });
    return;
  }
  if (p === "/api/tickets/status" && req.method === "POST") {
    readBody(req, body => {
      const staff = requireStaffSession(req, res, 1, "Staff", body);
      if (!staff) return;
      const { id, status } = body;
      const tkt = tickets.find(x => x.id === id);
      if (!tkt) return sendJson(res, 404, { error: "Ticket not found" });
      if (["open", "in_progress", "resolved"].includes(status)) tkt.status = status;
      tkt.updatedAt = Date.now();
      broadcast({ type: "ticket_update", ticket: tkt });
      sendJson(res, 200, { ok: true, ticket: tkt });
    });
    return;
  }
  if (p === "/api/suggestions" && req.method === "POST") {
    readBody(req, ({ ign, suggestion }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      const text = String(suggestion || "").trim().slice(0, 300);
      if (!u || !text) return sendJson(res, 400, { error: "Usage: /suggestions <your idea>" });
      const item = { id: "SUG-" + (seq++), ign: u.ign, text, at: Date.now() };
      suggestions.unshift(item);
      savePersistedDb();
      notify("admins", `💡 Suggestion from ${u.ign}: "${text}"`);
      sendJson(res, 200, { ok: true, suggestion: item });
    });
    return;
  }
  if (p === "/api/referral/simulate-ready" && req.method === "POST") {
    return sendJson(res, 403, { ok: false, error: "Live Release Mode: referral vault demo simulation is disabled." });
  }

  /* ---------- chat + @pings + bet shares + tips (DonutSMP $) ---------- */
  if (p === "/api/chat" && req.method === "POST") {
    readBody(req, ({ ign, msg }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      if (!checkRateLimit(clientIp(req), "chat", 25)) {
        return sendJson(res, 429, { error: "Slow down — chat rate limit reached" });
      }
      const verifiedIgn = auth.ign;
      if (!IGN_RE.test(verifiedIgn || "")) return sendJson(res, 400, { error: "bad ign" });
      if (mutedIgns.has(verifiedIgn.toLowerCase())) return sendJson(res, 403, { error: "You are muted in chat by a moderator" });
      const text = String(msg || "").slice(0, 300).trim();
      if (!text) return sendJson(res, 400, { error: "empty" });
      const u = ensureUser(verifiedIgn);
      const mentions = [];
      const mRe = /@(\.?[A-Za-z0-9_]{3,16})\b/g;
      let mMatch;
      while ((mMatch = mRe.exec(text)) !== null) {
        const targetRaw = mMatch[1];
        const known = users.get(targetRaw.toLowerCase());
        mentions.push(known ? known.ign : targetRaw);
      }
      const resolvedRole = roleOf(u.ign);
      const entry = {
        id: "c-" + (seq++) + "-" + Date.now().toString(36),
        type: "chat",
        ign: u.ign,
        role: resolvedRole,
        isOwner: resolvedRole === "owner",
        level: levelOf(u),
        avatar: u.avatar || "crown",
        msg: text,
        mentions: Array.from(new Set(mentions)),
        at: Date.now()
      };
      pushChatObj(entry);
      savePersistedDb();
      sendJson(res, 200, { ok: true, entry });
    });
    return;
  }
  if (p === "/api/chat/bet" && req.method === "POST") {
    readBody(req, ({ ign, game, bet, payout, mult }) => {
      const auth = requireUserSession(req, res, ign);
      if (!auth) return;
      const u = ensureUser(auth.ign);
      if (!u) return sendJson(res, 400, { error: "bad ign" });
      pushChatObj({
        type: "bet", ign: u.ign, role: roleOf(u.ign), game: String(game || ""), bet: Number(bet) || 0,
        payout: Number(payout) || 0, mult: Number(mult) || 0, won: Number(payout) >= Number(bet), at: Date.now(),
      });
      sendJson(res, 200, { ok: true });
    });
    return;
  }
  if (p === "/api/tip" && req.method === "POST") {
    readBody(req, ({ from, to, amount }) => {
      const auth = requireUserSession(req, res, from);
      if (!auth) return;
      const amt = parseAmt(amount);
      const f = users.get(String(auth.ign || "").toLowerCase());
      const isFromOwner = f && roleOf(f.ign) === "owner";
      const t = users.get(String(to || "").toLowerCase()) || (isFromOwner && IGN_RE.test(String(to || "").trim()) ? ensureUser(String(to).trim()) : null);
      if (!f || !t) return sendJson(res, 400, { error: "Both players must be verified & registered to tip" });
      if (!amt || amt < 1_000) return sendJson(res, 400, { error: "Minimum tip is $1,000 (1k)" });
      if (f === t) return sendJson(res, 400, { error: "You can't tip yourself" });
      const lock = withUserLock(f.ign, () => {
        if (!isFromOwner && (f.wagerReq || 0) > 0) {
          return sendJson(res, 400, { error: `Complete your 3× deposit wager requirement ($${f.wagerReq.toLocaleString()} left) before tipping` });
        }
        if (!isFromOwner && (f.demoCredited || 0) > 0) {
          return sendJson(res, 400, { error: "Demo-flagged accounts cannot transfer balance" });
        }
        if (f.wallet < amt) return sendJson(res, 400, { error: "Insufficient DonutSMP balance" });
        f.wallet -= amt;
        t.wallet += amt;
        t.wagerReq = (t.wagerReq || 0) + amt;
        t.wagerReqTotal = (t.wagerReqTotal || 0) + amt;
        savePersistedDb();
        pushChatObj({ type: "tip", from: f.ign, fromRole: roleOf(f.ign), to: t.ign, amount: amt, balances: { [f.ign.toLowerCase()]: f.wallet, [t.ign.toLowerCase()]: t.wallet }, at: Date.now() });
        broadcast({ type: "deposit_live", ign: t.ign, amount: amt, wallet: t.wallet, id: "TIP-" + (seq++), at: Date.now() });
        sendJson(res, 200, { ok: true, yourBalance: f.wallet, user: pubUser(f) });
      });
      if (lock.busy) return sendJson(res, 429, { error: "Tip already in progress" });
    });
    return;
  }

  /* ---------- Strict Allowlist + RAM Brotli/Gzip Static Serving ---------- */
  let rel = "";
  try {
    rel = p === "/" ? "index.html" : decodeURIComponent(p.slice(1));
  } catch {
    res.writeHead(400); return res.end("bad request");
  }
  const isAllowedPublicAsset =
    rel === "index.html" ||
    /^assets\/[A-Za-z0-9_.-]+\.(js|css)$/i.test(rel) ||
    /^art\/[A-Za-z0-9_.-]+\.(jpg|jpeg|png|webp|svg)$/i.test(rel) ||
    /^uploads\/ticket_[A-Za-z0-9_.-]+\.(jpg|jpeg|png|webp|gif)$/i.test(rel);

  if (!isAllowedPublicAsset) {
    // Never expose server.js, backend/*, data/*, bot/*, src_parts/*, package.json, or hidden files!
    if (/\.(js|json|env|md|sh|yml|yaml|toml)$/i.test(rel) || rel.startsWith(".") || rel.startsWith("data/") || rel.startsWith("backend/") || rel.startsWith("bot/")) {
      recordWafStrike(ip, "SENSITIVE_FILE_PROBE");
      flagSecurity("WAF", "FILE_PROBE", `Blocked sensitive file probe '/${rel.slice(0, 80)}' from ${ip}`);
      return sendJson(res, 403, { ok: false, error: "Forbidden — Protected DonutBolt resource" });
    }
    res.writeHead(404); return res.end("not found");
  }

  const full = path.normalize(path.join(__dirname, rel));
  if (!full.startsWith(__dirname) || !fs.existsSync(full)) {
    res.writeHead(404); return res.end("not found");
  }
  const st = fs.statSync(full);
  if (st.isDirectory()) {
    res.writeHead(404); return res.end("not found");
  }
  return serveCachedPublicAsset(req, res, full, st);
});

const staticRamCache = new Map(); // fullPath -> { mtimeMs, raw, br, gzip, etag, mime, isHtml }
function serveCachedPublicAsset(req, res, full, st) {
  let entry = staticRamCache.get(full);
  if (!entry || entry.mtimeMs !== st.mtimeMs) {
    const ext = path.extname(full).toLowerCase();
    const raw = fs.readFileSync(full);
    const hash = crypto.createHash("sha1").update(raw).digest("hex").slice(0, 16);
    const isHtml = ext === ".html";
    const isCompressible = isHtml || ext === ".js" || ext === ".css" || ext === ".svg";
    entry = {
      mtimeMs: st.mtimeMs,
      raw,
      br: isCompressible ? zlib.brotliCompressSync(raw, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 11 } }) : null,
      gzip: isCompressible ? zlib.gzipSync(raw, { level: 9 }) : null,
      etag: `"dbz-${hash}"`,
      mime: MIME[ext] || "application/octet-stream",
      isHtml
    };
    staticRamCache.set(full, entry);
  }

  const inm = req.headers["if-none-match"];
  const cacheHeader = entry.isHtml ? "public, max-age=0, must-revalidate" : "public, max-age=31536000, immutable";
  if (inm && inm === entry.etag) {
    res.writeHead(304, { "ETag": entry.etag, "Cache-Control": cacheHeader });
    return res.end();
  }

  const ae = String(req.headers["accept-encoding"] || "");
  if (entry.br && ae.includes("br")) {
    res.writeHead(200, {
      "Content-Type": entry.mime,
      "Content-Encoding": "br",
      "Vary": "Accept-Encoding",
      "ETag": entry.etag,
      "Cache-Control": cacheHeader,
      "Content-Length": entry.br.length
    });
    return res.end(entry.br);
  }
  if (entry.gzip && ae.includes("gzip")) {
    res.writeHead(200, {
      "Content-Type": entry.mime,
      "Content-Encoding": "gzip",
      "Vary": "Accept-Encoding",
      "ETag": entry.etag,
      "Cache-Control": cacheHeader,
      "Content-Length": entry.gzip.length
    });
    return res.end(entry.gzip);
  }

  res.writeHead(200, {
    "Content-Type": entry.mime,
    "ETag": entry.etag,
    "Cache-Control": cacheHeader,
    "Content-Length": entry.raw.length
  });
  return res.end(entry.raw);
}

function settleArenaRoom(r) {
  if (!r.stake) return;
  const pot = r.stake * 2;
  const payout = Math.floor(pot * 0.96);
  if (r.winner === "draw") {
    const hu = users.get(r.host.toLowerCase()); if (hu) hu.wallet += r.stake;
    const gu = r.guest ? users.get(r.guest.toLowerCase()) : null; if (gu) gu.wallet += r.stake;
  } else if (r.winner) {
    const wu = users.get(r.winner.toLowerCase());
    if (wu) wu.wallet += payout;
    pushChatSys(`🏆 ${r.winner} won a 1v1 ${r.game.toUpperCase()} Arena duel for $${payout.toLocaleString()}!`);
  }
}

function prewarmStaticRamCache() {
  try {
    const targets = [path.join(__dirname, "index.html")];
    const assetsDir = path.join(__dirname, "assets");
    if (fs.existsSync(assetsDir)) {
      for (const f of fs.readdirSync(assetsDir)) {
        if (/\.(js|css)$/i.test(f)) targets.push(path.join(assetsDir, f));
      }
    }
    const artDir = path.join(__dirname, "art");
    if (fs.existsSync(artDir)) {
      for (const f of fs.readdirSync(artDir)) {
        if (/\.webp$/i.test(f)) targets.push(path.join(artDir, f));
      }
    }
    for (const full of targets) {
      if (!fs.existsSync(full)) continue;
      const st = fs.statSync(full);
      const ext = path.extname(full).toLowerCase();
      const raw = fs.readFileSync(full);
      const hash = crypto.createHash("sha1").update(raw).digest("hex").slice(0, 16);
      const isHtml = ext === ".html";
      const isCompressible = isHtml || ext === ".js" || ext === ".css" || ext === ".svg";
      staticRamCache.set(full, {
        mtimeMs: st.mtimeMs,
        raw,
        br: isCompressible ? zlib.brotliCompressSync(raw, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 11 } }) : null,
        gzip: isCompressible ? zlib.gzipSync(raw, { level: 9 }) : null,
        etag: `"dbz-${hash}"`,
        mime: MIME[ext] || "application/octet-stream",
        isHtml
      });
    }
  } catch (e) {
    console.warn("Prewarm warning:", e.message);
  }
}

prewarmStaticRamCache();
server.listen(PORT, "0.0.0.0", () => console.log(`DonutBolt Backend v${backendCfg.APP_VERSION} on :${PORT} — owner=${OWNER} — domain=${publicDomain} — RAM assets prewarmed (${staticRamCache.size})`));
