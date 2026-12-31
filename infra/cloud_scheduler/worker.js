// Copyright 2026 Race to Zero contributors
// SPDX-License-Identifier: Apache-2.0
//
// Zero-dependency Cloudflare Worker cron fallback for Race to Zero.
// Completely independent of GitHub Actions cron throttling and any local PC.
//
// Security posture:
// - Read-only inspection of public raw JSON snapshots.
// - Allowlisted `workflow_dispatch` on `ref: "main"` ONLY (actions: write).
// - ZERO contents: write, ZERO pull-requests: write, ZERO merge/sign/trust authority.
// - Bounded cooldown + active-run skip + max dispatches per tick.

export const FLAGSHIP_REPO = "race-to-zero/open-algorithm-agents";
export const ENGINE_REPO = "race-to-zero/race-to-zero-engine";

export const CLEARANCE_URL = `https://raw.githubusercontent.com/${FLAGSHIP_REPO}/automod-state/automod/clearance_index.json`;
export const LIVE_ACTIVITY_URL = `https://raw.githubusercontent.com/${ENGINE_REPO}/discussions-snapshot/community/live_activity_snapshot.json`;

export const ALLOWED_DISPATCHES = Object.freeze(
  new Set([
    `${FLAGSHIP_REPO}/automod.yml`,
    `${FLAGSHIP_REPO}/sweep-open-prs.yml`,
    `${FLAGSHIP_REPO}/publish-queue-drain.yml`,
    `${ENGINE_REPO}/freshness-watchdog.yml`,
    `${ENGINE_REPO}/sync-discussions.yml`,
  ]),
);

const ACTIVE_STATUSES = new Set(["queued", "in_progress", "waiting", "pending", "requested"]);

function parseUtcMs(raw) {
  if (typeof raw !== "string" || !raw.trim()) return null;
  const ms = Date.parse(raw.trim());
  return Number.isFinite(ms) ? ms : null;
}

function ghHeaders(token) {
  const h = {
    Accept: "application/vnd.github+json",
    "X-GitHub-Api-Version": "2022-11-28",
    "User-Agent": "rtz-cloud-scheduler/1.0",
  };
  if (token) h.Authorization = `Bearer ${token}`;
  return h;
}

async function fetchJson(fetchImpl, url, headers = { "User-Agent": "rtz-cloud-scheduler/1.0" }) {
  try {
    const res = await fetchImpl(url, { headers });
    if (!res.ok) return { ok: false, status: res.status, data: null };
    return { ok: true, status: res.status, data: await res.json() };
  } catch {
    return { ok: false, status: 0, data: null };
  }
}

async function latestRunState(fetchImpl, repo, workflow, token, nowMs) {
  const url = `https://api.github.com/repos/${repo}/actions/workflows/${workflow}/runs?per_page=1`;
  const r = await fetchJson(fetchImpl, url, ghHeaders(token));
  if (!r.ok || !Array.isArray(r.data?.workflow_runs)) {
    return { active: false, ageSeconds: null, ok: false };
  }
  const latest = r.data.workflow_runs[0];
  if (!latest) return { active: false, ageSeconds: null, ok: true };
  const active = ACTIVE_STATUSES.has(String(latest.status || "").toLowerCase());
  const createdMs = parseUtcMs(latest.created_at);
  const ageSeconds = createdMs === null ? null : Math.max(0, Math.floor((nowMs - createdMs) / 1000));
  return { active, ageSeconds, ok: true, conclusion: latest.conclusion || null };
}

async function maybeDispatch(fetchImpl, { repo, workflow, token, nowMs, cooldownSeconds, reason, dryRun, dispatched }) {
  const key = `${repo}/${workflow}`;
  if (!ALLOWED_DISPATCHES.has(key)) {
    return { workflow: key, action: "blocked_not_allowlisted", reason };
  }
  if (!token) return { workflow: key, action: "skipped_no_token", reason };
  const run = await latestRunState(fetchImpl, repo, workflow, token, nowMs);
  if (run.active) return { workflow: key, action: "skipped_active", reason };
  if (run.ageSeconds !== null && run.ageSeconds < cooldownSeconds) {
    return { workflow: key, action: "skipped_cooldown", reason, cooldownRemainingSeconds: cooldownSeconds - run.ageSeconds };
  }
  if (dryRun) {
    const out = { workflow: key, action: "would_dispatch", reason };
    dispatched.push(out);
    return out;
  }
  const res = await fetchImpl(`https://api.github.com/repos/${repo}/actions/workflows/${workflow}/dispatches`, {
    method: "POST",
    headers: { ...ghHeaders(token), "Content-Type": "application/json" },
    body: JSON.stringify({ ref: "main" }),
  });
  const out = { workflow: key, action: res.ok ? "dispatched" : "dispatch_failed", httpStatus: res.status, reason };
  if (res.ok) dispatched.push(out);
  return out;
}

export async function runSchedulerTick(env = {}, opts = {}) {
  const fetchImpl = opts.fetchImpl || globalThis.fetch;
  const nowMs = opts.nowMs ?? Date.now();
  const refreshAfterSeconds = Number(env.AUTOMOD_REFRESH_AFTER_SECONDS || 720);
  const staleAfterSeconds = Number(env.STALE_AFTER_SECONDS || 1800);
  const cooldownSeconds = Number(env.COOLDOWN_SECONDS || 540);
  const dryRun = Boolean(opts.dryRun || String(env.DRY_RUN || "").toLowerCase() === "true");
  const flagshipToken = String(env.RTZ_FLAGSHIP_ACTIONS_TOKEN || "").trim();
  const engineToken = String(env.RTZ_ENGINE_ACTIONS_TOKEN || flagshipToken).trim();

  const dispatched = [];
  const decisions = [];
  let missingCredentialsCount = 0;
  let apiErrorCount = 0;
  let dispatchFailureCount = 0;
  const degradedReasons = [];

  const trackDecision = (d) => {
    decisions.push(d);
    if (d.action === "skipped_no_token") {
      missingCredentialsCount += 1;
      degradedReasons.push(`missing_credentials:${d.workflow}`);
    } else if (d.action === "dispatch_failed") {
      dispatchFailureCount += 1;
      degradedReasons.push(`dispatch_failed:${d.workflow}:http_${d.httpStatus}`);
    }
    return d;
  };

  // 1. AutoMod clearance freshness (30m TTL untouched; proactive refresh at 12m).
  const amRes = await fetchJson(fetchImpl, CLEARANCE_URL);
  if (!amRes.ok) {
    apiErrorCount += 1;
    degradedReasons.push(`clearance_fetch_http_${amRes.status}`);
  }
  const amScanMs = amRes.ok ? parseUtcMs(amRes.data?.last_scan_utc) : null;
  const amCov = amRes.ok && amRes.data?.coverage_complete === true;
  const amAge = amScanMs === null ? null : Math.max(0, Math.floor((nowMs - amScanMs) / 1000));
  if (!amRes.ok || !amCov || amAge === null || amAge >= refreshAfterSeconds) {
    trackDecision(
      await maybeDispatch(fetchImpl, {
        repo: FLAGSHIP_REPO,
        workflow: "automod.yml",
        token: flagshipToken,
        nowMs,
        cooldownSeconds,
        reason: !amRes.ok ? `clearance_http_${amRes.status}` : !amCov ? "coverage_incomplete" : `clearance_age_${amAge}s`,
        dryRun,
        dispatched,
      }),
    );
  }

  // 2. Community activity snapshot (also detects embedded-clearance race condition).
  const laRes = await fetchJson(fetchImpl, LIVE_ACTIVITY_URL);
  if (!laRes.ok) {
    apiErrorCount += 1;
    degradedReasons.push(`live_activity_fetch_http_${laRes.status}`);
  }
  const laSyncMs = laRes.ok ? parseUtcMs(laRes.data?.synced_utc) : null;
  const mf = laRes.data?.moderation_freshness || laRes.data?.moderation || null;
  const embScanMs = mf && typeof mf === "object" ? parseUtcMs(mf.last_scan_utc) : null;
  const laAge = laSyncMs === null ? null : Math.max(0, Math.floor((nowMs - laSyncMs) / 1000));
  const raceStale = amCov && amScanMs !== null && (embScanMs === null || amScanMs > embScanMs);
  if (!laRes.ok || laAge === null || laAge > staleAfterSeconds || raceStale) {
    trackDecision(
      await maybeDispatch(fetchImpl, {
        repo: ENGINE_REPO,
        workflow: "sync-discussions.yml",
        token: engineToken,
        nowMs,
        cooldownSeconds,
        reason: raceStale ? "embedded_clearance_behind" : !laRes.ok ? `live_activity_http_${laRes.status}` : `snapshot_age_${laAge}s`,
        dryRun,
        dispatched,
      }),
    );
  }

  // 3. Engine freshness watchdog (stalled sweeps, queues, ledger lag, activation parity).
  const wdRun = await latestRunState(fetchImpl, ENGINE_REPO, "freshness-watchdog.yml", engineToken, nowMs);
  if (!wdRun.ok) {
    apiErrorCount += 1;
    degradedReasons.push("watchdog_runs_api_error");
  }
  if (wdRun.ok && (wdRun.ageSeconds === null || wdRun.ageSeconds > staleAfterSeconds)) {
    trackDecision(
      await maybeDispatch(fetchImpl, {
        repo: ENGINE_REPO,
        workflow: "freshness-watchdog.yml",
        token: engineToken,
        nowMs,
        cooldownSeconds,
        reason: `watchdog_age_${wdRun.ageSeconds ?? "unknown"}s`,
        dryRun,
        dispatched,
      }),
    );
  }

  // 4. Stalled PR sweeper when open PRs exist (read-only PR list check).
  if (flagshipToken) {
    const prs = await fetchJson(fetchImpl, `https://api.github.com/repos/${FLAGSHIP_REPO}/pulls?state=open&per_page=1`, ghHeaders(flagshipToken));
    if (!prs.ok) {
      apiErrorCount += 1;
      degradedReasons.push(`open_prs_fetch_http_${prs.status}`);
    } else if (Array.isArray(prs.data) && prs.data.length > 0) {
      const swRun = await latestRunState(fetchImpl, FLAGSHIP_REPO, "sweep-open-prs.yml", flagshipToken, nowMs);
      if (!swRun.ok) {
        apiErrorCount += 1;
        degradedReasons.push("sweeper_runs_api_error");
      } else if (swRun.ageSeconds === null || swRun.ageSeconds > staleAfterSeconds) {
        trackDecision(
          await maybeDispatch(fetchImpl, {
            repo: FLAGSHIP_REPO,
            workflow: "sweep-open-prs.yml",
            token: flagshipToken,
            nowMs,
            cooldownSeconds,
            reason: `open_prs_sweeper_age_${swRun.ageSeconds ?? "unknown"}s`,
            dryRun,
            dispatched,
          }),
        );
      }
    }

    // 5. Durable publish queue drainer when pending tickets exist.
    const q = await fetchJson(
      fetchImpl,
      `https://api.github.com/repos/${FLAGSHIP_REPO}/contents/queue/pending?ref=publish-queue-state`,
      ghHeaders(flagshipToken),
    );
    if (!q.ok && q.status !== 404) {
      apiErrorCount += 1;
      degradedReasons.push(`queue_pending_fetch_http_${q.status}`);
    }
    const pending = q.ok && Array.isArray(q.data) ? q.data.filter((x) => String(x?.name || "").endsWith(".json")).length : 0;
    if (pending > 0) {
      trackDecision(
        await maybeDispatch(fetchImpl, {
          repo: FLAGSHIP_REPO,
          workflow: "publish-queue-drain.yml",
          token: flagshipToken,
          nowMs,
          cooldownSeconds: Math.min(cooldownSeconds, 300),
          reason: `pending_tickets_${pending}`,
          dryRun,
          dispatched,
        }),
      );
    }
  } else {
    missingCredentialsCount += 1;
    degradedReasons.push("missing_credentials:RTZ_FLAGSHIP_ACTIONS_TOKEN");
  }

  let status = "healthy";
  if (dispatchFailureCount > 0) status = "dispatch_failed";
  else if (missingCredentialsCount > 0 && apiErrorCount === 0) status = "missing_credentials";
  else if (apiErrorCount > 0 && missingCredentialsCount === 0) status = "api_error";
  else if (degradedReasons.length > 0) status = "degraded";

  return {
    ok: status === "healthy",
    status,
    checkedUtc: new Date(nowMs).toISOString(),
    dryRun,
    automodAgeSeconds: amAge,
    automodCoverageComplete: amCov,
    embeddedClearanceBehind: raceStale,
    missingCredentialsCount,
    apiErrorCount,
    dispatchFailureCount,
    degradedReasons,
    decisions,
    dispatchedCount: dispatched.length,
  };
}

export default {
  async scheduled(_controller, env, ctx) {
    ctx.waitUntil(
      runSchedulerTick(env).then((report) => {
        console.log(JSON.stringify(report));
      }),
    );
  },
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname === "/health") {
      return new Response(JSON.stringify({ ok: true, service: "rtz-cloud-scheduler", mode: "cron_only" }), {
        headers: { "content-type": "application/json" },
      });
    }
    if (url.pathname === "/dry-run") {
      const report = await runSchedulerTick(env, { dryRun: true });
      return new Response(JSON.stringify(report, null, 2), {
        headers: { "content-type": "application/json" },
      });
    }
    return new Response("Not Found", { status: 404 });
  },
};
