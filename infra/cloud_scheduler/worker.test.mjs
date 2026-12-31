// Copyright 2026 Race to Zero contributors
// SPDX-License-Identifier: Apache-2.0
import assert from "node:assert/strict";
import test from "node:test";
import {
  ALLOWED_DISPATCHES,
  CLEARANCE_URL,
  ENGINE_REPO,
  FLAGSHIP_REPO,
  LIVE_ACTIVITY_URL,
  runSchedulerTick,
} from "./worker.js";

function jsonRes(body, status = 200) {
  return new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json" } });
}

test("dispatches AutoMod, sync-discussions on embedded-clearance race, watchdog, sweeper, and queue drain", async () => {
  const nowMs = Date.parse("2026-12-31T14:00:00Z");
  const dispatched = [];
  const fetchImpl = async (url, init = {}) => {
    if (init.method === "POST" && url.endsWith("/dispatches")) {
      dispatched.push(url);
      return new Response(null, { status: 204 });
    }
    if (url === CLEARANCE_URL) {
      return jsonRes({ last_scan_utc: "2026-12-31T13:40:00Z", coverage_complete: true });
    }
    if (url === LIVE_ACTIVITY_URL) {
      // synced_utc fresh, embedded last_scan_utc behind authoritative clearance!
      return jsonRes({
        synced_utc: "2026-12-31T13:55:00Z",
        moderation_freshness: { state: "fresh", last_scan_utc: "2026-12-31T13:20:00Z" },
      });
    }
    if (url.includes("/pulls?state=open")) return jsonRes([{ number: 1 }]);
    if (url.includes("/contents/queue/pending")) return jsonRes([{ name: "pr-42.json" }]);
    if (url.includes("/runs?per_page=1")) {
      return jsonRes({ workflow_runs: [{ status: "completed", conclusion: "success", created_at: "2026-12-31T12:00:00Z" }] });
    }
    return jsonRes({}, 404);
  };

  const report = await runSchedulerTick(
    { RTZ_FLAGSHIP_ACTIONS_TOKEN: "tok-f", RTZ_ENGINE_ACTIONS_TOKEN: "tok-e" },
    { fetchImpl, nowMs },
  );
  assert.equal(report.ok, true);
  assert.equal(report.status, "healthy");
  assert.equal(report.missingCredentialsCount, 0);
  assert.equal(report.apiErrorCount, 0);
  assert.equal(report.dispatchFailureCount, 0);
  assert.equal(report.embeddedClearanceBehind, true);
  assert.equal(report.dispatchedCount, 5);
  assert.ok(dispatched.some((u) => u.includes(`${FLAGSHIP_REPO}/actions/workflows/automod.yml/dispatches`)));
  assert.ok(dispatched.some((u) => u.includes(`${ENGINE_REPO}/actions/workflows/sync-discussions.yml/dispatches`)));
  assert.ok(dispatched.some((u) => u.includes(`${ENGINE_REPO}/actions/workflows/freshness-watchdog.yml/dispatches`)));
  assert.ok(dispatched.some((u) => u.includes(`${FLAGSHIP_REPO}/actions/workflows/sweep-open-prs.yml/dispatches`)));
  assert.ok(dispatched.some((u) => u.includes(`${FLAGSHIP_REPO}/actions/workflows/publish-queue-drain.yml/dispatches`)));
});

test("skips active runs, respects cooldown, and dispatches nothing when fresh", async () => {
  const nowMs = Date.parse("2026-12-31T14:00:00Z");
  const dispatched = [];
  const fetchImpl = async (url, init = {}) => {
    if (init.method === "POST") {
      dispatched.push(url);
      return new Response(null, { status: 204 });
    }
    if (url === CLEARANCE_URL) {
      return jsonRes({ last_scan_utc: "2026-12-31T13:55:00Z", coverage_complete: true });
    }
    if (url === LIVE_ACTIVITY_URL) {
      return jsonRes({
        synced_utc: "2026-12-31T13:56:00Z",
        moderation_freshness: { state: "fresh", last_scan_utc: "2026-12-31T13:55:00Z" },
      });
    }
    if (url.includes("/pulls?state=open")) return jsonRes([]);
    if (url.includes("/contents/queue/pending")) return jsonRes([]);
    if (url.includes("/runs?per_page=1")) {
      return jsonRes({ workflow_runs: [{ status: "in_progress", created_at: "2026-12-31T13:59:00Z" }] });
    }
    return jsonRes({}, 404);
  };

  const report = await runSchedulerTick(
    { RTZ_FLAGSHIP_ACTIONS_TOKEN: "tok-f", RTZ_ENGINE_ACTIONS_TOKEN: "tok-e" },
    { fetchImpl, nowMs },
  );
  assert.equal(report.dispatchedCount, 0);
  assert.equal(dispatched.length, 0);
});

test("allowlist restricts dispatches strictly to the 5 maintenance workflows", () => {
  assert.equal(ALLOWED_DISPATCHES.size, 5);
  assert.equal(ALLOWED_DISPATCHES.has(`${FLAGSHIP_REPO}/verify-and-publish.yml`), false);
  assert.equal(ALLOWED_DISPATCHES.has(`${ENGINE_REPO}/publish-competition-data.yml`), false);
});

test("reports missing_credentials, api_error, and dispatch_failed truthfully", async () => {
  const nowMs = Date.parse("2026-12-31T14:00:00Z");

  // 1. Missing credentials
  const missRes = await runSchedulerTick({}, {
    nowMs,
    fetchImpl: async (url) => {
      if (url === CLEARANCE_URL) return jsonRes({ last_scan_utc: "2026-12-31T13:00:00Z", coverage_complete: true });
      if (url === LIVE_ACTIVITY_URL) return jsonRes({ synced_utc: "2026-12-31T13:55:00Z", moderation_freshness: { last_scan_utc: "2026-12-31T13:00:00Z" } });
      return jsonRes({ workflow_runs: [] });
    },
  });
  assert.equal(missRes.ok, false);
  assert.equal(missRes.status, "missing_credentials");
  assert.ok(missRes.missingCredentialsCount >= 1);

  // 2. API error
  const apiRes = await runSchedulerTick(
    { RTZ_FLAGSHIP_ACTIONS_TOKEN: "tok-f", RTZ_ENGINE_ACTIONS_TOKEN: "tok-e" },
    {
      nowMs,
      fetchImpl: async (url) => {
        if (url === CLEARANCE_URL) return jsonRes({}, 503);
        if (url === LIVE_ACTIVITY_URL) return jsonRes({ synced_utc: "2026-12-31T13:55:00Z" });
        if (url.includes("/pulls?state=open")) return jsonRes([]);
        if (url.includes("/contents/queue/pending")) return jsonRes([]);
        return jsonRes({ workflow_runs: [{ status: "in_progress", created_at: "2026-12-31T13:59:00Z" }] });
      },
    },
  );
  assert.equal(apiRes.ok, false);
  assert.equal(apiRes.status, "api_error");
  assert.ok(apiRes.apiErrorCount >= 1);

  // 3. Dispatch failed
  const dispRes = await runSchedulerTick(
    { RTZ_FLAGSHIP_ACTIONS_TOKEN: "tok-f", RTZ_ENGINE_ACTIONS_TOKEN: "tok-e" },
    {
      nowMs,
      fetchImpl: async (url, init = {}) => {
        if (init.method === "POST") return jsonRes({ error: "forbidden" }, 403);
        if (url === CLEARANCE_URL) return jsonRes({ last_scan_utc: "2026-12-31T13:00:00Z", coverage_complete: true });
        if (url === LIVE_ACTIVITY_URL) return jsonRes({ synced_utc: "2026-12-31T13:55:00Z", moderation_freshness: { last_scan_utc: "2026-12-31T13:00:00Z" } });
        if (url.includes("/pulls?state=open")) return jsonRes([]);
        if (url.includes("/contents/queue/pending")) return jsonRes([]);
        return jsonRes({ workflow_runs: [{ status: "completed", created_at: "2026-12-31T12:00:00Z" }] });
      },
    },
  );
  assert.equal(dispRes.ok, false);
  assert.equal(dispRes.status, "dispatch_failed");
  assert.ok(dispRes.dispatchFailureCount >= 1);
});
