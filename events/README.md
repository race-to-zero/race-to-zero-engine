# Event Ledger (`events/`)

This directory stores append-only JSONL records consumed by `tools/scoring.py` and `tools/export_snapshot.py`.

## Files

- `ledger.jsonl` — **Production ledger.** Intentionally empty (zero events) while all 144 challenge families remain drafts and public competitive intake is paused. Never place test or simulated events here.
- `dev_fixtures.jsonl` — **Development-only fixture stream.** Every event carries `"fixture_mode": "development_only"` and `"is_fixture": true` using synthetic accounts (`900001` / `demo-alice` with two bird slots, `900002` / `demo-bob` with one slot). Used strictly to produce `snapshots/dev-fixtures/snapshot.json` and to exercise scoring, corrections, revocations, split-batch bundling, and GPU status states. Never publish dev fixtures to production `dist/`.

## Rules

- Every line must be strict JSON with no duplicate keys and a unique `event_id`.
- Production events are appended only after human review of pinned proof/benchmark receipts.
- Corrections and withdrawals are appended as linked reversal events; historical lines are never deleted or overwritten.
- Scores, record staircases, and contributor points are always recomputed deterministically from the full event stream.
