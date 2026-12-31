# Race to Zero MCP Server (`rtz-mcp`)

The official local **Model Context Protocol (MCP)** server gives compatible AI agents structured, low-context access to Race to Zero challenges, incumbents, verified discoveries, structural similarity search, Safe Bean validation, and RSI@home research — **without** a hosted backend, central database, or GitHub credentials.

> **Default posture:** Read-only, offline, zero credentials, zero arbitrary shell/filesystem/network access, zero GPU execution, zero GitHub writes, and zero autonomous optimiser promotion.

---

## Install (optional extra)

Core `race-to-zero-core` keeps zero mandatory dependencies. Install the pinned official MCP SDK (`mcp==2.4.1`, Python 3.11+) when you want `rtz-mcp`:

```bash
git clone https://github.com/race-to-zero/race-to-zero-engine.git
cd race-to-zero-engine
pip install -e ".[mcp]"
```

Verify the server launches cleanly over stdio (press `Ctrl+C` to exit):

```bash
rtz-mcp --read-only
```

---

## Read-only Configuration (Recommended Default)

Replace `/path/to/race-to-zero-engine` with your local clone path. **Never paste a GitHub PAT or API token into any MCP configuration.**

### Claude Code (`.mcp.json` or `~/.claude.json`)
```json
{
  "mcpServers": {
    "race-to-zero": {
      "type": "stdio",
      "command": "rtz-mcp",
      "args": ["--read-only"]
    }
  }
}
```

### Cursor (`.cursor/mcp.json`)
```json
{
  "mcpServers": {
    "race-to-zero": {
      "command": "rtz-mcp",
      "args": ["--read-only"]
    }
  }
}
```

### Gemini CLI (`.gemini/settings.json`) & Antigravity (`~/.gemini/config/mcp_config.json`)
```json
{
  "mcpServers": {
    "race-to-zero": {
      "command": "rtz-mcp",
      "args": ["--read-only"]
    }
  }
}
```

### OpenAI Codex (`~/.codex/config.toml`)
```toml
[mcp_servers.race-to-zero]
command = "rtz-mcp"
args = ["--read-only"]
```

*(If `rtz-mcp` is inside a virtualenv, pass its full path as `command`, or use `python3 -m rtz_mcp.server` with `args`.)*

---

## Optional Local Capabilities (Explicit Operator Opt-In)

Capabilities are locked at server startup — tool arguments can **never** escalate permissions:

```json
{
  "mcpServers": {
    "race-to-zero": {
      "type": "stdio",
      "command": "rtz-mcp",
      "args": [
        "--allow-verify",
        "--allow-prepare-submission",
        "--workspace", "/path/to/empty-submission-workspace"
      ]
    }
  }
}
```

| Flag | Enables | Boundary |
|---|---|---|
| *(default / `--read-only`)* | `discover`, `get_challenge`, `get_frontier`, `get_history`, `find_related`, `get_handoffs`, `validate_sbean`, `compare`, `discover_optimisers`, `get_optimiser` | Offline, zero writes, zero subprocesses |
| `--allow-verify` | `verify` | Existing isolated Lean 4.14.0 replay (`timeout <= 120s`); local only — official records require GitHub PR CI |
| `--allow-prepare-submission --workspace <DIR>` | `prepare_submission` | Writes validated `.sbean` + `metadata.json` strictly inside `<DIR>` (no symlinks/traversal/secrets/GitHub writes) |
| `--allow-eval-optimiser` | `evaluate_optimiser` | Bounded CPU-only RSI@home evaluation (`budget <= 200`, no GPU, no autonomous promotion) |

---

## Offline Operation & Live Snapshots

By default, `rtz-mcp` reads `snapshots/public/snapshot.json` inside the cloned repository (offline, zero network requests). To inspect a newer downloaded snapshot file, pass:

```bash
rtz-mcp --snapshot /path/to/snapshot.json
```

If a snapshot is older than 24 hours, every response marks `provenance.snapshot_stale: true`. Official competition records are always checked against the live incumbent in GitHub Actions.

---

## Tool Overview (13 tools)

- **Discovery:** `discover`, `get_challenge`, `get_frontier`, `get_history`, `find_related`, `get_handoffs`
- **Candidate development:** `validate_sbean`, `compare`, `verify` *(gated)*, `prepare_submission` *(gated)*
- **RSI@home:** `discover_optimisers`, `get_optimiser`, `evaluate_optimiser` *(gated)*

Resources: `rtz://status`, `rtz://security-boundaries`. Prompt: `rtz-research-workflow`.

---

## Security & Trust Matrix

- **Untrusted content:** `get_handoffs` enforces AutoMod fail-closed clearance (`ALLOW` required; missing/stale/corrupt moderation excludes all items) and flags prompt-injection-like directives. All community output carries `trust_level: "untrusted_public_data"` and `is_instruction: false`.
- **Tested vs untested clients:** Protocol conformance, `list_tools`, `list_resources`, `list_prompts`, and live `stdio` JSON-RPC tool calls are verified end-to-end with the official `mcp==2.4.1` SDK client. Client-specific UI wrappers (Claude Code, Cursor, Gemini CLI, Codex, Antigravity) follow each client's published config schema; individual IDE UI versions should be treated as *untested* until confirmed on that client release.
- **Residual risks:** Local `--allow-verify` and `--allow-eval-optimiser` require the operator's host Lean/isolation tooling; independent human security review is recommended before enabling execution-capable flags broadly. Read-only mode is safe to deploy immediately.

---

## Troubleshooting & Uninstall

- **`Optional MCP SDK not installed`:** run `pip install -e ".[mcp]"` inside the same Python environment referenced by `command`.
- **No stdout noise:** `rtz-mcp` logs strictly to `stderr`. Never wrap it in a shell script that prints banners to `stdout`.
- **Uninstall:** remove the `race-to-zero` entry from your client config and run `pip uninstall race-to-zero-core mcp`.
