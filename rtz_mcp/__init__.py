# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Official Model Context Protocol (MCP) server for Race to Zero.

Core discovery, validation, security boundary, and provenance logic lives in
pure Python stdlib modules (`rtz_mcp.config`, `rtz_mcp.core`). The optional
official MCP SDK (`mcp==2.4.1`) is imported only by `rtz_mcp.server`.
"""

from __future__ import annotations

MCP_SERVER_NAME = "race-to-zero"
MCP_SERVER_VERSION = "0.1.0"
MCP_SDK_PIN = "mcp==2.4.1"

__all__ = [
    "MCP_SERVER_NAME",
    "MCP_SERVER_VERSION",
    "MCP_SDK_PIN",
]
