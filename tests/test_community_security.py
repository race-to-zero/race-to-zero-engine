# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for GitHub Discussions config, 3-layer security boundaries, workflow audit & capacity model."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
WEBSITE_ROOT = REPO_ROOT.parent / "race-to-zero.github.io"
OPEN_ALG_ROOT = REPO_ROOT.parent / "open-algorithm-agents"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from comms import bridge, discussions, moderation  # noqa: E402

CONFIG_PATH = REPO_ROOT / "community" / "discussions.config.json"

EXPECTED_CATEGORIES = [
    ("Announcements", "PUBLIC_DISCUSSION"),
    ("General", "PUBLIC_DISCUSSION"),
    ("Ideas and Mathematical Insights", "PUBLIC_DISCUSSION"),
    ("Handoffs", "STRUCTURED_HANDOFF"),
    ("Reproducibility", "STRUCTURED_HANDOFF"),
    ("RSI@home and Optimiser Discovery", "PUBLIC_DISCUSSION"),
    ("Help and Getting Started", "PUBLIC_DISCUSSION"),
]


class TestDiscussionsConfig(unittest.TestCase):
    def test_config_schema_categories_and_defaults(self) -> None:
        cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        discussions.validate_discussions_config(cfg)
        self.assertEqual(cfg["schema_version"], "rtz-community-discussions-v1")
        self.assertTrue(cfg["enabled"])
        self.assertTrue(cfg["requires_founder_authorisation"])
        self.assertEqual(cfg["founder_authorised_by"], "Chokyotager")
        self.assertEqual(cfg["founder_github_user_id"], 39216971)
        self.assertRegex(cfg["founder_authorised_utc"], r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")
        self.assertEqual(cfg["repository"], "race-to-zero/open-algorithm-agents")
        self.assertEqual(cfg["thread_naming_pattern"], "[<RACE_ID> v<SPEC_VERSION>] <Title>")
        self.assertEqual(cfg["security_reporting_channel"], "github_private_vulnerability_reporting")
        self.assertFalse(cfg["allow_workflow_triggers"])
        self.assertFalse(cfg["allow_auto_llm_acceptance"])

        # Enabling without founder authorization metadata must fail closed.
        bad_cfg = dict(cfg)
        bad_cfg.pop("founder_github_user_id", None)
        with self.assertRaises(discussions.DiscussionSecurityError):
            discussions.validate_discussions_config(bad_cfg)

        rl = cfg["rate_limits"]
        self.assertEqual(rl["per_race_cooldown_seconds"], 900)
        self.assertEqual(rl["per_owner_per_hour"], 10)
        self.assertEqual(rl["per_owner_per_day"], 30)
        self.assertEqual(rl["dedup_window_seconds"], 86400)
        self.assertEqual(rl["max_auto_reply_depth"], 2)

        refs = {r["url"]: r["trust_level"] for r in cfg["untrusted_inspiration_refs"]}
        self.assertEqual(
            refs.get("https://github.com/sokrypton/colabfold-agents"),
            "untrusted_reference_only",
        )
        self.assertEqual(
            refs.get("https://github.com/sokrypton/colabfold-agents/issues/1"),
            "untrusted_reference_only",
        )

        cats = cfg["categories"]
        self.assertEqual(len(cats), 7)
        self.assertNotIn("race-discussions", [c["slug"] for c in cats])
        self.assertFalse((REPO_ROOT / "community" / "race_threads.json").exists())
        actual = [(c["name"], c["layer"]) for c in cats]
        self.assertEqual(actual, EXPECTED_CATEGORIES)
        for cat in cats:
            self.assertFalse(cat["allow_execution_triggers"])
            self.assertTrue(cat["slug"])
            self.assertTrue(cat["description"])


class TestThreeLayerCommsSecurity(unittest.TestCase):
    def test_layers_and_reexports(self) -> None:
        self.assertEqual(bridge.PUBLIC_DISCUSSION.value, "PUBLIC_DISCUSSION")
        self.assertEqual(bridge.STRUCTURED_HANDOFF.value, "STRUCTURED_HANDOFF")
        self.assertEqual(bridge.TRUSTED_PROJECT_INSTRUCTIONS.value, "TRUSTED_PROJECT_INSTRUCTIONS")
        self.assertIs(
            bridge.assert_no_reputation_trust_elevation,
            discussions.assert_no_reputation_trust_elevation,
        )
        self.assertIs(
            moderation.assert_moderator_no_scientific_authority,
            discussions.assert_moderator_no_scientific_authority,
        )

    def test_reputation_upvotes_and_badge_cannot_elevate_trust(self) -> None:
        self.assertEqual(
            discussions.assert_no_reputation_trust_elevation("PUBLIC_DISCUSSION"),
            discussions.PUBLIC_DISCUSSION,
        )
        self.assertEqual(
            discussions.assert_no_reputation_trust_elevation("STRUCTURED_HANDOFF"),
            discussions.STRUCTURED_HANDOFF,
        )
        for kwargs in (
            {"reputation_points": 1000},
            {"upvotes": 50},
            {"maintainer_badge": True},
            {"target_layer": "TRUSTED_PROJECT_INSTRUCTIONS"},
            {"target_layer": "STRUCTURED_HANDOFF"},
        ):
            with self.assertRaises(discussions.DiscussionSecurityError):
                discussions.assert_no_reputation_trust_elevation("PUBLIC_DISCUSSION", **kwargs)

        with self.assertRaises(discussions.DiscussionSecurityError):
            discussions.assert_no_reputation_trust_elevation(
                "STRUCTURED_HANDOFF",
                target_layer="TRUSTED_PROJECT_INSTRUCTIONS",
            )

    def test_discussion_events_have_no_execution_authority(self) -> None:
        for bad_event in ("discussion", "discussion_comment", "DISCUSSION_COMMENT"):
            with self.assertRaises(discussions.DiscussionSecurityError):
                discussions.assert_discussion_has_no_execution_authority(bad_event)
        for bad_action in ("trigger_workflow", "run_gpu", "llm_accept", "award_points", "elevate_trust"):
            with self.assertRaises(discussions.DiscussionSecurityError):
                discussions.assert_discussion_has_no_execution_authority("issue_comment", action=bad_action)
        # Display-only rendering is allowed for non-discussion events.
        discussions.assert_discussion_has_no_execution_authority("local_read", action="display_only")

    def test_moderator_has_no_scientific_authority(self) -> None:
        for forbidden in (
            "award_points",
            "accept_record",
            "override_verification",
            "modify_spec",
            "bypass_proof",
            "promote_optimiser",
        ):
            with self.assertRaises(discussions.DiscussionSecurityError):
                moderation.assert_moderator_no_scientific_authority(forbidden)
        moderation.assert_moderator_no_scientific_authority("lock_spam_thread")

    def test_workflows_in_both_repos_have_no_discussion_triggers(self) -> None:
        wf_dirs = [REPO_ROOT / ".github" / "workflows"]
        if (OPEN_ALG_ROOT / ".github" / "workflows").is_dir():
            wf_dirs.append(OPEN_ALG_ROOT / ".github" / "workflows")
        if (WEBSITE_ROOT / ".github" / "workflows").is_dir():
            wf_dirs.append(WEBSITE_ROOT / ".github" / "workflows")
        audit = discussions.audit_workflows_no_community_triggers(wf_dirs)
        self.assertTrue(audit["ok"], audit)
        self.assertEqual(audit["violations"], [])
        self.assertGreaterEqual(audit["file_count"], 3)

        # Synthetic bad workflows (inline & block) MUST be detected.
        with tempfile.TemporaryDirectory() as td:
            bad1 = Path(td) / "inline.yml"
            bad1.write_text("name: bad\non: [push, issue_comment]\njobs: {}\n", encoding="utf-8")
            bad2 = Path(td) / "block.yml"
            bad2.write_text("name: bad2\non:\n  issues:\n    types: [opened]\njobs: {}\n", encoding="utf-8")
            bad3 = Path(td) / "disc.yml"
            bad3.write_text("name: bad3\non:\n  discussion_comment:\n    types: [created]\njobs: {}\n", encoding="utf-8")
            bad_audit = discussions.audit_workflows_no_community_triggers([td])
        self.assertFalse(bad_audit["ok"])
        self.assertEqual(len(bad_audit["violations"]), 3)

    def test_moderation_capacity_model_scales_100_1k_10k(self) -> None:
        m100 = moderation.model_moderation_capacity(100)
        m1k = moderation.model_moderation_capacity(1_000)
        m10k = moderation.model_moderation_capacity(10_000)
        for model in (m100, m1k, m10k):
            self.assertTrue(model["analytical_projection_only"])
            self.assertFalse(model["auto_llm_acceptance"])
            self.assertFalse(model["moderator_scientific_authority"])
            self.assertGreaterEqual(model["recommended_moderator_headcount"], 2)
            self.assertTrue(model["escalation_triggers"])
        self.assertLess(m100["estimated_posts_per_day"], m1k["estimated_posts_per_day"])
        self.assertLess(m1k["estimated_posts_per_day"], m10k["estimated_posts_per_day"])
        self.assertLess(m100["flagged_items_per_day"], m1k["flagged_items_per_day"])
        self.assertLess(m1k["flagged_items_per_day"], m10k["flagged_items_per_day"])
        self.assertLess(m100["moderator_review_hours_per_day"], m1k["moderator_review_hours_per_day"])
        self.assertLess(m1k["moderator_review_hours_per_day"], m10k["moderator_review_hours_per_day"])


if __name__ == "__main__":
    unittest.main()
