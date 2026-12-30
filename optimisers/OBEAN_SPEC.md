# Retired: `.obean` v1 → `.sbean` v2 (`#@kind opt`)

The legacy `.obean` v1 profile and **MetaBean** branding have been retired and consolidated into Safe Bean v2 (**`.sbean` `#@kind opt`**) under **RSI@home**.

- **Canonical specification:** [`checkers/bean/SBEAN_SPEC.md`](../checkers/bean/SBEAN_SPEC.md)
- **Canonical interpreter & legacy migrator:** [`optimisers/obean.py`](obean.py) (`migrate_obean_to_sbean_opt(...)`, `SbeanOptimiser`)
- **RSI@home Alpha race contracts (`OPT-01`..`OPT-05`):** [`challenges/rsi_at_home/contracts.json`](../challenges/rsi_at_home/contracts.json)

Historical `.obean` v1 documents remain readable strictly through the explicit migration helper (`allow_legacy_obean=True`); new submissions MUST use `.sbean` v2 (`#@kind opt`) targeting `OPT-01`..`OPT-05`.
