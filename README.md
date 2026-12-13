# ARR-2026-42P4AG8WSV9818ZN v1 — Verification & Artifact Summary

- **Canonical PDF SHA-256:** `33da9cfaab07f52d4f364e0863ca9e6d58d5374a32d800c183ba0932568298f0`
- **GitHub MIT Repository (`v1.0.0`):** https://github.com/lluiseriksson/qcd-su3-gap-and-3d-monopole-crystal-lean4
- **Companion Papers:** `ARR-2026-4A9TXTTCS18BWV2A` (resolves Open Problem 2) and `ARR-2026-211HGS5FG89JF8SQ` (resolves Open Problem 3 for QCD SU(3)).
- **Lean 4.36.0 (single toolchain):** `Sun` + `ThreeCube` fresh build (6,484 jobs, 0 warnings); 300/300 audited declarations (135 new across 17 modules: 299 using `[propext, Classical.choice, Quot.sound]`, `Sun.Envelope3D.frustration_4d_abelian` axiom-free); 0 forbidden tokens.
- **Zero-Float Exact Python:** `src/python/verify_zero_float.py` 95/95 PASS, `AST=(0,0,0)` (incl. full `(Z/4)^3` and `(Z/8)^3` lattices); `pytest -W error tests/` 30/30 PASS.
- **Dual-Provider Blind Audits (0 UMOs):** Google/gemini-4-neon (`8.50/10`, `accept`) + Anthropic/claude-fable-5-2 (`7.40/10`, `minor_revision`; non-material title/intro polishes incorporated into canonical PDF); mean `7.95/10` (`8*`).
- **Scope Honesty:** Finite-cube and finite-lattice results only; continuum limit, mass gap, and Clay Yang-Mills remain OPEN.
