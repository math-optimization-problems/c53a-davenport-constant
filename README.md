# Normalized Davenport Constant of $C_n^3$: Upper Bound ($C_{53} \le 229/71$)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of a uniform upper bound on the normalized rank-three Davenport constant $C_{53} := \sup_{n \ge 2} (D(C_n^3) - 1)/(n - 1)$ ([`teorth/optimizationproblems` constant `53a`](https://teorth.github.io/optimizationproblems/constants/53a.html), maintained by Damek Davis, Paata Ivanisvili, and Terence Tao).

## Contents

| Directory | Bound | Main Theorems | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $3 \le C_{53} \le 229/71 < 461/142$ ($229/71 \approx 3.225352 < 3.225353$) | `Constant53.c53_lower_bound`, `Constant53.c53_le_229_div_71`, `Constant53.c53_lt_461_div_142`, `Constant53.c53_upper_bound` | `upper-bound-lean/comparator.json` |

This lowers the prior unstarred upper bound $461/142 \approx 3.246479$ (`[Hou2026-53a-v2]`, Anders Houlberg, 2026) by $3/142 \approx 0.021127$ (about $8.57\%$ of the gap to $3$). It supersedes the author's earlier `1679/434` formalization in this repository. The catalog also lists a tighter starred entry $16/5 = 3.2^*$ (`[Ye2026-53a-v2]`, marked `*` for limited independent verification under the catalog convention); the present formalization is `unreviewed`.

## Verification & Checksums

- `upper-bound-lean/Solution.lean` and its imported `DavenportC53` modules contain zero `sorry`, `native_decide`, or `set_option`, and use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `upper-bound-lean/Challenge.lean` retains four intentional `sorry` placeholders for Comparator matching, and `upper-bound-lean/comparator.json` supplies the Comparator configuration.
- `SHA256SUMS.txt` lists SHA-256 digests (LF bytes) for tracked files at the repository root and under `upper-bound-lean/`.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under the [MIT License](LICENSE). Third-party MIT attributions and the Apache-2.0 terms for the Formal Conjectures PR #9075 definitions and statements are listed in [upper-bound-lean/THIRD_PARTY_NOTICES.md](upper-bound-lean/THIRD_PARTY_NOTICES.md).
