# Normalized Davenport Constant of $C_n^3$: Upper Bound (`C_53 <= 1679/434`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of a uniform upper bound on the normalized Davenport constant $C_{53} := \sup_{n \ge 2} (D(C_n^3) - 1)/(n - 1)$ ([`teorth/optimizationproblems` constant `53a`](https://teorth.github.io/optimizationproblems/constants/53a.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $3 \le C_{53} \le 1679/434 \approx 3.86866359$ | `C53a.c53a_davenport_upper_bound` | `upper-bound-lean/comparator.json` |

This lowers the prior unstarred upper bound $C_{53} \le 4$ (`[Grinsztajn2026]`) by $57/434 \approx 0.1313$. It is not the sharpest upper bound listed on `constants/53a.md`: tighter unrefereed starred candidates include `[Xiang2026]` ($56/17 \approx 3.294118^*$) and `[Eri53a2026]` ($62/19 \approx 3.263158^*$).

## Verification & Checksums

- The proof in `upper-bound-lean/Solution.lean` and its imports contains no `sorry`, `native_decide`, or `set_option`, and uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `upper-bound-lean/Challenge.lean` retains the intentional `sorry` placeholder for Comparator checking.
- `SHA256SUMS.txt` lists SHA-256 digests of all tracked files in the repository, excluding `SHA256SUMS.txt` itself (likewise inside `upper-bound-lean/`).

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [Apache-2.0](LICENSE).
