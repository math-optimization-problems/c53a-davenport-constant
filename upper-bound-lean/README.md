# Exact Rational Upper Bound on the Normalized Davenport Constant of $C_n^3$ (`C_53a`)

**Author:** G. Du  
**Target Constant:** [`teorth/optimizationproblems` Constant `53a`](https://teorth.github.io/optimizationproblems/constants/53a.html)  
**Main Theorem:** `C53a.c53a_davenport_upper_bound` (`Solution.lean`)  
**Toolchain:** Lean 4.36.0 + Mathlib `v4.36.0` (no direct dependencies beyond Mathlib)  
**Axiom Footprint:** Uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no additional axioms, and no `sorry`, `set_option`, or `native_decide` in `Solution.lean` or its proof imports (`Challenge.lean` retains the Comparator placeholder `sorry`).

---

## Main Result

Let $D(C_n^3)$ denote the Davenport constant of the rank-3 finite abelian group $C_n^3 = (\mathbb{Z}/n\mathbb{Z})^3$: the smallest positive integer $d$ such that every sequence (multiset) of length at least $d$ over $C_n^3$ contains a non-empty zero-sum subsequence. Define the uniform normalized constant (`teorth/optimizationproblems` constant `53a`) by
$$
C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}.
$$

For every integer $n \ge 2$, we prove:
$$
3n - 2 \;\le\; D(C_n^3) \;\le\; \frac{1679\,n - 377\,Q(n) - 868}{434},
$$
where $Q(n) = p_{\max}(n)^{v_{p_{\max}(n)}(n)} \ge 2$ is the primary component associated with the largest prime factor of $n$ (note that this differs from the largest prime-power divisor $\max_{p^a \mid n} p^a$, e.g. $Q(24) = 3$). In particular, for all $n \ge 2$,
$$
434\,(D(C_n^3) - 1) \;\le\; 1679\,(n - 1),
$$
and therefore
$$
3 \;\le\; C_{53} \;\le\; \frac{1679}{434} \approx 3.86866359 \;<\; \frac{38687}{10000} \;<\; 4.
$$

This lowers the prior unstarred upper bound $C_{53} \le 4$ (`[Grinsztajn2026]`) by $57/434 \approx 0.1313$. It is not the sharpest upper bound in the table: tighter unrefereed starred candidates on `teorth/optimizationproblems` `constants/53a.md` include `[Xiang2026]` ($56/17 \approx 3.294118^*$) and `[Eri53a2026]` ($62/19 \approx 3.263158^*$).

---

## Architecture of the Formalization

| File | Role |
| :--- | :--- |
| `Challenge.lean` | Standalone problem statement (`HasZeroSum`, `davenport`, `normalizedRatios`, `C_53`, `TargetStatement`) using Mathlib definitions, with the Comparator placeholder `sorry`. |
| `C53a/Defs.lean` | Core definitions (`HasZeroSum`, `davenport`, `davenportK`, `HasZeroSumLe`, `HasZeroSumEq`, `maxPrimeFactor`, `maxPrimePow`). |
| `C53a/Elementary.lean` | Universal lower bound $D(C_n^3) \ge 3n-2$, multiplicative induction $D(C_{pm}^3) \le D_{D(C_m^3)}(C_p^3)$, variable-length peeling (`peel_step`, `peel_iter`), upper bound $D_k(C_2^3) \le 2k+3$ for $k \ge 2$, and `maxPrimePow` algebra. |
| `C53a/Olson.lean` | Group-ring nilpotency in $\mathbb{F}_p[C_{p^a}^r]$, Olson's theorem $D(C_{p^a}^3) = 3p^a - 2$ ($a \ge 1$), $\eta(C_p^2) \le 3p - 2$, Rónyai's theorem $s(C_p^2) \le 4p - 2$ ($p \ge 3$), the bound $s_{\le 2p-2}(C_p^3) \le 4p - 2$ ($p \ge 3$), and Bhowmik–Schlage-Puchta Lemma 2.1 $s_{\le (3p-1)/2}(C_p^3) \le 6p - 3$ ($p \ge 3$). |
| `C53a/Rank2Lift.lean` | Wang–Zhao's rank-2 short zero-sum theorem ($p \ge 3$, $3k \le 2p$) via binomial-basis polynomial interpolation, Bhowmik–Schlage-Puchta Lemma 2.2 hyperplane lifting ($l \ge 1$, $p \ge 3$), and origin/affine hyperplane multiplicity bounds ($M_{\mathrm{org}} = 3p - 3$, $M_{\mathrm{aff}} = 4p - 3$). |
| `C53a/LoomisWhitney.lean` | One-step doubling bound, existence of a spanning $\mathbb{F}_p^3$-basis inside any sequence of length $\ge 3p-2$ without short zero-sums, 3D Loomis–Whitney inequality $|A|^2 \le |\pi_0(A)||\pi_1(A)||\pi_2(A)|$, and discrete isoperimetric boundary expansion. |
| `C53a/FejerParseval.lean` | Real-valued Fourier orthogonality and Parseval identities, flat Fejér kernel spectral expansion (`fejer_parseval_step`), two-half zero-sum theorem, monotone `Nat` certificate checker `fejerCertOkL` (with 16-step binary-search `icbrt`), and closed-form infinite tail $\eta(C_p^3) \le 232p$ for all primes $p \ge 101$. |
| `C53a/Main.lean` | Run-length-encoded peeling verifier (`rleLocalOk`), prime-local bounds ($p = 2$ via `davenportK_two_le`; $3 \le p \le 37$ via `eta_rank3_of_rank2`, with two extra `fejerCertOkL` checks at $p = 29$; $41 \le p \le 97$ via `fejerCertOk`; $p \ge 101$ via `prime_local_bound_ge_101`), strong induction on $n / Q(n)$, and deduction of $C_{53} \le 1679 / 434$. |
| `Solution.lean` | Exports `C53a.c53a_davenport_upper_bound : C53a.TargetStatement` without importing `Challenge.lean`. |
| `audit_axioms.lean` | Type-checks the advertised theorem and prints axioms for each layer. |

---

## Building

```bash
lake build
lake env lean audit_axioms.lean
```

`SHA256SUMS.txt` records SHA-256 digests of all tracked files in `upper-bound-lean/`, excluding `SHA256SUMS.txt` itself.

## AI Assistance

Prepared with AI assistance.

---

## License

This project is licensed under [Apache-2.0](../LICENSE).
