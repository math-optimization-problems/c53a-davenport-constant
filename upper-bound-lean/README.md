# Normalized Davenport Constant of $C_n^3$: Upper Bound ($C_{53} \le 229/71$)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of the uniform upper bound

$$3 \le C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1} \le \frac{229}{71} < \frac{461}{142} < 4$$

for `teorth/optimizationproblems` constant `53a` (maintained by Damek Davis, Paata Ivanisvili, and Terence Tao: [constants/53a.html](https://teorth.github.io/optimizationproblems/constants/53a.html)).

Numerically, $229/71 \approx 3.225352$ (strictly $< 3.225353$), improving the prior unstarred upper bound $461/142 \approx 3.246479$ (`[Hou2026-53a-v2]`, Anders Houlberg, 2026) by $3/142 \approx 0.021127$ (about $8.57\%$ of the gap between $461/142$ and $3$). The catalog also lists a tighter starred entry $16/5 = 3.2^*$ (`[Ye2026-53a-v2]`, marked `*` for limited independent verification under the catalog convention). The present formalization is `unreviewed`.

## Main Statements

Theorems in namespace `Constant53` matched between `Challenge.lean` and `Solution.lean`:

- `Constant53.c53_lower_bound : (3 : ℝ) ≤ Constant53.C53`
- `Constant53.c53_le_229_div_71 : Constant53.C53 ≤ 229 / 71`
- `Constant53.c53_lt_461_div_142 : Constant53.C53 < 461 / 142`
- `Constant53.c53_upper_bound : Constant53.C53 ≤ 4`

`Solution.lean` and all imported `DavenportC53` modules contain zero `sorry`, `native_decide`, or `set_option`, and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. `Challenge.lean` intentionally keeps four `sorry` placeholders for Comparator signature matching (external checking via Comparator is configured in `comparator.json` and is not executed by `lake build`).

## Proof Architecture

### Reused base modules and upstream licenses (12 files)

Twelve base modules are inherited from the MIT-licensed developments of Chucheng Xiang (`[Xiang2026]`, `xccElephant/davenport-c53-lean`, $C_{53} \le 56/17$) and Anders Houlberg (`[Hou2026-53a-v2]`, `joangorting/ainders-davenport-c3-palomar-53a`, $C_{53} \le 461/142$), with `TwoPack.lean` and `SteinitzTwoPack.lean` formalizing Eriksson (2026) (`[Eri53a2026]`, no code copied from `lluiseriksson/davenport-c53-steinitz`):

- `DavenportC53/Statement.lean` — `Constant53.davenportConstant`, `Constant53.normalizedDavenport`, and `Constant53.C53` (inherited MIT header from `joangorting/ainders-davenport-c3-palomar-53a`; definitions adapted from Formal Conjectures PR #9075 under Apache-2.0 — see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)).
- `DavenportC53/Defs.lean`, `GroupRingOlson.lean`, `FreezeSchmid.lean`, `DoubleDavenport.lean`, `HanZhang.lean`, `SmallPrimes.lean`, `Telescoping.lean` — seven modules ported from Chucheng Xiang's `xccElephant/davenport-c53-lean` (MIT): group-ring nilpotency over $\mathbb{F}_p[C_p^3]$, multiwise Davenport constants $D_k(C_p^3)$, small-prime linear bounds for $p = 2, 3$ (`DavenportC53.kDavenport_two_linear`, `DavenportC53.kDavenport_three_linear`), and prime-factor telescoping.
- `DavenportC53/ReiherSq.lean` — Anders Houlberg's MIT module (`joangorting/ainders-davenport-c3-palomar-53a`) for Chevalley–Warning / Olson mod-$p$ length counts in $C_p^2$.
- `DavenportC53/TwoPack.lean`, `SteinitzTwoPack.lean` — Anders Houlberg's MIT formalization of Lemmas 3.1–3.2 and Theorem 3.3 of Eriksson (2026) (two-pack Steinitz-exchange interpolation for short zero-sum constants $s_{\le L}(C_p^3)$; headers preserve `Copyright (c) 2026 Lluís Eriksson, Anders Houlberg`).
- `DavenportC53/MatroidUnion.lean` — Anders Houlberg's MIT module for Edmonds matroid-partition theorem and rank-three $\Phi_2$-packing helpers.

Earlier finite search tables (`EtaFiveCert`, `EtaSevenCert*`) are not included; finite kernel-reduced checks remain in two places: (i) exhaustive admissible fiber-count 5-tuple and composition checks in `SmallPrimeFive40.lean` (`PureNatCertFive` and `FiberCompositions`), and (ii) the 945 divisor-case comparisons in `Global229.lean`.

### New Modules (8 files)

1. **`DavenportC53/J5Core.lean` & `DavenportC53/J5QuadricBlock.lean`**: Set up the degree-$\le 4$ monomial basis (35 coordinates) and degree-$\le 2$ monomial basis (10 coordinates) on $(\mathbb{Z}/p\mathbb{Z})^3$ and connect linear dependence in the $J^5$ quotient of the group algebra $\mathbb{F}_p[C_p^3]$ to vanishing of degree-$\le 4$ polynomials.
2. **`DavenportC53/J5Rank9Quadric.lean` & `DavenportC53/J5Rank9CoordFree.lean`**: Under the zero-sum-free, size ($|A| \ge 8p - 5$), disjoint-rank-9 ($B_1, B_2 \subseteq A$), and span hypotheses of `exists_j5_block_of_rank9` (odd prime $p \ge 5$), construct weights on singleton and cross-pair two-element subsets whose total weight is 1 and whose moments of degrees 1–4 vanish.
3. **`DavenportC53/Rank78Support.lean`**: Proves conditional support bounds for large configurations arising in the zero-sum-free case ($|A| \ge 8p - 5$): support size $\le p + 3$ when degree-$\le 2$ evaluation rank is $\le 7$, and $\le 2p + 4$ when rank is $\le 8$.
4. **`DavenportC53/SmallPrimeFive40.lean`**: Combines discrete Fourier/Parseval identities over $(\mathbb{Z}/5\mathbb{Z})^3$ with exhaustive kernel-reduced finite verification in section `PureNatCertFive` (`checkP5N0_45` and `checkP5N0_40`, proved via 26 `by rfl` lemmas `chk45_0`–`chk45_12` and `chk40_0`–`chk40_12` over admissible fiber-count 5-tuples bounding the weighted scores `p5Score45` and `p5Score40`) and in section `FiberCompositions` (`chkComp1_mem`–`chkComp6_mem` and `chkComp1_snd`–`chkComp6_snd` via `by rfl`), proving $\eta(C_5^3) \le 45$ and $s_{\le 6}(C_5^3) \le 40$ and yielding `DavenportC53.kDavenport_five_linear_15` ($D_k(C_5^3) \le 5k + 15$ for all $k \ge 1$, i.e. $A(5) = 15$, $c(5) = 7$).
5. **`DavenportC53/J5MatroidReserve.lean`**: Combines `exists_j5_block_of_rank9`, `Rank78Support`, Edmonds matroid-union peeling, and Steinitz reserve exchange to prove:
   - for $p = 7$: $s_{\le 9}(C_7^3) \le 69$, $s_{\le 8}(C_7^3) \le 86$, $\eta(C_7^3) \le 93$, and `DavenportC53.kDavenport_seven_linear_29` ($D_k(C_7^3) \le 7k + 29$ for $k \ge 8$, $A(7) = 29$, $c(7) = 17$);
   - for $p = 11$: $s_{\le 15}(C_{11}^3) \le 111$, $s_{\le 14}(C_{11}^3) \le 125$, $s_{\le 13}(C_{11}^3) \le 138$, and `DavenportC53.kDavenport_eleven_linear_52` ($D_k(C_{11}^3) \le 11k + 52$ for $k \ge 10$, $A(11) = 52$, $c(11) = 32$).
6. **`DavenportC53/Global229.lean`**: Derives `DavenportC53.kDavenport_thirteen_linear_69` ($k \ge 10$, $A(13) = 69$, $c(13) = 45$) and `DavenportC53.kDavenport_seventeen_linear_94` ($k \ge 11$, $A(17) = 94$, $c(17) = 62$) from Steinitz two-pack bounds. Proves the universal prime-power peeling step for every prime-power factor $p^a \ge 23$, whose ratio $3 + 247/(54 \cdot 23) = 3973/1242 \approx 3.198873$ lies strictly below $229/71$. The finite `decide` check covers 945 divisors of $2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19$ containing a prime factor at least 5 (15 divisors with no such factor return `true` immediately); the remaining $2^a 3^b$ cases are handled separately, closing `DavenportC53.C53_ge_three`, `DavenportC53.C53_le_229_div_71`, `DavenportC53.C53_lt_461_div_142`, and `DavenportC53.C53_le_four`.

## Scope & Limitations

- The upper bound $C_{53} \le 229/71$ is tight within our parameter tuple $(A(5), A(7), A(11), A(13), A(17)) = (15, 29, 52, 69, 94)$ at $n = 143 = 11 \cdot 13$, where the estimate gives $D(C_{143}^3) \le 459$ and $(459 - 1)/(143 - 1) = 458/142 = 229/71$ (not a claim of equality for the true Davenport constant).
- Reaching the starred entry $16/5 = 3.2^*$ (`[Ye2026-53a-v2]`) is beyond the current parameter tuple, for which $n = 143$ is the bottleneck.
- For Comparator compatibility, `Challenge.lean` and `DavenportC53/Statement.lean` replace `by omega` inside `Constant53.normalizedDavenport` with the explicit proof term `Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)` so both modules export identical auxiliary declarations.

## Building

```bash
lake exe cache get
lake build
```

`SHA256SUMS.txt` records SHA-256 digests (LF line endings) for all tracked files in this directory other than `SHA256SUMS.txt` itself.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This package is released under the root [MIT License](../LICENSE). Third-party MIT notices and the Apache-2.0 license for the definitions and challenge statements adapted from Formal Conjectures PR #9075 are recorded in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).
