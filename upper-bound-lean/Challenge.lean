module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Palomar Challenge: Exact Rational Upper Bound on the Davenport Constant of `C_n^3` (`C_53a`)

Formalization of `teorth/optimizationproblems` constant `53a`:

  C_53 := sup_{n ≥ 2} (D(C_n^3) - 1) / (n - 1),

where `D(C_n^3)` is the Davenport constant of the rank-3 finite abelian group `(ℤ/nℤ)^3`.
Target inequality:

  C_53 ≤ 1679 / 434  (≈ 3.86866359 < 38687 / 10000 < 4).

This file states the definitions and target statement (with a `sorry` placeholder for
Comparator verification); the proof in `Solution.lean` uses only Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace C53a

/-- A multiset over an additive abelian group `G` has a non-empty zero-sum submultiset. -/
def HasZeroSum {G : Type*} [AddCommGroup G] (s : Multiset G) : Prop :=
  ∃ t : Multiset G, t ≤ s ∧ t ≠ 0 ∧ t.sum = 0

/-- The Davenport constant `D(C_n^3)` of `(ℤ/nℤ)^3`: the smallest `d : ℕ` such that every
multiset over `Fin 3 → ZMod n` of cardinality at least `d` contains a non-empty zero-sum
submultiset. -/
noncomputable def davenport (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasZeroSum s}

/-- The set of normalized rank-3 Davenport ratios `(D(C_n^3) - 1) / (n - 1)` for `n ≥ 2`. -/
def normalizedRatios : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = ((davenport n : ℝ) - 1) / ((n : ℝ) - 1)}

/-- The `teorth/optimizationproblems` constant `C_53` (`53a`):
`sup_{n ≥ 2} (D(C_n^3) - 1) / (n - 1)`. -/
noncomputable def C_53 : ℝ :=
  sSup normalizedRatios

/-- Principal statement:
1. Universal lower bound `3 * n - 2 ≤ davenport n` for all `n ≥ 2` (certifying non-degeneracy);
2. Universal pointwise upper bound `434 * (davenport n - 1) ≤ 1679 * (n - 1)` for all `n ≥ 2`;
3. Boundedness above of `normalizedRatios`, lower bound `3 ≤ C_53`, and the exact
   rational upper bound `C_53 ≤ 1679 / 434 < 38687 / 10000 < 4`. -/
abbrev TargetStatement : Prop :=
  (∀ n : ℕ, 2 ≤ n → 3 * n - 2 ≤ davenport n) ∧
  (∀ n : ℕ, 2 ≤ n → 434 * (davenport n - 1) ≤ 1679 * (n - 1)) ∧
  BddAbove normalizedRatios ∧
  (3 : ℝ) ≤ C_53 ∧
  C_53 ≤ (1679 : ℝ) / (434 : ℝ) ∧
  C_53 < (38687 : ℝ) / (10000 : ℝ) ∧
  C_53 < (4 : ℝ)

/-- Comparator target. -/
theorem c53a_davenport_upper_bound : TargetStatement := by
  sorry

end C53a
