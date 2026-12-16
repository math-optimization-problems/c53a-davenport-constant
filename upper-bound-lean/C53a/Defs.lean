module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic


@[expose] public section

namespace C53a

def HasZeroSum {G : Type*} [AddCommGroup G] (s : Multiset G) : Prop :=
  ∃ t : Multiset G, t ≤ s ∧ t ≠ 0 ∧ t.sum = 0

noncomputable def davenport (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasZeroSum s}

def normalizedRatios : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = ((davenport n : ℝ) - 1) / ((n : ℝ) - 1)}

noncomputable def C_53 : ℝ :=
  sSup normalizedRatios

def HasKZeroSums {G : Type*} [AddCommGroup G] (s : Multiset G) (k : ℕ) : Prop :=
  ∃ ts : Fin k → Multiset G,
    (∀ i, ts i ≠ 0) ∧
    (∀ i, (ts i).sum = 0) ∧
    (∑ i : Fin k, ts i) ≤ s

noncomputable def davenportK (k n : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasKZeroSums s k}

def HasZeroSumLe {G : Type*} [AddCommGroup G] (l : ℕ) (s : Multiset G) : Prop :=
  ∃ t : Multiset G, t ≤ s ∧ t ≠ 0 ∧ t.card ≤ l ∧ t.sum = 0

def HasZeroSumEq {G : Type*} [AddCommGroup G] (l : ℕ) (s : Multiset G) : Prop :=
  ∃ t : Multiset G, t ≤ s ∧ t.card = l ∧ t.sum = 0

noncomputable def maxPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

noncomputable def maxPrimePow (n : ℕ) : ℕ :=
  (maxPrimeFactor n) ^ (n.factorization (maxPrimeFactor n))

end C53a
