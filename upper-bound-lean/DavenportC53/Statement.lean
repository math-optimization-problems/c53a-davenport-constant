module

/-
Copyright (c) 2026 Chucheng Xiang, Lluís Eriksson, Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators


namespace Constant53

noncomputable def davenportConstant (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {l : ℕ | ∀ S : Fin l → G, ∃ I : Finset (Fin l), I.Nonempty ∧ ∑ i ∈ I, S i = 0}

noncomputable def normalizedDavenport (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)⟩
  ((davenportConstant (Fin 3 → ZMod n) : ℝ) - 1) / ((n : ℝ) - 1)

noncomputable def C53 : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = normalizedDavenport n hn}

end Constant53
