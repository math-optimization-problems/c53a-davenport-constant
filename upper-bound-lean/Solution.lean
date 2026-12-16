module

public import C53a.Main


@[expose] public section

namespace C53a

abbrev TargetStatement : Prop :=
  (∀ n : ℕ, 2 ≤ n → 3 * n - 2 ≤ davenport n) ∧
  (∀ n : ℕ, 2 ≤ n → 434 * (davenport n - 1) ≤ 1679 * (n - 1)) ∧
  BddAbove normalizedRatios ∧
  (3 : ℝ) ≤ C_53 ∧
  C_53 ≤ (1679 : ℝ) / (434 : ℝ) ∧
  C_53 < (38687 : ℝ) / (10000 : ℝ) ∧
  C_53 < (4 : ℝ)

theorem c53a_davenport_upper_bound : TargetStatement := by
  have hlb : ∀ n : ℕ, 2 ≤ n → 3 * n - 2 ≤ davenport n :=
    fun n hn => davenport_lower_bound (by omega)
  have hub : ∀ n : ℕ, 2 ≤ n → 434 * (davenport n - 1) ≤ 1679 * (n - 1) :=
    davenport_ratio_nat
  have hbdd : BddAbove normalizedRatios := normalizedRatios_bddAbove
  have hge3 : (3 : ℝ) ≤ C_53 := three_le_C_53
  have hle : C_53 ≤ (1679 : ℝ) / (434 : ℝ) := C_53_le_exact
  have hlt1 : C_53 < (38687 : ℝ) / (10000 : ℝ) := lt_of_le_of_lt hle (by norm_num)
  have hlt2 : C_53 < (4 : ℝ) := lt_of_le_of_lt hle (by norm_num)
  exact ⟨hlb, hub, hbdd, hge3, hle, hlt1, hlt2⟩

end C53a
