module

public import C53a.LoomisWhitney
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic


@[expose] public section

open Finset BigOperators

namespace C53a


noncomputable def zmodAngle (p : ℕ) (x : ZMod p) : ℝ :=
  2 * Real.pi * (x.val : ℝ) / (p : ℝ)

theorem zmodAngle_zero (p : ℕ) : zmodAngle p (0 : ZMod p) = 0 := by
  simp [zmodAngle]

theorem cos_zmodAngle_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    Real.cos (zmodAngle p (x + y)) = Real.cos (zmodAngle p x + zmodAngle p y) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hval : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
  let q : ℕ := (x.val + y.val) / p
  have hdiv : (x.val + y.val) % p + p * q = x.val + y.val := Nat.mod_add_div (x.val + y.val) p
  have hangle : zmodAngle p x + zmodAngle p y = zmodAngle p (x + y) + (q : ℤ) * (2 * Real.pi) := by
    unfold zmodAngle
    rw [hval]
    have hdivR : (((x.val + y.val) % p : ℕ) : ℝ) + (p : ℝ) * (q : ℝ) = (x.val : ℝ) + (y.val : ℝ) := by
      exact_mod_cast hdiv
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp [hp_ne]
    push_cast
    nlinarith
  rw [hangle, Real.cos_add_int_mul_two_pi]

theorem sin_zmodAngle_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    Real.sin (zmodAngle p (x + y)) = Real.sin (zmodAngle p x + zmodAngle p y) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hval : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
  let q : ℕ := (x.val + y.val) / p
  have hdiv : (x.val + y.val) % p + p * q = x.val + y.val := Nat.mod_add_div (x.val + y.val) p
  have hangle : zmodAngle p x + zmodAngle p y = zmodAngle p (x + y) + (q : ℤ) * (2 * Real.pi) := by
    unfold zmodAngle
    rw [hval]
    have hdivR : (((x.val + y.val) % p : ℕ) : ℝ) + (p : ℝ) * (q : ℝ) = (x.val : ℝ) + (y.val : ℝ) := by
      exact_mod_cast hdiv
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp [hp_ne]
    push_cast
    nlinarith
  rw [hangle, Real.sin_add_int_mul_two_pi]

theorem cos_zmodAngle_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    Real.cos (zmodAngle p (-x)) = Real.cos (zmodAngle p x) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsum_val : (x.val + (-x).val) % p = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  let q : ℕ := (x.val + (-x).val) / p
  have hdiv : p * q = x.val + (-x).val := by
    have h := Nat.mod_add_div (x.val + (-x).val) p
    rw [hsum_val, zero_add] at h
    exact h
  have hangle : zmodAngle p (-x) = -zmodAngle p x + (q : ℤ) * (2 * Real.pi) := by
    unfold zmodAngle
    have hdivR : (p : ℝ) * (q : ℝ) = (x.val : ℝ) + ((-x).val : ℝ) := by exact_mod_cast hdiv
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp [hp_ne]
    push_cast
    nlinarith
  rw [hangle, Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem cos_zmodAngle_sub {p : ℕ} [NeZero p] (x y : ZMod p) :
    Real.cos (zmodAngle p (x - y)) =
      Real.cos (zmodAngle p x) * Real.cos (zmodAngle p y) +
      Real.sin (zmodAngle p x) * Real.sin (zmodAngle p y) := by
  have h1 : Real.cos (zmodAngle p (x - y) + zmodAngle p y) = Real.cos (zmodAngle p x) := by
    rw [← cos_zmodAngle_add, sub_add_cancel]
  have h2 : Real.sin (zmodAngle p (x - y) + zmodAngle p y) = Real.sin (zmodAngle p x) := by
    rw [← sin_zmodAngle_add, sub_add_cancel]
  rw [Real.cos_add] at h1
  rw [Real.sin_add] at h2
  have hpyth := Real.sin_sq_add_cos_sq (zmodAngle p y)
  linear_combination
    Real.cos (zmodAngle p y) * h1 + Real.sin (zmodAngle p y) * h2 -
      Real.cos (zmodAngle p (x - y)) * hpyth

theorem cos_zmodAngle_one_lt_one {p : ℕ} (hp2 : 2 ≤ p) :
    Real.cos (zmodAngle p (1 : ZMod p)) < 1 := by
  have : NeZero p := ⟨by omega⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt (by omega)
  have hθ : zmodAngle p (1 : ZMod p) = 2 * Real.pi / (p : ℝ) := by
    simp [zmodAngle, h1val]
  rw [hθ]
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgt0 : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have hle_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hp_pos]
    have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    nlinarith
  have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, le_of_lt hpi⟩)
    (Set.mem_Icc.mpr ⟨le_of_lt hgt0, hle_pi⟩) hgt0
  simpa [Real.cos_zero] using hlt

theorem sum_cos_eq_zero_of_shift {α : Type*} [Fintype α] {p : ℕ} (hp2 : 2 ≤ p)
    (g : α → ZMod p) (e : α ≃ α) (he : ∀ x, g (e x) = g x + 1) :
    (∑ x : α, Real.cos (zmodAngle p (g x))) = 0 := by
  have : NeZero p := ⟨by omega⟩
  let C : ℝ := ∑ x : α, Real.cos (zmodAngle p (g x))
  let S : ℝ := ∑ x : α, Real.sin (zmodAngle p (g x))
  let θ1 : ℝ := zmodAngle p (1 : ZMod p)
  have hC : C = Real.cos θ1 * C - Real.sin θ1 * S := by
    dsimp only [C, S, θ1]
    conv_lhs => rw [← Equiv.sum_comp e]
    simp_rw [he, cos_zmodAngle_add, Real.cos_add]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hS : S = Real.sin θ1 * C + Real.cos θ1 * S := by
    dsimp only [C, S, θ1]
    conv_lhs => rw [← Equiv.sum_comp e]
    simp_rw [he, sin_zmodAngle_add, Real.sin_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hsq : (1 - Real.cos θ1) * (C ^ 2 + S ^ 2) = 0 := by
    linear_combination C * hC + S * hS
  have hpos : 0 < 1 - Real.cos θ1 := sub_pos.mpr (cos_zmodAngle_one_lt_one hp2)
  have hcs0 : C ^ 2 + S ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
  nlinarith [sq_nonneg C, sq_nonneg S]

theorem sum_cos_zmod_mul_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) {t : ZMod p} (ht : t ≠ 0) :
    (∑ j : ZMod p, Real.cos (zmodAngle p (t * j))) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact sum_cos_eq_zero_of_shift hp.two_le (fun j => t * j) (Equiv.addRight (t⁻¹)) (fun j => by
    change t * (j + t⁻¹) = t * j + 1
    rw [mul_add, mul_inv_cancel₀ ht])

theorem sum_cos_dot3_eq {p : ℕ} [NeZero p] (hp : p.Prime) (w : Fin 3 → ZMod p) :
    (∑ ξ : Fin 3 → ZMod p, Real.cos (zmodAngle p (dot3 ξ w))) =
      if w = 0 then (p ^ 3 : ℝ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hw : w = 0
  · subst hw
    simp [dot3, zmodAngle_zero, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h => (hw h).elim)]
    obtain ⟨c, hwc⟩ : ∃ c : Fin 3, w c ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    let u : Fin 3 → ZMod p := (w c)⁻¹ • stdBasis 3 p c
    have hdot_u : dot3 u w = 1 := by
      fin_cases c
      · have h0 : w 0 ≠ 0 := hwc
        simp only [dot3, u, Pi.smul_apply, smul_eq_mul, stdBasis]
        change ((w 0)⁻¹ * 1) * w 0 + ((w 0)⁻¹ * 0) * w 1 + ((w 0)⁻¹ * 0) * w 2 = 1
        simp [inv_mul_cancel₀ h0]
      · have h1 : w 1 ≠ 0 := hwc
        simp only [dot3, u, Pi.smul_apply, smul_eq_mul, stdBasis]
        change ((w 1)⁻¹ * 0) * w 0 + ((w 1)⁻¹ * 1) * w 1 + ((w 1)⁻¹ * 0) * w 2 = 1
        simp [inv_mul_cancel₀ h1]
      · have h2 : w 2 ≠ 0 := hwc
        simp only [dot3, u, Pi.smul_apply, smul_eq_mul, stdBasis]
        change ((w 2)⁻¹ * 0) * w 0 + ((w 2)⁻¹ * 0) * w 1 + ((w 2)⁻¹ * 1) * w 2 = 1
        simp [inv_mul_cancel₀ h2]
    exact sum_cos_eq_zero_of_shift hp.two_le (fun ξ => dot3 ξ w) (Equiv.addRight u) (fun ξ => by
      change dot3 (ξ + u) w = dot3 ξ w + 1
      rw [dot3_comm, dot3_add_right, dot3_comm w ξ, dot3_comm w u, hdot_u])


noncomputable def fourierEnergy {p : ℕ} (Y : Finset (Fin 3 → ZMod p)) (ξ : Fin 3 → ZMod p) : ℝ :=
  (∑ x ∈ Y, Real.cos (zmodAngle p (dot3 ξ x))) ^ 2 +
  (∑ x ∈ Y, Real.sin (zmodAngle p (dot3 ξ x))) ^ 2

theorem fourierEnergy_nonneg {p : ℕ} (Y : Finset (Fin 3 → ZMod p)) (ξ : Fin 3 → ZMod p) :
    0 ≤ fourierEnergy Y ξ := by
  unfold fourierEnergy; positivity

theorem fourierEnergy_zero {p : ℕ} (Y : Finset (Fin 3 → ZMod p)) :
    fourierEnergy Y 0 = (Y.card : ℝ) ^ 2 := by
  simp [fourierEnergy, dot3, zmodAngle_zero]

theorem fourierEnergy_eq_double_sum {p : ℕ} [NeZero p]
    (Y : Finset (Fin 3 → ZMod p)) (ξ : Fin 3 → ZMod p) :
    fourierEnergy Y ξ = ∑ x ∈ Y, ∑ y ∈ Y, Real.cos (zmodAngle p (dot3 ξ (x - y))) := by
  unfold fourierEnergy
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsub : dot3 ξ (x - y) = dot3 ξ x - dot3 ξ y := by
    simp only [dot3, Pi.sub_apply]; ring
  rw [hsub, cos_zmodAngle_sub]

theorem sum_fourierEnergy_mul_cos {p : ℕ} [NeZero p] (hp : p.Prime)
    (Y : Finset (Fin 3 → ZMod p)) (v : Fin 3 → ZMod p) :
    (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * Real.cos (zmodAngle p (dot3 ξ v))) =
      (p ^ 3 : ℝ) * (((Y.image (· + v)) ∩ Y).card : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h2 : 2 * (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * Real.cos (zmodAngle p (dot3 ξ v))) =
      (p ^ 3 : ℝ) * ((((Y.image (· + v)) ∩ Y).card : ℝ) + (((Y.image (· + (-v))) ∩ Y).card : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ ξ : Fin 3 → ZMod p,
        2 * (fourierEnergy Y ξ * Real.cos (zmodAngle p (dot3 ξ v))) =
        ∑ x ∈ Y, ∑ y ∈ Y,
          (Real.cos (zmodAngle p (dot3 ξ (x - y + v))) +
           Real.cos (zmodAngle p (dot3 ξ (x - y - v)))) := by
      intro ξ
      rw [fourierEnergy_eq_double_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : dot3 ξ (x - y + v) = dot3 ξ (x - y) + dot3 ξ v := dot3_add_right ξ (x - y) v
      have h2 : dot3 ξ (x - y - v) = dot3 ξ (x - y) - dot3 ξ v := by
        simp only [dot3, Pi.sub_apply]; ring
      rw [h1, h2, cos_zmodAngle_add, cos_zmodAngle_sub, Real.cos_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : (∑ x ∈ Y, ∑ ξ : Fin 3 → ZMod p, ∑ y ∈ Y,
        (Real.cos (zmodAngle p (dot3 ξ (x - y + v))) +
         Real.cos (zmodAngle p (dot3 ξ (x - y - v))))) =
        ∑ x ∈ Y, ∑ y ∈ Y,
          ((∑ ξ : Fin 3 → ZMod p, Real.cos (zmodAngle p (dot3 ξ (x - y + v)))) +
           (∑ ξ : Fin 3 → ZMod p, Real.cos (zmodAngle p (dot3 ξ (x - y - v))))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_add_distrib
    rw [hswap]
    simp_rw [sum_cos_dot3_eq hp, Finset.sum_add_distrib]
    have hcount : ∀ w : Fin 3 → ZMod p,
        (∑ x ∈ Y, ∑ y ∈ Y, if x - y + w = 0 then (p ^ 3 : ℝ) else 0) =
        (p ^ 3 : ℝ) * (((Y.image (· + w)) ∩ Y).card : ℝ) := by
      intro w
      have hinner : ∀ x ∈ Y, (∑ y ∈ Y, if x - y + w = 0 then (p ^ 3 : ℝ) else 0) =
          if x + w ∈ Y then (p ^ 3 : ℝ) else 0 := by
        intro x _
        by_cases hxw : x + w ∈ Y
        · rw [ite_eq_left_iff.mpr (fun h => (h hxw).elim), Finset.sum_eq_single (x + w)]
          · exact ite_eq_left_iff.mpr (fun h => (h (by ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; ring)).elim)
          · intro y _ hyne
            refine ite_eq_right_iff.mpr fun h0 => (hyne ?_).elim
            ext i; have := congrFun h0 i
            simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢
            linear_combination -this
          · intro hn; exact (hn hxw).elim
        · rw [ite_eq_right_iff.mpr (fun h => (hxw h).elim)]
          refine Finset.sum_eq_zero fun y hy => ite_eq_right_iff.mpr fun h0 => (hxw ?_).elim
          have hy_eq : x + w = y := by
            ext i; have := congrFun h0 i
            simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢
            linear_combination this
          rwa [hy_eq]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      norm_cast
      refine Finset.card_bij (fun x _ => x + w) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro z hz
        rw [Finset.mem_inter, Finset.mem_image] at hz
        obtain ⟨⟨x, hx, rfl⟩, hxw⟩ := hz
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxw⟩, rfl⟩
    have hsub_rew : ∀ x y : Fin 3 → ZMod p, x - y - v = x - y + (-v) := fun x y => sub_eq_add_neg _ _
    simp_rw [hsub_rew]
    rw [hcount v, hcount (-v), mul_add]
  have hsym : ((Y.image (· + (-v))) ∩ Y).card = ((Y.image (· + v)) ∩ Y).card := by
    refine Finset.card_bij (fun z _ => z + v) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_inter, Finset.mem_image] at hz ⊢
      obtain ⟨⟨y, hy, rfl⟩, hzv⟩ := hz
      refine ⟨⟨y + -v, hzv, rfl⟩, ?_⟩
      simpa using hy
    · intro z₁ _ z₂ _ h; exact add_right_cancel h
    · intro z hz
      rw [Finset.mem_inter, Finset.mem_image] at hz
      obtain ⟨⟨y, hy, rfl⟩, hyv⟩ := hz
      refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y + v, hyv, by simp⟩, hy⟩, rfl⟩
  rw [hsym] at h2
  linarith

theorem sum_fourierEnergy_eq {p : ℕ} [NeZero p] (hp : p.Prime) (Y : Finset (Fin 3 → ZMod p)) :
    (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ) = (p ^ 3 : ℝ) * (Y.card : ℝ) := by
  have h0 := sum_fourierEnergy_mul_cos hp Y 0
  have himg : (Y.image (· + (0 : Fin 3 → ZMod p))) = Y := by
    ext x; simp
  simp only [dot3_zero_right, zmodAngle_zero, Real.cos_zero, mul_one, himg, Finset.inter_self] at h0
  exact h0

theorem parseval_nonzero {p : ℕ} [NeZero p] (hp : p.Prime) (Y : Finset (Fin 3 → ZMod p)) :
    (∑ ξ ∈ (Finset.univ : Finset (Fin 3 → ZMod p)).erase 0, fourierEnergy Y ξ) =
      (Y.card : ℝ) * ((p ^ 3 : ℝ) - (Y.card : ℝ)) := by
  classical
  have h0 := sum_fourierEnergy_eq hp Y
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 3 → ZMod p)),
    fourierEnergy_zero] at h0
  linarith

noncomputable def fejerKernel (p m : ℕ) (j : ZMod p) : ℝ :=
  (∑ r ∈ Finset.range m, Real.cos (zmodAngle p (r • j))) ^ 2 +
  (∑ r ∈ Finset.range m, Real.sin (zmodAngle p (r • j))) ^ 2

theorem fejerKernel_nonneg (p m : ℕ) (j : ZMod p) : 0 ≤ fejerKernel p m j := by
  unfold fejerKernel; positivity

theorem fejerKernel_zero (p m : ℕ) : fejerKernel p m 0 = (m : ℝ) ^ 2 := by
  simp [fejerKernel, zmodAngle_zero]

theorem fejerKernel_expand {p : ℕ} [NeZero p] (m : ℕ) (j : ZMod p) :
    fejerKernel p m j = (m : ℝ) +
      2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * Real.cos (zmodAngle p (t • j)) := by
  have hsq_eq : ∀ n : ℕ, fejerKernel p n j =
      ∑ r ∈ Finset.range n, ∑ r' ∈ Finset.range n, Real.cos (zmodAngle p (r • j - r' • j)) := by
    intro n
    unfold fejerKernel
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ => (cos_zmodAngle_sub _ _).symm
  rw [hsq_eq m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih]
    have hdiag : Real.cos (zmodAngle p (k • j - k • j)) = 1 := by
      rw [sub_self, zmodAngle_zero, Real.cos_zero]
    have hcol : ∀ r ∈ Finset.range k,
        Real.cos (zmodAngle p (r • j - k • j)) = Real.cos (zmodAngle p ((k - r) • j)) := by
      intro r hr
      have hrk : r ≤ k := le_of_lt (Finset.mem_range.mp hr)
      have hneg : r • j - k • j = -((k - r) • j) := by
        rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hrk]; ring
      rw [hneg, cos_zmodAngle_neg]
    have hrow : ∀ r' ∈ Finset.range k,
        Real.cos (zmodAngle p (k • j - r' • j)) = Real.cos (zmodAngle p ((k - r') • j)) := by
      intro r' hr'
      have hrk : r' ≤ k := le_of_lt (Finset.mem_range.mp hr')
      have heq : k • j - r' • j = (k - r') • j := by
        rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hrk]; ring
      rw [heq]
    rw [hdiag, Finset.sum_congr rfl hcol, Finset.sum_congr rfl hrow]
    have hreidx : (∑ r ∈ Finset.range k, Real.cos (zmodAngle p ((k - r) • j))) =
        ∑ t ∈ Finset.Ico 1 (k + 1), Real.cos (zmodAngle p (t • j)) := by
      refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
      · intro r₁ h₁ r₂ h₂ h; rw [Finset.mem_range] at h₁ h₂; omega
      · intro t ht; rw [Finset.mem_Ico] at ht
        exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreidx]
    cases k with
    | zero => simp
    | succ k' =>
      have hIco : Finset.Ico 1 (k' + 1 + 1) = insert (k' + 1) (Finset.Ico 1 (k' + 1)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : k' + 1 ∉ Finset.Ico 1 (k' + 1) := by simp
      rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hcomb : (∑ t ∈ Finset.Ico 1 (k' + 1), ((k' + 1 + 1 - t : ℕ) : ℝ) * Real.cos (zmodAngle p (t • j))) =
          (∑ t ∈ Finset.Ico 1 (k' + 1), ((k' + 1 - t : ℕ) : ℝ) * Real.cos (zmodAngle p (t • j))) +
          (∑ t ∈ Finset.Ico 1 (k' + 1), Real.cos (zmodAngle p (t • j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ k' + 1 := le_of_lt (Finset.mem_Ico.mp ht).2
        have hsub : k' + 1 + 1 - t = (k' + 1 - t) + 1 := by omega
        rw [hsub, Nat.cast_succ]; ring
      rw [hcomb]
      have hlast : k' + 1 + 1 - (k' + 1) = 1 := by omega
      rw [hlast, Nat.cast_one, one_mul, Nat.cast_succ (k' + 1)]
      ring

theorem sum_fejerKernel_eq {p m : ℕ} [NeZero p] (hp : p.Prime) (hm : m ≤ p) :
    (∑ j : ZMod p, fejerKernel p m j) = (p : ℝ) * (m : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  simp_rw [fejerKernel_expand]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm]
  have hzero : (∑ t ∈ Finset.Ico 1 m, ∑ j : ZMod p, ((m - t : ℕ) : ℝ) * Real.cos (zmodAngle p (t • j))) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    rw [← Finset.mul_sum]
    have ht_ne : (t : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcos0 := sum_cos_zmod_mul_eq_zero hp ht_ne
    simp_rw [nsmul_eq_mul]
    rw [hcos0, mul_zero]
  rw [hzero, mul_zero, add_zero]

theorem six_mul_sum_fejer_moment : ∀ m : ℕ, 1 ≤ m →
    6 * (∑ t ∈ Finset.Ico 1 m, (m - t) * t) = m * (m ^ 2 - 1)
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := six_mul_sum_fejer_moment (k + 1) (by omega)
    have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hsplit : (∑ t ∈ Finset.Ico 1 (k + 1), (k + 2 - t) * t) =
        (∑ t ∈ Finset.Ico 1 (k + 1), (k + 1 - t) * t) + ∑ t ∈ Finset.Ico 1 (k + 1), t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have := (Finset.mem_Ico.mp ht).2
      have : k + 2 - t = (k + 1 - t) + 1 := by omega
      rw [this]; ring
    rw [hsplit]
    have htri : 2 * (∑ t ∈ Finset.Ico 1 (k + 1), t) = k * (k + 1) := by
      have hsum_eq : (∑ t ∈ Finset.Ico 1 (k + 1), t) = ∑ t ∈ Finset.range (k + 1), t := by
        rw [Finset.range_eq_Ico]
        have h0 : Finset.Ico 0 (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h0, Finset.sum_insert (by simp), zero_add]
      rw [hsum_eq, mul_comm, Finset.sum_range_id_mul_two]
      simp [mul_comm]
    have hsub1 : (k + 2) ^ 2 - 1 = k ^ 2 + 4 * k + 3 := by
      have : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
      omega
    have hsub2 : (k + 1) ^ 2 - 1 = k ^ 2 + 2 * k := by
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    rw [hsub1]
    rw [hsub2] at ih
    have hk2 : k + 2 - (k + 1) = 1 := by omega
    rw [hk2, one_mul]
    nlinarith


theorem fejer_parseval_step {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm2 : 2 ≤ m) (hmp : m ≤ p)
    {R : Multiset (Fin 3 → ZMod p)} (hR_pos : 0 < R.card) (hno : ¬ HasZeroSumLe p R)
    (Y : Finset (Fin 3 → ZMod p)) :
    ∃ a ∈ R,
      (3 : ℝ) * (((m : ℝ) ^ 2 * (R.card : ℝ)) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) *
        (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)) ≤
      ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf_le⟩ := multiset_indexed_sub R (le_refl R.card)
  have hf_eq : Finset.univ.val.map f = R := Multiset.eq_of_le_of_card_le hf_le (by simp)
  let lam : (Fin 3 → ZMod p) → ℝ := fun ξ => ∑ i : Fin R.card, fejerKernel p m (dot3 ξ (f i))
  have hlam_bound : ∀ ξ : Fin 3 → ZMod p, ξ ≠ 0 →
      lam ξ ≤ (4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2 := by
    intro ξ hξ
    have ⟨hcnt0, hcntj⟩ := plane_counts_of_no_short_zeroSum hp hp3 hno hξ
    have hgrp : lam ξ = ∑ j : ZMod p,
        ((Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j)).card : ℝ) *
          fejerKernel p m j := by
      dsimp only [lam]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin R.card => dot3 ξ (f i))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j),
              fejerKernel p m (dot3 ξ (f i))
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j),
              fejerKernel p m j :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = ((Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j)).card : ℝ) *
              fejerKernel p m j := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ∀ j : ZMod p,
        (Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j)).card =
        (R.filter (fun v => dot3 ξ v = j)).card := by
      intro j
      conv_rhs => rw [← hf_eq]
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hgrp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), fejerKernel_zero]
    have h0_le : (((Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = 0)).card : ℝ)) ≤
        3 * (p : ℝ) - 3 := by
      rw [hcard_eq 0]
      have h1 : (((R.filter (fun v => dot3 ξ v = 0)).card : ℕ) : ℝ) ≤ ((3 * p - 3 : ℕ) : ℝ) := by
        exact_mod_cast hcnt0
      have hsub : 3 ≤ 3 * p := by omega
      rwa [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hj_le : ∀ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ((Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j)).card : ℝ) * fejerKernel p m j ≤
        (4 * (p : ℝ) - 3) * fejerKernel p m j := by
      intro j _
      apply mul_le_mul_of_nonneg_right _ (fejerKernel_nonneg p m j)
      rw [hcard_eq j]
      have h1 : (((R.filter (fun v => dot3 ξ v = j)).card : ℕ) : ℝ) ≤ ((4 * p - 3 : ℕ) : ℝ) := by
        exact_mod_cast hcntj j
      have hsub : 3 ≤ 4 * p := by omega
      rwa [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hsum_er : (∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0, fejerKernel p m j) =
        (p : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 := by
      have htot := sum_fejerKernel_eq hp hmp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), fejerKernel_zero] at htot
      linarith
    have h0_term : ((Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = 0)).card : ℝ) * (m : ℝ) ^ 2 ≤
        (3 * (p : ℝ) - 3) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h0_le (sq_nonneg _)
    have hrest : (∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ((Finset.univ.filter (fun i : Fin R.card => dot3 ξ (f i) = j)).card : ℝ) * fejerKernel p m j) ≤
        (4 * (p : ℝ) - 3) * ((p : ℝ) * (m : ℝ) - (m : ℝ) ^ 2) := by
      calc _ ≤ ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0, (4 * (p : ℝ) - 3) * fejerKernel p m j :=
            Finset.sum_le_sum hj_le
        _ = (4 * (p : ℝ) - 3) * ∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0, fejerKernel p m j :=
            (Finset.mul_sum _ _ _).symm
        _ = (4 * (p : ℝ) - 3) * ((p : ℝ) * (m : ℝ) - (m : ℝ) ^ 2) := by rw [hsum_er]
    linarith
  have hfejer_sum_w : (m : ℝ) + 2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
    have h := fejerKernel_expand (p := p) m 0
    rw [fejerKernel_zero] at h
    simpa [zmodAngle_zero] using h.symm
  have hlhs_eq :
      (p : ℝ) ^ 3 * (2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
        ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ)) =
      ∑ ξ ∈ (Finset.univ : Finset (Fin 3 → ZMod p)).erase 0,
        fourierEnergy Y ξ * ((m : ℝ) ^ 2 * (R.card : ℝ) - lam ξ) := by
    have hfull : (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * lam ξ) =
        (p : ℝ) ^ 3 * ((m : ℝ) * (R.card : ℝ) * (Y.card : ℝ) +
          2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
            ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) := by
      dsimp only [lam]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_i : ∀ i : Fin R.card,
          (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * fejerKernel p m (dot3 ξ (f i))) =
          (p : ℝ) ^ 3 * ((m : ℝ) * (Y.card : ℝ) +
            2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) := by
        intro i
        simp_rw [fejerKernel_expand, mul_add, Finset.sum_add_distrib]
        have hpart1 : (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * (m : ℝ)) =
            (p : ℝ) ^ 3 * ((m : ℝ) * (Y.card : ℝ)) := by
          rw [← Finset.sum_mul, sum_fourierEnergy_eq hp Y]; ring
        have hpart2 : (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ *
            (2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * Real.cos (zmodAngle p (t • dot3 ξ (f i))))) =
            (p : ℝ) ^ 3 * (2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) := by
          have hrew : ∀ ξ : Fin 3 → ZMod p,
              fourierEnergy Y ξ * (2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * Real.cos (zmodAngle p (t • dot3 ξ (f i)))) =
              2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (fourierEnergy Y ξ * Real.cos (zmodAngle p (dot3 ξ (t • f i)))) := by
            intro ξ
            rw [← mul_assoc, mul_comm (fourierEnergy Y ξ) 2, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            have hdt : t • dot3 ξ (f i) = dot3 ξ (t • f i) := by
              simp only [dot3, Pi.smul_apply, nsmul_eq_mul]; ring
            rw [hdt]; ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hsum_t : ∀ t ∈ Finset.Ico 1 m,
              (∑ ξ : Fin 3 → ZMod p, ((m - t : ℕ) : ℝ) * (fourierEnergy Y ξ * Real.cos (zmodAngle p (dot3 ξ (t • f i))))) =
              (p : ℝ) ^ 3 * (((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) := by
            intro t _
            rw [← Finset.mul_sum, sum_fourierEnergy_mul_cos hp Y (t • f i)]
            ring
          rw [Finset.sum_congr rfl hsum_t, ← Finset.mul_sum]
          ring
        rw [hpart1, hpart2, ← mul_add]
      have hsum2 : (∑ i : Fin R.card,
          (2 : ℝ) * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) =
          2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl (fun i _ => hper_i i), ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum2,
        show (R.card : ℝ) * ((m : ℝ) * (Y.card : ℝ)) = (m : ℝ) * (R.card : ℝ) * (Y.card : ℝ) by ring]
      congr 1; congr 1
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hconst : (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * ((m : ℝ) ^ 2 * (R.card : ℝ))) =
        (p : ℝ) ^ 3 * ((m : ℝ) ^ 2 * (R.card : ℝ) * (Y.card : ℝ)) := by
      rw [← Finset.sum_mul, sum_fourierEnergy_eq hp Y]; ring
    have hlam0 : lam 0 = (m : ℝ) ^ 2 * (R.card : ℝ) := by
      simp [lam, dot3, fejerKernel_zero, mul_comm]
    have hdiff : (∑ ξ ∈ (Finset.univ : Finset (Fin 3 → ZMod p)).erase 0,
        fourierEnergy Y ξ * ((m : ℝ) ^ 2 * (R.card : ℝ) - lam ξ)) =
        (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * ((m : ℝ) ^ 2 * (R.card : ℝ))) -
        (∑ ξ : Fin 3 → ZMod p, fourierEnergy Y ξ * lam ξ) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ (fun ξ => fourierEnergy Y ξ * ((m : ℝ) ^ 2 * (R.card : ℝ)) -
          fourierEnergy Y ξ * lam ξ) (Finset.mem_univ (0 : Fin 3 → ZMod p))]
      have h0z : fourierEnergy Y 0 * ((m : ℝ) ^ 2 * (R.card : ℝ)) - fourierEnergy Y 0 * lam 0 = 0 := by
        rw [hlam0, sub_self]
      rw [h0z, zero_add]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    rw [hdiff, hconst, hfull]
    have hsb : ∀ i : Fin R.card,
        (m : ℝ) ^ 2 * (Y.card : ℝ) -
        ((m : ℝ) * (Y.card : ℝ) +
          2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) =
        2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ) := by
      intro i
      have h1 : (m : ℝ) ^ 2 * (Y.card : ℝ) = (m : ℝ) * (Y.card : ℝ) +
          2 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (Y.card : ℝ) := by
        rw [← Finset.sum_mul, ← mul_assoc, ← add_mul, hfejer_sum_w]
      rw [h1]
      have h2 : (∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (Y.card : ℝ)) -
          (∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) =
          ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hadd : (shiftBoundary Y (t • f i) : ℝ) + (((Y.image (· + t • f i)) ∩ Y).card : ℝ) = (Y.card : ℝ) := by
          exact_mod_cast shiftBoundary_add_inter Y (t • f i)
        linear_combination ((m - t : ℕ) : ℝ) * hadd.symm
      linarith
    have hsum_sb : (m : ℝ) ^ 2 * (R.card : ℝ) * (Y.card : ℝ) -
        ((m : ℝ) * (R.card : ℝ) * (Y.card : ℝ) +
          2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
            ((m - t : ℕ) : ℝ) * (((Y.image (· + t • f i)) ∩ Y).card : ℝ)) =
        2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
          ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ) := by
      have hsum_i := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin R.card))) rfl (fun i _ => hsb i)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
      linarith
    rw [← mul_sub, hsum_sb]
  let L2 : ℝ := (4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2
  have hrhs_ge : ((m : ℝ) ^ 2 * (R.card : ℝ) - L2) * ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) ≤
      ∑ ξ ∈ (Finset.univ : Finset (Fin 3 → ZMod p)).erase 0,
        fourierEnergy Y ξ * ((m : ℝ) ^ 2 * (R.card : ℝ) - lam ξ) := by
    rw [← parseval_nonzero hp Y, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hξne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    have hle := hlam_bound ξ hξne
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (fourierEnergy_nonneg Y ξ)
  have hne : (Finset.univ : Finset (Fin R.card)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hR_pos⟩⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => shiftBoundary Y (f i)) hne
  have hmom : 6 * (∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (t : ℝ)) = (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by
    have hN := six_mul_sum_fejer_moment m (by omega)
    have h1 : (1 : ℕ) ≤ m ^ 2 := by nlinarith
    have hR : ((6 * ∑ t ∈ Finset.Ico 1 m, (m - t) * t : ℕ) : ℝ) = ((m * (m ^ 2 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast [Nat.cast_sub h1] at hR
    exact hR
  have hlhs_le :
      3 * (2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
        ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ)) ≤
      (m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (shiftBoundary Y (f i₀) : ℝ) := by
    have hstep1 : ∀ i : Fin R.card,
        (∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ)) ≤
        (∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (t : ℝ)) * (shiftBoundary Y (f i₀) : ℝ) := by
      intro i
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ => ?_
      have h1 : (shiftBoundary Y (t • f i) : ℝ) ≤ (t : ℝ) * (shiftBoundary Y (f i) : ℝ) := by
        exact_mod_cast shiftBoundary_nsmul_le Y (f i) t
      have h2 : (shiftBoundary Y (f i) : ℝ) ≤ (shiftBoundary Y (f i₀) : ℝ) := by
        exact_mod_cast hi₀_max i (Finset.mem_univ i)
      have hmt : (0 : ℝ) ≤ ((m - t : ℕ) : ℝ) := Nat.cast_nonneg _
      have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      have h12 : (shiftBoundary Y (t • f i) : ℝ) ≤ (t : ℝ) * (shiftBoundary Y (f i₀) : ℝ) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 ht)
      calc ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ)
          ≤ ((m - t : ℕ) : ℝ) * ((t : ℝ) * (shiftBoundary Y (f i₀) : ℝ)) :=
            mul_le_mul_of_nonneg_left h12 hmt
        _ = ((m - t : ℕ) : ℝ) * (t : ℝ) * (shiftBoundary Y (f i₀) : ℝ) := by ring
    calc 3 * (2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
            ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ))
        ≤ 3 * (2 * ∑ _i : Fin R.card,
            (∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (t : ℝ)) * (shiftBoundary Y (f i₀) : ℝ)) := by
          gcongr with i _; exact hstep1 i
      _ = (6 * ∑ t ∈ Finset.Ico 1 m, ((m - t : ℕ) : ℝ) * (t : ℝ)) * (R.card : ℝ) * (shiftBoundary Y (f i₀) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (shiftBoundary Y (f i₀) : ℝ) := by
          rw [hmom]
  have hf_mem : f i₀ ∈ R := by
    rw [← hf_eq]; exact Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
  refine ⟨f i₀, hf_mem, ?_⟩
  have hp3_nn : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  have hcomb : 3 * (((m : ℝ) ^ 2 * (R.card : ℝ) - L2) * ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)))) ≤
      (p : ℝ) ^ 3 * ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (shiftBoundary Y (f i₀) : ℝ)) := by
    calc _ ≤ 3 * ((p : ℝ) ^ 3 * (2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
              ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ))) := by
            rw [hlhs_eq]; linarith
      _ = (p : ℝ) ^ 3 * (3 * (2 * ∑ i : Fin R.card, ∑ t ∈ Finset.Ico 1 m,
              ((m - t : ℕ) : ℝ) * (shiftBoundary Y (t • f i) : ℝ))) := by ring
      _ ≤ (p : ℝ) ^ 3 * ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (shiftBoundary Y (f i₀) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlhs_le hp3_nn
  linarith


def subsetSums {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Multiset G) : Finset G :=
  T.powerset.toFinset.image Multiset.sum

theorem subsetSums_zero {G : Type*} [AddCommGroup G] [DecidableEq G] :
    subsetSums (0 : Multiset G) = {0} := by
  ext x; simp [subsetSums]

theorem subsetSums_cons {G : Type*} [AddCommGroup G] [DecidableEq G] (a : G) (T : Multiset G) :
    subsetSums (a ::ₘ T) = subsetSums T ∪ (subsetSums T).image (· + a) := by
  ext x
  simp only [subsetSums, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset,
    Multiset.mem_powerset]
  constructor
  · rintro ⟨t, ht_le, rfl⟩
    by_cases ha : a ∈ t
    · right
      have ha_le : ({a} : Multiset G) ≤ t := Multiset.singleton_le.mpr ha
      have hsub_le : t - {a} ≤ T := by
        have h1 : a ::ₘ (t - {a}) ≤ a ::ₘ T := by
          have : a ::ₘ (t - {a}) = t := by
            have := add_tsub_cancel_of_le ha_le
            simpa [Multiset.singleton_add] using this
          rwa [this]
        exact (Multiset.cons_le_cons_iff a).mp h1
      refine ⟨(t - {a}).sum, ⟨t - {a}, hsub_le, rfl⟩, ?_⟩
      have hsum_eq := congrArg Multiset.sum (tsub_add_cancel_of_le ha_le)
      simpa [Multiset.sum_add, Multiset.sum_singleton] using hsum_eq
    · left
      refine ⟨t, ?_, rfl⟩
      rw [Multiset.le_iff_count] at ht_le ⊢
      intro y
      have hy := ht_le y
      rw [Multiset.count_cons] at hy
      by_cases hya : y = a
      · subst hya
        have : t.count y = 0 := Multiset.count_eq_zero.mpr ha
        omega
      · simpa [hya] using hy
  · rintro (⟨t, ht_le, rfl⟩ | ⟨_, ⟨t, ht_le, rfl⟩, rfl⟩)
    · exact ⟨t, le_trans ht_le (Multiset.le_cons_self T a), rfl⟩
    · refine ⟨a ::ₘ t, Multiset.cons_le_cons a ht_le, ?_⟩
      rw [Multiset.sum_cons, add_comm]

theorem card_subsetSums_cons {G : Type*} [AddCommGroup G] [DecidableEq G] (a : G) (T : Multiset G) :
    (subsetSums (a ::ₘ T)).card = (subsetSums T).card + shiftBoundary (subsetSums T) a := by
  rw [subsetSums_cons, ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
    (Finset.disjoint_sdiff)]
  rfl

theorem hasZeroSumLe_of_two_halves {p L : ℕ} [NeZero p] {S T₁ T₂ : Multiset (Fin 3 → ZMod p)}
    (hT : T₁ + T₂ ≤ S) (hcard : T₁.card + T₂.card ≤ L)
    (hlarge : p ^ 3 + 2 ≤ (subsetSums T₁).card + (subsetSums T₂).card) :
    HasZeroSumLe L S := by
  classical
  let Y := subsetSums T₁
  let Zneg := (subsetSums T₂).image (fun x => -x)
  have hY_eq : Y.card = (subsetSums T₁).card := rfl
  have hZneg_card : Zneg.card = (subsetSums T₂).card :=
    Finset.card_image_of_injective _ neg_injective
  have hunion : (Y ∪ Zneg).card ≤ p ^ 3 := by
    have h3 : (Finset.univ : Finset (Fin 3 → ZMod p)).card = p ^ 3 := by
      simp [Fintype.card_pi, ZMod.card]
    rw [← h3]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hinter : 2 ≤ (Y ∩ Zneg).card := by
    have := Finset.card_union_add_card_inter Y Zneg
    omega
  have hex_nz : ∃ x ∈ Y ∩ Zneg, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Y ∩ Zneg ⊆ {0} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
    have := Finset.card_le_card hsub
    simp at this; omega
  obtain ⟨x, hx_inter, hx_ne⟩ := hex_nz
  rw [Finset.mem_inter, Finset.mem_image] at hx_inter
  obtain ⟨hxY, ⟨z, hzZ, hzx⟩⟩ := hx_inter
  dsimp only [Y, subsetSums] at hxY
  dsimp only [subsetSums] at hzZ
  rw [Finset.mem_image] at hxY hzZ
  obtain ⟨A, hA_mem, hA_sum⟩ := hxY
  obtain ⟨B, hB_mem, hB_sum⟩ := hzZ
  have hA_le : A ≤ T₁ := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hA_mem)
  have hB_le : B ≤ T₂ := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hB_mem)
  refine ⟨A + B, (add_le_add hA_le hB_le).trans hT, ?_, ?_, ?_⟩
  · intro h0
    have hA0 : A = 0 := by
      rw [← Multiset.card_eq_zero]
      have hc : (A + B).card = 0 := by rw [h0]; simp
      rw [Multiset.card_add] at hc
      omega
    rw [hA0, Multiset.sum_zero] at hA_sum
    exact hx_ne hA_sum.symm
  · rw [Multiset.card_add]
    have h1 := Multiset.card_le_card hA_le
    have h2 := Multiset.card_le_card hB_le
    omega
  · rw [Multiset.sum_add, hA_sum, hB_sum, ← hzx, neg_add_cancel]

theorem exists_subsetSums_grow {p R0 : ℕ} {S : Multiset (Fin 3 → ZMod p)}
    (nextY : ℕ → ℕ) (hmono : Monotone nextY)
    (hstep : ∀ (R : Multiset (Fin 3 → ZMod p)) (Y : Finset (Fin 3 → ZMod p)),
      R ≤ S → R0 ≤ R.card → 1 ≤ Y.card →
      ∃ a ∈ R, nextY Y.card ≤ Y.card + shiftBoundary Y a) :
    ∀ (k : ℕ) (S' : Multiset (Fin 3 → ZMod p)),
      S' ≤ S → R0 + k ≤ S'.card →
      ∃ T : Multiset (Fin 3 → ZMod p), T ≤ S' ∧ T.card = k ∧ nextY^[k] 1 ≤ (subsetSums T).card := by
  intro k
  induction k with
  | zero =>
    intro S' _ _
    exact ⟨0, Multiset.zero_le S', by simp, by simp [subsetSums_zero]⟩
  | succ k ih =>
    classical
    intro S' hS'_le hS'_card
    obtain ⟨T, hT_le, hT_card, hT_sums⟩ := ih S' hS'_le (by omega)
    have hrem_le : S' - T ≤ S := (Multiset.sub_le_self S' T).trans hS'_le
    have hrem_card : R0 ≤ (S' - T).card := by
      rw [Multiset.card_sub hT_le, hT_card]; omega
    have hY_pos : 1 ≤ (subsetSums T).card := by
      have h0 : (0 : Fin 3 → ZMod p) ∈ subsetSums T := by
        rw [subsetSums, Finset.mem_image]
        exact ⟨0, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.zero_le T)), rfl⟩
      exact Finset.card_pos.mpr ⟨0, h0⟩
    obtain ⟨a, ha_mem, ha_grow⟩ := hstep (S' - T) (subsetSums T) hrem_le hrem_card hY_pos
    refine ⟨a ::ₘ T, ?_, by simp [hT_card], ?_⟩
    · have ha_le : ({a} : Multiset (Fin 3 → ZMod p)) ≤ S' - T := Multiset.singleton_le.mpr ha_mem
      have : a ::ₘ T = {a} + T := by simp
      rw [this]
      calc {a} + T ≤ (S' - T) + T := add_le_add_left ha_le T
        _ = S' := tsub_add_cancel_of_le hT_le
    · rw [card_subsetSums_cons, Function.iterate_succ_apply']
      exact le_trans (hmono hT_sums) ha_grow


def icbrtLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid * mid ≤ n then icbrtLoop n fuel mid hi
      else icbrtLoop n fuel lo mid

def icbrt (n : ℕ) : ℕ :=
  icbrtLoop n 16 0 (min (n + 1) 65536)

theorem icbrtLoop_spec (n : ℕ) :
    ∀ fuel lo hi, lo ^ 3 ≤ n → n < hi ^ 3 → hi - lo ≤ 2 ^ fuel →
      (icbrtLoop n fuel lo hi) ^ 3 ≤ n ∧ n < (icbrtLoop n fuel lo hi + 1) ^ 3
  | 0, lo, hi, hlo, hhi, hdiff => by
    have heq : hi ≤ lo + 1 := by simp at hdiff; omega
    have hlt : n < (lo + 1) ^ 3 := lt_of_lt_of_le hhi (Nat.pow_le_pow_left heq 3)
    exact ⟨hlo, hlt⟩
  | fuel + 1, lo, hi, hlo, hhi, hdiff => by
    unfold icbrtLoop
    by_cases h1 : lo + 1 ≥ hi
    · rw [ite_eq_left_iff.mpr (fun h => (h h1).elim)]
      exact ⟨hlo, lt_of_lt_of_le hhi (Nat.pow_le_pow_left h1 3)⟩
    · rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim)]
      dsimp only
      let mid := (lo + hi) / 2
      have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      by_cases h2 : mid * mid * mid ≤ n
      · rw [ite_eq_left_iff.mpr (fun h => (h h2).elim)]
        have hmid_cube : mid ^ 3 ≤ n := by simpa [pow_three, mul_assoc] using h2
        exact icbrtLoop_spec n fuel mid hi hmid_cube hhi (by omega)
      · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim)]
        have hmid_gt : n < mid ^ 3 := by
          have : ¬ mid ^ 3 ≤ n := by simpa [pow_three, mul_assoc] using h2
          omega
        exact icbrtLoop_spec n fuel lo mid hlo hmid_gt (by omega)

theorem icbrt_spec {n : ℕ} (hn : n < 2 ^ 48) :
    (icbrt n) ^ 3 ≤ n ∧ n < (icbrt n + 1) ^ 3 := by
  apply icbrtLoop_spec n 16 0 (min (n + 1) 65536) (by simp)
  · by_cases h : n + 1 ≤ 65536
    · rw [min_eq_left h]
      have h1 : n < n + 1 := Nat.lt_succ_self n
      have h2 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
      omega
    · rw [min_eq_right (by omega)]
      have : (65536 : ℕ) ^ 3 = 2 ^ 48 := by decide
      omega
  · have : min (n + 1) 65536 ≤ 65536 := min_le_right _ _
    omega

theorem icbrt_mono_of_lt {a b : ℕ} (hab : a ≤ b) (hb : b < 2 ^ 48) : icbrt a ≤ icbrt b := by
  have ha_spec := icbrt_spec (lt_of_le_of_lt hab hb)
  have hb_spec := icbrt_spec hb
  by_contra hlt
  have hgt : icbrt b + 1 ≤ icbrt a := by omega
  have hcube : (icbrt b + 1) ^ 3 ≤ (icbrt a) ^ 3 := Nat.pow_le_pow_left hgt 3
  omega

theorem icbrt_sq_step {a : ℕ} (ha : 1 ≤ a) (ha_lt : a ^ 2 < 2 ^ 48) :
    icbrt (a ^ 2) ≤ icbrt ((a - 1) ^ 2) + 1 := by
  have h1 := icbrt_spec (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : a - 1 ≤ a) 2) ha_lt)
  have h2 := icbrt_spec ha_lt
  set r := icbrt ((a - 1) ^ 2)
  have ha2_lt : a ^ 2 < (r + 2) ^ 3 := by
    have hcube : (a - 1) ^ 2 < (r + 1) ^ 3 := h1.2
    have hlin : 2 * (a - 1) < 3 * (r + 1) ^ 2 + 3 * (r + 1) := by
      have hsq : (2 * (a - 1)) ^ 2 < (3 * (r + 1) ^ 2 + 3 * (r + 1)) ^ 2 := by
        have h4 : (2 * (a - 1)) ^ 2 = 4 * (a - 1) ^ 2 := by ring
        rw [h4]
        nlinarith [Nat.zero_le r]
      by_contra hge
      have hge' : 3 * (r + 1) ^ 2 + 3 * (r + 1) ≤ 2 * (a - 1) := by omega
      have := Nat.pow_le_pow_left hge' 2
      omega
    have ha_eq : a ^ 2 = (a - 1) ^ 2 + 2 * (a - 1) + 1 := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hr_eq : (r + 2) ^ 3 = (r + 1) ^ 3 + 3 * (r + 1) ^ 2 + 3 * (r + 1) + 1 := by ring
    omega
  by_contra hgt
  have hge : r + 2 ≤ icbrt (a ^ 2) := by omega
  have := Nat.pow_le_pow_left hge 3
  omega

def fejerNum (p m R : ℕ) : ℕ :=
  3 * (m * m * R + p * m * m - (4 * p - 3) * p * m)

def fejerDen (p m R : ℕ) : ℕ :=
  m * (m * m - 1) * R * (p * p * p)

def fejerNextY (p m R Y : ℕ) : ℕ :=
  let p2 := p * p
  let p3 := p * p * p
  if p3 ≤ Y then p3
  else
    let dbl := if R = 0 then Y else max Y (2 * Y - (Y * (Y - 1) * (p - 1)) / R)
    let u := icbrt (Y * Y)
    let v := icbrt ((p3 - Y) * (p3 - Y))
    let lw := if p2 < u + v then Y + (u + v - p2) else Y
    let num := fejerNum p m R
    let den := fejerDen p m R
    let fj := if den = 0 then Y else Y + (num * Y * (p3 - Y) + den - 1) / den
    min p3 (max (Y + 1) (max dbl (max lw fj)))

def fejerCertOkL (p m L N : ℕ) : Bool :=
  let R := N - L
  let p3 := p * p * p
  decide (3 ≤ p) &&
  decide (p ≤ L) &&
  decide (2 ≤ m) &&
  decide (m ≤ p) &&
  decide (p3 * p3 < 2 ^ 48) &&
  decide (3 * p - 2 ≤ R) &&
  decide ((4 * p - 3) * p * m < m * m * R + p * m * m) &&
  decide (fejerNum p m R * p3 ≤ fejerDen p m R) &&
  decide (p3 + 2 ≤ (fejerNextY p m R)^[L / 2] 1 + (fejerNextY p m R)^[L - L / 2] 1)

def fejerCertOk (p m N : ℕ) : Bool :=
  fejerCertOkL p m p N

theorem fejerNextY_mono {p m R : ℕ} (hp3 : 3 ≤ p) (hR : 3 * p - 2 ≤ R)
    (hp6 : (p * p * p) * (p * p * p) < 2 ^ 48)
    (halpha : fejerNum p m R * (p * p * p) ≤ fejerDen p m R) :
    Monotone (fejerNextY p m R) := by
  apply monotone_nat_of_le_succ
  intro Y
  let p2 := p * p
  let p3 := p * p * p
  by_cases hY : p * p * p ≤ Y
  · have hY1 : p * p * p ≤ Y + 1 := by omega
    simp only [fejerNextY, ite_eq_left_iff.mpr (fun h => (h hY).elim),
      ite_eq_left_iff.mpr (fun h => (h hY1).elim), le_refl]
  · have hYlt : Y < p3 := by dsimp only [p3]; omega
    by_cases hY1 : p * p * p ≤ Y + 1
    · simp only [fejerNextY, ite_eq_right_iff.mpr (fun h => (hY h).elim),
        ite_eq_left_iff.mpr (fun h => (h hY1).elim), min_le_left]
    · have hY1lt : Y + 1 < p3 := by dsimp only [p3]; omega
      simp only [fejerNextY, ite_eq_right_iff.mpr (fun h => (hY h).elim),
        ite_eq_right_iff.mpr (fun h => (hY1 h).elim)]
      apply min_le_min_left
      have hR_pos : 0 < R := by omega
      have hR_ne : R ≠ 0 := by omega
      have hc1 : Y + 1 ≤ Y + 1 + 1 := by omega
      have hc2 : (if R = 0 then Y else max Y (2 * Y - Y * (Y - 1) * (p - 1) / R)) ≤
          (if R = 0 then Y + 1 else max (Y + 1) (2 * (Y + 1) - (Y + 1) * (Y + 1 - 1) * (p - 1) / R)) := by
        rw [ite_eq_right_iff.mpr (fun h => (hR_ne h).elim),
          ite_eq_right_iff.mpr (fun h => (hR_ne h).elim)]
        apply max_le
        · exact le_trans (Nat.le_succ Y) (le_max_left _ _)
        · by_cases hsmall : Y * (p - 1) ≤ R
          · refine le_trans ?_ (le_max_right _ _)
            have hBA : (Y + 1) * (Y + 1 - 1) * (p - 1) ≤ Y * (Y - 1) * (p - 1) + 2 * R := by
              cases Y with
              | zero => simp
              | succ k =>
                have hdiff : (k + 1 + 1) * (k + 1) * (p - 1) = (k + 1) * k * (p - 1) + 2 * ((k + 1) * (p - 1)) := by
                  ring
                have : (k + 1) * (p - 1) ≤ R := hsmall
                simp only [Nat.add_sub_cancel] at hdiff ⊢
                omega
            have hdiv : (Y + 1) * (Y + 1 - 1) * (p - 1) / R ≤ Y * (Y - 1) * (p - 1) / R + 2 := by
              have h1 := Nat.div_le_div_right (c := R) hBA
              rw [Nat.add_mul_div_right _ _ hR_pos] at h1
              exact h1
            omega
          ·
            refine le_trans ?_ (le_max_left _ _)
            have hbig : R * (Y - 1) ≤ Y * (Y - 1) * (p - 1) := by
              have h1 : R ≤ Y * (p - 1) := by omega
              have h2 := Nat.mul_le_mul_right (Y - 1) h1
              have h3 : Y * (p - 1) * (Y - 1) = Y * (Y - 1) * (p - 1) := by ring
              omega
            have hdiv : Y - 1 ≤ Y * (Y - 1) * (p - 1) / R := by
              exact (Nat.le_div_iff_mul_le hR_pos).mpr (by simpa [mul_comm] using hbig)
            omega
      have hc3 : (if p2 < icbrt (Y * Y) + icbrt ((p3 - Y) * (p3 - Y))
            then Y + (icbrt (Y * Y) + icbrt ((p3 - Y) * (p3 - Y)) - p2) else Y) ≤
          (if p2 < icbrt ((Y + 1) * (Y + 1)) + icbrt ((p3 - (Y + 1)) * (p3 - (Y + 1)))
            then Y + 1 + (icbrt ((Y + 1) * (Y + 1)) + icbrt ((p3 - (Y + 1)) * (p3 - (Y + 1))) - p2)
            else Y + 1) := by
        have hu_mono : icbrt (Y * Y) ≤ icbrt ((Y + 1) * (Y + 1)) := by
          apply icbrt_mono_of_lt (by nlinarith)
          have : (Y + 1) * (Y + 1) ≤ p3 * p3 := by nlinarith
          dsimp only [p3] at this
          omega
        have hv_step : icbrt ((p3 - Y) * (p3 - Y)) ≤ icbrt ((p3 - (Y + 1)) * (p3 - (Y + 1))) + 1 := by
          have ha : 1 ≤ p3 - Y := by omega
          have ha_lt : (p3 - Y) ^ 2 < 2 ^ 48 := by
            have : (p3 - Y) ^ 2 ≤ p3 * p3 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
            dsimp only [p3] at this ⊢
            omega
          have hst := icbrt_sq_step ha ha_lt
          simpa [sq, show p3 - Y - 1 = p3 - (Y + 1) by omega] using hst
        split_ifs <;> omega
      have hc4 : (if fejerDen p m R = 0 then Y
            else Y + (fejerNum p m R * Y * (p3 - Y) + fejerDen p m R - 1) / fejerDen p m R) ≤
          (if fejerDen p m R = 0 then Y + 1
            else Y + 1 + (fejerNum p m R * (Y + 1) * (p3 - (Y + 1)) + fejerDen p m R - 1) / fejerDen p m R) := by
        by_cases hden : fejerDen p m R = 0
        · simp [hden]
        · rw [ite_eq_right_iff.mpr (fun h => (hden h).elim),
            ite_eq_right_iff.mpr (fun h => (hden h).elim)]
          have hden_pos : 0 < fejerDen p m R := Nat.pos_of_ne_zero hden
          have hnum_diff : fejerNum p m R * Y * (p3 - Y) ≤
              fejerNum p m R * (Y + 1) * (p3 - (Y + 1)) + fejerDen p m R := by
            have hZ : (fejerNum p m R * Y * (p3 - Y) : ℤ) -
                (fejerNum p m R * (Y + 1) * (p3 - (Y + 1)) : ℤ) ≤ (fejerDen p m R : ℤ) := by
              have h1 : ((Y : ℤ) * ((p3 : ℤ) - Y) - ((Y : ℤ) + 1) * ((p3 : ℤ) - (Y + 1))) =
                  2 * (Y : ℤ) + 1 - (p3 : ℤ) := by ring
              have h2 : (2 * (Y : ℤ) + 1 - (p3 : ℤ)) ≤ (p3 : ℤ) := by omega
              have h3 : (fejerNum p m R : ℤ) * (p3 : ℤ) ≤ (fejerDen p m R : ℤ) := by
                exact_mod_cast halpha
              have hnn : (0 : ℤ) ≤ (fejerNum p m R : ℤ) := Int.natCast_nonneg _
              nlinarith
            have hle1 : Y ≤ p3 := by omega
            have hle2 : Y + 1 ≤ p3 := by omega
            have hcast : ((fejerNum p m R * Y * (p3 - Y) : ℕ) : ℤ) ≤
                ((fejerNum p m R * (Y + 1) * (p3 - (Y + 1)) + fejerDen p m R : ℕ) : ℤ) := by
              push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]
              linarith
            exact_mod_cast hcast
          have hdiv : (fejerNum p m R * Y * (p3 - Y) + fejerDen p m R - 1) / fejerDen p m R ≤
              (fejerNum p m R * (Y + 1) * (p3 - (Y + 1)) + fejerDen p m R - 1) / fejerDen p m R + 1 := by
            have hle_num : fejerNum p m R * Y * (p3 - Y) + fejerDen p m R - 1 ≤
                (fejerNum p m R * (Y + 1) * (p3 - (Y + 1)) + fejerDen p m R - 1) + fejerDen p m R := by
              omega
            have h1 := Nat.div_le_div_right (c := fejerDen p m R) hle_num
            rwa [Nat.add_div_right _ hden_pos] at h1
          omega
      exact max_le (le_trans hc1 (le_max_left _ _))
        (max_le (le_trans hc2 (le_trans (le_max_left _ _) (le_max_right _ _)))
          (max_le (le_trans hc3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            (le_trans hc4 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))

theorem eta_fejer_of_checker_L {p m L N : ℕ} (hp : p.Prime) (hcert : fejerCertOkL p m L N = true) :
    ∀ s : Multiset (Fin 3 → ZMod p), N ≤ s.card → HasZeroSumLe L s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  simp only [fejerCertOkL, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp3, hpL⟩, hm2⟩, hmp⟩, hp6⟩, hR3p⟩, hgap⟩, halpha⟩, hgrow⟩ := hcert
  set R0 := N - L
  set p2 := p * p
  set p3 := p * p * p
  intro s hs
  by_contra hno
  have hno_p : ¬ HasZeroSumLe p s := fun ⟨t, ht_le, ht_ne, ht_c, ht_s⟩ =>
    hno ⟨t, ht_le, ht_ne, le_trans ht_c hpL, ht_s⟩
  have hstep : ∀ (R : Multiset (Fin 3 → ZMod p)) (Y : Finset (Fin 3 → ZMod p)),
      R ≤ s → R0 ≤ R.card → 1 ≤ Y.card →
      ∃ a ∈ R, fejerNextY p m R0 Y.card ≤ Y.card + shiftBoundary Y a := by
    intro R Y hR_le hR_card hY_pos
    have hR_no : ¬ HasZeroSumLe p R := fun ⟨t, ht_le, ht_ne, ht_c, ht_s⟩ =>
      hno_p ⟨t, ht_le.trans hR_le, ht_ne, ht_c, ht_s⟩
    have hR_pos : 0 < R.card := by omega
    have hR0_pos : 0 < R0 := by omega
    have hR0_ne : R0 ≠ 0 := by omega
    have hY_le_p3 : Y.card ≤ p3 := by
      have hcard : (Finset.univ : Finset (Fin 3 → ZMod p)).card = p3 := by
        simp [p3, Fintype.card_pi, ZMod.card, pow_three, mul_assoc]
      rw [← hcard]
      exact Finset.card_le_card (Finset.subset_univ Y)
    by_cases hYfull : p * p * p ≤ Y.card
    · have hR_ne : R ≠ 0 := by intro h0; rw [h0] at hR_pos; simp at hR_pos
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hR_ne
      refine ⟨a, ha, ?_⟩
      simp only [fejerNextY, ite_eq_left_iff.mpr (fun h => (h hYfull).elim)]
      omega
    · have hYlt : Y.card < p3 := by dsimp only [p3]; omega
      obtain ⟨a_d, ha_d_mem, ha_d⟩ := doubling_step hp hR_pos hR_no Y
      have hdbl_ok : (if R0 = 0 then Y.card else max Y.card (2 * Y.card - Y.card * (Y.card - 1) * (p - 1) / R0)) ≤
          Y.card + shiftBoundary Y a_d := by
        rw [ite_eq_right_iff.mpr (fun h => (hR0_ne h).elim)]
        apply max_le (Nat.le_add_right _ _)
        have hdiv_le : Y.card * (Y.card - 1) * (p - 1) / R.card ≤
            Y.card * (Y.card - 1) * (p - 1) / R0 := Nat.div_le_div_left hR_card hR0_pos
        have hmul : R.card * (Y.card - shiftBoundary Y a_d) ≤ Y.card * (Y.card - 1) * (p - 1) := by
          have : R.card * (Y.card - shiftBoundary Y a_d) = R.card * Y.card - R.card * shiftBoundary Y a_d :=
            Nat.mul_sub_left_distrib _ _ _
          omega
        have hsub_le : Y.card - shiftBoundary Y a_d ≤ Y.card * (Y.card - 1) * (p - 1) / R.card :=
          (Nat.le_div_iff_mul_le hR_pos).mpr (by simpa [mul_comm] using hmul)
        omega
      have hu_lt : Y.card * Y.card < 2 ^ 48 := by
        have : Y.card * Y.card ≤ p3 * p3 := Nat.mul_le_mul hY_le_p3 hY_le_p3
        omega
      have hv_lt : (p3 - Y.card) * (p3 - Y.card) < 2 ^ 48 := by
        have : (p3 - Y.card) * (p3 - Y.card) ≤ p3 * p3 :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        omega
      have hu_cube : (icbrt (Y.card * Y.card)) ^ 3 ≤ Y.card ^ 2 := by
        simpa [sq] using (icbrt_spec hu_lt).1
      have hv_cube : (icbrt ((p3 - Y.card) * (p3 - Y.card))) ^ 3 ≤ (p ^ 3 - Y.card) ^ 2 := by
        simpa [sq, p3, pow_three, mul_assoc] using (icbrt_spec hv_lt).1
      obtain ⟨a_l, ha_l_mem, ha_l⟩ :=
        (loomis_whitney_step hp hp3 (by omega) hR_no Y
          (icbrt (Y.card * Y.card)) (icbrt ((p3 - Y.card) * (p3 - Y.card))) hu_cube hv_cube).1
      have hlw_ok : (if p2 < icbrt (Y.card * Y.card) + icbrt ((p3 - Y.card) * (p3 - Y.card))
            then Y.card + (icbrt (Y.card * Y.card) + icbrt ((p3 - Y.card) * (p3 - Y.card)) - p2)
            else Y.card) ≤ Y.card + shiftBoundary Y a_l := by
        have hp2_eq : p ^ 2 = p2 := by simp [p2, sq]
        rw [hp2_eq] at ha_l
        split_ifs <;> omega
      obtain ⟨a_f, ha_f_mem, ha_f⟩ := fejer_parseval_step hp hp3 hm2 hmp hR_pos hR_no Y
      have hden_pos : 0 < fejerDen p m R0 := by
        dsimp only [fejerDen]
        have hm4 : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
        have hm1 : 0 < m * m - 1 := by omega
        have hp3_pos : 0 < p * p * p := by positivity
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hm1) hR0_pos) hp3_pos
      have hnum_pos : 0 < fejerNum p m R0 := by
        dsimp only [fejerNum]; omega
      have hfj_nat : fejerNum p m R0 * Y.card * (p3 - Y.card) ≤
          fejerDen p m R0 * shiftBoundary Y a_f := by
        have hR_R : (0 : ℝ) < (R.card : ℝ) := by positivity
        have hR0_R : (0 : ℝ) < (R0 : ℝ) := by positivity
        have hL2_pos : (0 : ℝ) ≤ (4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2 := by
          have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          have hmR : (m : ℝ) ≤ p := by exact_mod_cast hmp
          have hm0 : (0 : ℝ) ≤ m := by positivity
          have hid : (4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2 =
              (p : ℝ) * (m : ℝ) * ((3 * (p : ℝ) - 3) + ((p : ℝ) - (m : ℝ))) := by ring
          rw [hid]
          exact mul_nonneg (mul_nonneg (by linarith only [hpR]) hm0) (by linarith only [hpR, hmR])
        have hR_le_R : (R0 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_card
        have hrate :
            ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R.card : ℝ) ≤
            ((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R0 : ℝ) := by
          have hsub : ((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R0 : ℝ) -
              ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R.card : ℝ) =
              ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2) * ((R.card : ℝ) - (R0 : ℝ)) := by ring
          have hnn := mul_nonneg hL2_pos (sub_nonneg.mpr hR_le_R)
          linarith only [hsub, hnn]
        have hY_nn : (0 : ℝ) ≤ (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)) := by
          have h1 : (Y.card : ℝ) ≤ (p : ℝ) ^ 3 := by
            have : Y.card ≤ p ^ 3 := by simpa [p3, pow_three, mul_assoc] using hY_le_p3
            exact_mod_cast this
          exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
        have hreal :
            (3 : ℝ) * ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) *
              (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)) ≤
            ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a_f : ℝ) := by
          have hmulR :
              (3 : ℝ) * ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) *
                (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)) * (R.card : ℝ) ≤
              ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a_f : ℝ) * (R.card : ℝ) := by
            calc _ = 3 * (((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R.card : ℝ)) *
                    ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) := by ring
              _ ≤ 3 * (((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R0 : ℝ)) *
                    ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) := by
                  have := mul_le_mul_of_nonneg_right hrate hY_nn
                  linarith only [this]
              _ = (R0 : ℝ) * ((3 : ℝ) * ((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) *
                    (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) := by ring
              _ ≤ (R0 : ℝ) * (((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a_f : ℝ)) :=
                    mul_le_mul_of_nonneg_left ha_f (le_of_lt hR0_R)
              _ = _ := by ring
          exact le_of_mul_le_mul_right hmulR hR_R
        have hcast_lhs : ((fejerNum p m R0 * Y.card * (p3 - Y.card) : ℕ) : ℝ) =
            (3 : ℝ) * ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) *
              (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)) := by
          dsimp only [fejerNum, p3]
          have h1 : (4 * p - 3) * p * m ≤ m * m * R0 + p * m * m := le_of_lt hgap
          have h2 : 3 ≤ 4 * p := by omega
          have h3 : Y.card ≤ p * p * p := hY_le_p3
          push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
          ring
        have hcast_rhs : ((fejerDen p m R0 * shiftBoundary Y a_f : ℕ) : ℝ) =
            ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a_f : ℝ) := by
          dsimp only [fejerDen, p3]
          have h1 : 1 ≤ m * m := by have := Nat.mul_le_mul hm2 hm2; omega
          push_cast [Nat.cast_sub h1]
          ring
        rw [← hcast_lhs, ← hcast_rhs] at hreal
        exact_mod_cast hreal
      have hfj_ok : (if fejerDen p m R0 = 0 then Y.card
            else Y.card + (fejerNum p m R0 * Y.card * (p3 - Y.card) + fejerDen p m R0 - 1) / fejerDen p m R0) ≤
          Y.card + shiftBoundary Y a_f := by
        rw [ite_eq_right_iff.mpr (fun h => (ne_of_gt hden_pos h).elim)]
        have hdiv : (fejerNum p m R0 * Y.card * (p3 - Y.card) + fejerDen p m R0 - 1) / fejerDen p m R0 ≤
            shiftBoundary Y a_f := by
          have hle : fejerNum p m R0 * Y.card * (p3 - Y.card) + fejerDen p m R0 - 1 <
              (shiftBoundary Y a_f + 1) * fejerDen p m R0 := by
            have : (shiftBoundary Y a_f + 1) * fejerDen p m R0 =
                fejerDen p m R0 * shiftBoundary Y a_f + fejerDen p m R0 := by ring
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hden_pos).mpr hle)
        exact Nat.add_le_add_left hdiv Y.card
      have h1_ok : Y.card + 1 ≤ Y.card + shiftBoundary Y a_f := by
        have hpos_lhs : 0 < fejerNum p m R0 * Y.card * (p3 - Y.card) :=
          Nat.mul_pos (Nat.mul_pos hnum_pos (by omega)) (by omega)
        have hsb_pos : 1 ≤ shiftBoundary Y a_f := by
          by_contra h0
          have h0' : shiftBoundary Y a_f = 0 := Nat.eq_zero_of_not_pos (fun hp0 => h0 hp0)
          rw [h0', mul_zero] at hfj_nat
          exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos_lhs hfj_nat)
        exact Nat.add_le_add_left hsb_pos Y.card
      let a_best :=
        if shiftBoundary Y a_l ≤ shiftBoundary Y a_d ∧ shiftBoundary Y a_f ≤ shiftBoundary Y a_d then a_d
        else if shiftBoundary Y a_f ≤ shiftBoundary Y a_l then a_l
        else a_f
      have ha_best_mem : a_best ∈ R := by
        dsimp only [a_best]; split_ifs <;> assumption
      have ha_ge_d : shiftBoundary Y a_d ≤ shiftBoundary Y a_best := by
        dsimp only [a_best]; split_ifs <;> omega
      have ha_ge_l : shiftBoundary Y a_l ≤ shiftBoundary Y a_best := by
        dsimp only [a_best]; split_ifs <;> omega
      have ha_ge_f : shiftBoundary Y a_f ≤ shiftBoundary Y a_best := by
        dsimp only [a_best]; split_ifs <;> omega
      refine ⟨a_best, ha_best_mem, ?_⟩
      simp only [fejerNextY, ite_eq_right_iff.mpr (fun h => (hYfull h).elim)]
      refine le_trans (min_le_right _ _) ?_
      dsimp only [p2, p3] at hlw_ok hfj_ok
      exact max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  have hmono := fejerNextY_mono hp3 hR3p hp6 halpha
  obtain ⟨T₁, hT₁_le, hT₁_card, hT₁_sums⟩ :=
    exists_subsetSums_grow (R0 := R0) (fejerNextY p m R0) hmono hstep (L / 2) s (le_refl s) (by omega)
  have hrem_card : R0 + (L - L / 2) ≤ (s - T₁).card := by
    rw [Multiset.card_sub hT₁_le, hT₁_card]; omega
  obtain ⟨T₂, hT₂_le, hT₂_card, hT₂_sums⟩ :=
    exists_subsetSums_grow (R0 := R0) (fejerNextY p m R0) hmono hstep (L - L / 2) (s - T₁)
      (Multiset.sub_le_self s T₁) hrem_card
  have hT12_le : T₁ + T₂ ≤ s := by
    calc T₁ + T₂ ≤ T₁ + (s - T₁) := add_le_add_right hT₂_le T₁
      _ = s := add_tsub_cancel_of_le hT₁_le
  have hT12_card : T₁.card + T₂.card ≤ L := by omega
  have hlarge : p ^ 3 + 2 ≤ (subsetSums T₁).card + (subsetSums T₂).card := by
    have : p ^ 3 = p3 := by simp [p3, pow_three, mul_assoc]
    omega
  exact hno (hasZeroSumLe_of_two_halves hT12_le hT12_card hlarge)

theorem eta_fejer_of_checker {p m N : ℕ} (hp : p.Prime) (hcert : fejerCertOk p m N = true) :
    ∀ s : Multiset (Fin 3 → ZMod p), N ≤ s.card → HasZeroSumLe p s :=
  eta_fejer_of_checker_L hp hcert


private theorem le_of_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  have h1 : 0 < a - b := sub_pos.mpr hlt
  have h2 : 0 < a ^ 2 + a * b + b ^ 2 := by nlinarith only [ha, hb, hlt]
  have hpos : 0 < (a - b) * (a ^ 2 + a * b + b ^ 2) := mul_pos h1 h2
  have hid : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  linarith only [h, hpos, hid]

theorem loomis_whitney_cubic_step {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {R : Multiset (Fin 3 → ZMod p)} (hR : 3 * p - 2 ≤ R.card) (hno : ¬ HasZeroSumLe p R)
    (Y : Finset (Fin 3 → ZMod p)) (i : ℕ)
    (hsmall : 32768 * Y.card < p ^ 3)
    (hcur : ((4 + (i : ℝ)) / 4) ^ 3 ≤ (Y.card : ℝ)) :
    ∃ a ∈ R, ((4 + ((i + 1 : ℕ) : ℝ)) / 4) ^ 3 ≤ (Y.card : ℝ) + (shiftBoundary Y a : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e₀, he₀, e₁, he₁, e₂, he₂, hdet⟩ := exists_basis_in_multiset hp hp3 hR hno
  let φ := basisEquiv hp e₀ e₁ e₂ hdet
  let A : Finset (Fin 3 → ZMod p) := Y.image φ.symm
  have hA_card : A.card = Y.card := Finset.card_image_of_injective _ φ.symm.injective
  have hAc_card : (Finset.univ \ A).card = p ^ 3 - Y.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]
    simp [Fintype.card_pi, ZMod.card]
  have hbd_eq : ∀ (x : Fin 3 → ZMod p), shiftBoundary A x = shiftBoundary Y (φ x) := by
    intro x
    unfold shiftBoundary
    have h1 : ((A.image (· + x)) \ A).image φ = (Y.image (· + φ x)) \ Y := by
      ext z
      simp only [Finset.mem_image, Finset.mem_sdiff, A]
      constructor
      · rintro ⟨w, ⟨⟨a, ⟨y, hy, rfl⟩, rfl⟩, hnot⟩, rfl⟩
        refine ⟨⟨y, hy, by rw [map_add, AddEquiv.apply_symm_apply]⟩, ?_⟩
        intro hmem; apply hnot
        exact ⟨φ (φ.symm y + x), hmem, by rw [AddEquiv.symm_apply_apply]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hnotY⟩
        refine ⟨φ.symm y + x, ⟨⟨φ.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩,
          by rw [map_add, AddEquiv.apply_symm_apply]⟩
        rintro ⟨y', hy', hy'eq⟩; apply hnotY
        have := congrArg φ hy'eq
        rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at this
        rwa [← this]
    rw [← h1, Finset.card_image_of_injective _ φ.injective]
  have ⟨hφ0, hφ1, hφ2⟩ := basisEquiv_stdBasis hp e₀ e₁ e₂ hdet
  let Psum : ℝ := (((A.image (dropCoord 0)).card + (A.image (dropCoord 1)).card +
    (A.image (dropCoord 2)).card : ℕ) : ℝ)
  let Qsum : ℝ := ((((Finset.univ \ A).image (dropCoord 0)).card +
    ((Finset.univ \ A).image (dropCoord 1)).card +
    ((Finset.univ \ A).image (dropCoord 2)).card : ℕ) : ℝ)
  let u : ℝ := Psum / 3
  let v : ℝ := Qsum / 3
  have hu_nn : 0 ≤ u := by dsimp only [u, Psum]; positivity
  have hv_nn : 0 ≤ v := by dsimp only [v, Qsum]; positivity
  have hu_cube : (Y.card : ℝ) ^ 2 ≤ u ^ 3 := by
    have h1 := am_gm_three_nat (A.image (dropCoord 0)).card (A.image (dropCoord 1)).card (A.image (dropCoord 2)).card
    have h2 := loomis_whitney_3d A
    rw [hA_card] at h2
    have h3 : 27 * Y.card ^ 2 ≤ ((A.image (dropCoord 0)).card + (A.image (dropCoord 1)).card +
        (A.image (dropCoord 2)).card) ^ 3 := le_trans (Nat.mul_le_mul_left 27 h2) h1
    have h3R : (27 : ℝ) * (Y.card : ℝ) ^ 2 ≤ Psum ^ 3 := by dsimp only [Psum]; exact_mod_cast h3
    dsimp only [u]; linarith only [h3R]
  have hv_ge : (p : ℝ) ^ 2 - (Y.card : ℝ) / (p : ℝ) ≤ v := by
    have hp_pos : (0 : ℝ) < p := by positivity
    have h1 := am_gm_three_nat ((Finset.univ \ A).image (dropCoord 0)).card
      ((Finset.univ \ A).image (dropCoord 1)).card ((Finset.univ \ A).image (dropCoord 2)).card
    have h2 := loomis_whitney_3d (Finset.univ \ A)
    rw [hAc_card] at h2
    have h3 : 27 * (p ^ 3 - Y.card) ^ 2 ≤ (((Finset.univ \ A).image (dropCoord 0)).card +
        ((Finset.univ \ A).image (dropCoord 1)).card +
        ((Finset.univ \ A).image (dropCoord 2)).card) ^ 3 := le_trans (Nat.mul_le_mul_left 27 h2) h1
    have hY_le_p3 : Y.card ≤ p ^ 3 := by omega
    have h3R : ((p : ℝ) ^ 3 - (Y.card : ℝ)) ^ 2 ≤ v ^ 3 := by
      have h3R' : (27 : ℝ) * ((p ^ 3 - Y.card : ℕ) : ℝ) ^ 2 ≤ Qsum ^ 3 := by
        dsimp only [Qsum]; exact_mod_cast h3
      rw [Nat.cast_sub hY_le_p3, Nat.cast_pow] at h3R'
      dsimp only [v]; linarith only [h3R']
    have hw_cube : ((p : ℝ) ^ 2 - (Y.card : ℝ) / (p : ℝ)) ^ 3 ≤ ((p : ℝ) ^ 3 - (Y.card : ℝ)) ^ 2 := by
      have h0 : 0 ≤ (p : ℝ) ^ 3 - (Y.card : ℝ) := by
        have : (Y.card : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast hY_le_p3
        linarith
      have hle : (p : ℝ) ^ 3 - (Y.card : ℝ) ≤ (p : ℝ) ^ 3 := by linarith [Nat.cast_nonneg (α := ℝ) Y.card]
      have hrew : (p : ℝ) ^ 2 - (Y.card : ℝ) / (p : ℝ) = ((p : ℝ) ^ 3 - (Y.card : ℝ)) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [hrew, div_pow]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 3)]
      nlinarith only [h0, hle, sq_nonneg ((p : ℝ) ^ 3 - (Y.card : ℝ))]
    have hcube_le : ((p : ℝ) ^ 2 - (Y.card : ℝ) / (p : ℝ)) ^ 3 ≤ v ^ 3 := le_trans hw_cube h3R
    have hw_nn : 0 ≤ (p : ℝ) ^ 2 - (Y.card : ℝ) / (p : ℝ) := by
      have hrew : (p : ℝ) ^ 2 - (Y.card : ℝ) / (p : ℝ) = ((p : ℝ) ^ 3 - (Y.card : ℝ)) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [hrew]
      have : (Y.card : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast hY_le_p3
      exact div_nonneg (by linarith) (le_of_lt hp_pos)
    exact le_of_pow_three_le hw_nn hv_nn hcube_le
  have hYp_le : (Y.card : ℝ) / (p : ℝ) ≤ u / 32 := by
    have hp_pos : (0 : ℝ) < p := by positivity
    have hsmR : (32768 : ℝ) * (Y.card : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast le_of_lt hsmall
    have hcube : ((Y.card : ℝ) / (p : ℝ)) ^ 3 ≤ (u / 32) ^ 3 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h32 : (32 : ℝ) ^ 3 = 32768 := by norm_num
      rw [h32]
      calc (Y.card : ℝ) ^ 3 * 32768 = (Y.card : ℝ) ^ 2 * (32768 * (Y.card : ℝ)) := by ring
        _ ≤ (Y.card : ℝ) ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsmR (sq_nonneg _)
        _ ≤ u ^ 3 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hu_cube (by positivity)
    exact le_of_pow_three_le (by positivity) (by linarith only [hu_nn]) hcube
  let z : ℝ := (4 + (i : ℝ)) / 4
  have hz1 : 1 ≤ z := by dsimp only [z]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hcur' : z ^ 3 ≤ (Y.card : ℝ) := hcur
  have hz2_le_u : z ^ 2 ≤ u := by
    have hcube : (z ^ 2) ^ 3 ≤ u ^ 3 := by
      have : (z ^ 2) ^ 3 = (z ^ 3) ^ 2 := by ring
      rw [this]
      have hz3_nn : 0 ≤ z ^ 3 := pow_nonneg (by linarith only [hz1]) 3
      have hsq : (z ^ 3) ^ 2 ≤ (Y.card : ℝ) ^ 2 := by nlinarith only [hz3_nn, hcur']
      exact le_trans hsq hu_cube
    exact le_of_pow_three_le (sq_nonneg z) hu_nn hcube
  have hnext_le : ((4 + ((i + 1 : ℕ) : ℝ)) / 4) ^ 3 ≤ (Y.card : ℝ) + (u + v - (p : ℝ) ^ 2) := by
    have hrew : (4 + ((i + 1 : ℕ) : ℝ)) / 4 = z + 1 / 4 := by
      dsimp only [z]; push_cast; ring
    rw [hrew]
    have hstep_z : (z + 1 / 4) ^ 3 ≤ z ^ 3 + (31 / 32 : ℝ) * z ^ 2 := by
      have : z ^ 3 + (31 / 32 : ℝ) * z ^ 2 - (z + 1 / 4) ^ 3 =
          (14 * z ^ 2 - 12 * z - 1) / 64 := by ring
      nlinarith only [this, hz1]
    linarith only [hcur', hstep_z, hz2_le_u, hv_ge, hYp_le]
  have hproj0 := projection_sum_le_p2_add_boundary A 0
  have hproj1 := projection_sum_le_p2_add_boundary A 1
  have hproj2 := projection_sum_le_p2_add_boundary A 2
  rw [hbd_eq, hφ0] at hproj0
  rw [hbd_eq, hφ1] at hproj1
  rw [hbd_eq, hφ2] at hproj2
  have hsum_bd : 3 * (u + v - (p : ℝ) ^ 2) ≤
      (shiftBoundary Y e₀ : ℝ) + (shiftBoundary Y e₁ : ℝ) + (shiftBoundary Y e₂ : ℝ) := by
    have hN : ((A.image (dropCoord 0)).card + (A.image (dropCoord 1)).card +
        (A.image (dropCoord 2)).card) +
        (((Finset.univ \ A).image (dropCoord 0)).card +
        ((Finset.univ \ A).image (dropCoord 1)).card +
        ((Finset.univ \ A).image (dropCoord 2)).card) ≤
        3 * p ^ 2 + shiftBoundary Y e₀ + shiftBoundary Y e₁ + shiftBoundary Y e₂ := by omega
    have hR' : Psum + Qsum ≤ 3 * (p : ℝ) ^ 2 + (shiftBoundary Y e₀ : ℝ) +
        (shiftBoundary Y e₁ : ℝ) + (shiftBoundary Y e₂ : ℝ) := by
      dsimp only [Psum, Qsum]; exact_mod_cast hN
    dsimp only [u, v]; linarith
  by_contra hall
  push Not at hall
  have h0 := hall e₀ he₀
  have h1 := hall e₁ he₁
  have h2 := hall e₂ he₂
  linarith

theorem exp_eleven_gt_32768 : (32768 : ℝ) < Real.exp 11 := by
  have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    exact h
  have hpow : (8 / 3 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 :=
    pow_le_pow_left₀ (by norm_num) he1 11
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

theorem eta_fejer_infinite_tail {p : ℕ} (hp : p.Prime) (hp101 : 101 ≤ p)
    (s : Multiset (Fin 3 → ZMod p)) (hs : 232 * p ≤ s.card) :
    HasZeroSumLe p s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  by_contra hno
  let m : ℕ := p / 28 + 1
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  have hm2 : 2 ≤ m := by omega
  have hmp : m ≤ p := by dsimp only [m]; omega
  let R0 : ℕ := 231 * p
  let alpha : ℝ := ((232 * (m : ℝ) - 4 * (p : ℝ) + 3) / (77 * ((m : ℝ) ^ 2 - 1)))
  have hm_bounds : p + 1 ≤ 28 * m ∧ 28 * m ≤ p + 28 := by dsimp only [m]; omega
  have hnum_pos : (0 : ℝ) < 232 * (m : ℝ) - 4 * (p : ℝ) + 3 := by
    have h1 : (p : ℝ) + 1 ≤ 28 * (m : ℝ) := by exact_mod_cast hm_bounds.1
    have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp101
    nlinarith
  have hden_pos : (0 : ℝ) < 77 * ((m : ℝ) ^ 2 - 1) := by
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    nlinarith
  have halpha_pos : 0 < alpha := div_pos hnum_pos hden_pos
  have halpha_rate : (31 : ℝ) / (p : ℝ) ≤ alpha / (1 + alpha) := by
    have hp_pos : (0 : ℝ) < p := by positivity
    rw [div_le_div_iff₀ hp_pos (by positivity)]
    have hpoly : (31 : ℝ) * 77 * ((m : ℝ) ^ 2 - 1) ≤
        ((p : ℝ) - 31) * (232 * (m : ℝ) - 4 * (p : ℝ) + 3) := by
      let r : ℝ := 28 * (m : ℝ) - (p : ℝ)
      have hr1 : 1 ≤ r := by
        have : (p : ℝ) + 1 ≤ 28 * (m : ℝ) := by exact_mod_cast hm_bounds.1
        dsimp only [r]; linarith
      have hr28 : r ≤ 28 := by
        have : 28 * (m : ℝ) ≤ (p : ℝ) + 28 := by exact_mod_cast hm_bounds.2
        dsimp only [r]; linarith
      have hp_eq : (p : ℝ) = 28 * (m : ℝ) - r := by dsimp only [r]; ring
      rw [hp_eq]
      by_cases hm5 : 5 ≤ m
      · have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm5
        have hid : (28 * (m : ℝ) - r - 31) * (232 * (m : ℝ) - 4 * (28 * (m : ℝ) - r) + 3) -
            31 * 77 * ((m : ℝ) ^ 2 - 1) =
            (973 * (m : ℝ) ^ 2 - 3860 * (m : ℝ) - 4398) +
            (28 - r) * (8 * (m : ℝ) + 4 * r + 239) := by ring
        have h1 : 0 ≤ 973 * (m : ℝ) ^ 2 - 3860 * (m : ℝ) - 4398 := by nlinarith
        have h2 : 0 ≤ (28 - r) * (8 * (m : ℝ) + 4 * r + 239) := by nlinarith
        linarith
      · have hm_eq4 : m = 4 := by omega
        have hr11 : r ≤ 11 := by
          have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp101
          dsimp only [r]; rw [hm_eq4]; push_cast; linarith
        rw [hm_eq4]; push_cast
        have hid : (28 * (4 : ℝ) - r - 31) * (232 * 4 - 4 * (28 * 4 - r) + 3) - 31 * 77 * (4 ^ 2 - 1) =
            1085 + (11 - r) * (4 * r + 203) := by ring
        nlinarith
    have hdiv : (31 : ℝ) ≤ ((p : ℝ) - 31) * alpha := by
      dsimp only [alpha]
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      linarith
    linarith
  have hfejer_step : ∀ (R : Multiset (Fin 3 → ZMod p)) (Y : Finset (Fin 3 → ZMod p)),
      R ≤ s → R0 ≤ R.card →
      ∃ a ∈ R, (Y.card : ℝ) + alpha * (Y.card : ℝ) * (1 - (Y.card : ℝ) / (p : ℝ) ^ 3) ≤
        (Y.card : ℝ) + (shiftBoundary Y a : ℝ) := by
    intro R Y hR_le hR_card
    have hR_no : ¬ HasZeroSumLe p R := fun ⟨t, ht_le, ht_ne, ht_c, ht_s⟩ =>
      hno ⟨t, ht_le.trans hR_le, ht_ne, ht_c, ht_s⟩
    have hR_pos : 0 < R.card := by dsimp only [R0] at hR_card; omega
    obtain ⟨a, ha_mem, ha_ineq⟩ := fejer_parseval_step hp hp3 hm2 hmp hR_pos hR_no Y
    refine ⟨a, ha_mem, ?_⟩
    have hp_pos : (0 : ℝ) < p := by positivity
    have hR_R : (0 : ℝ) < (R.card : ℝ) := by positivity
    have hR0_R : (0 : ℝ) < (R0 : ℝ) := by dsimp only [R0]; positivity
    have hL2_pos : (0 : ℝ) ≤ (4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2 := by
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hmR : (m : ℝ) ≤ p := by exact_mod_cast hmp
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hid : (4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2 =
          (p : ℝ) * (m : ℝ) * ((3 * (p : ℝ) - 3) + ((p : ℝ) - (m : ℝ))) := by ring
      rw [hid]
      exact mul_nonneg (mul_nonneg (by linarith only [hpR]) hm0) (by linarith only [hpR, hmR])
    have hR_le_R : (R0 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_card
    have hY_le_p3 : (Y.card : ℝ) ≤ (p : ℝ) ^ 3 := by
      have hcard : (Finset.univ : Finset (Fin 3 → ZMod p)).card = p ^ 3 := by
        simp [Fintype.card_pi, ZMod.card]
      exact_mod_cast (hcard ▸ Finset.card_le_card (Finset.subset_univ Y))
    have hY_nn : 0 ≤ (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hY_le_p3])
    have hgap0 : (3 : ℝ) * ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) =
        alpha * ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ)) := by
      dsimp only [alpha, R0]
      push_cast
      have hm1 : ((m : ℝ) ^ 2 - 1) ≠ 0 := by
        have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
        nlinarith only [hmR]
      field_simp [hm1]
      ring
    have hrate :
        ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R.card : ℝ) ≤
        ((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R0 : ℝ) := by
      have hsub : ((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R0 : ℝ) -
          ((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R.card : ℝ) =
          ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2) * ((R.card : ℝ) - (R0 : ℝ)) := by ring
      have hnn := mul_nonneg hL2_pos (sub_nonneg.mpr hR_le_R)
      linarith only [hsub, hnn]
    have hcomb :
        alpha * ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ)) * ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) * (R.card : ℝ) ≤
        ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a : ℝ) * (R.card : ℝ) := by
      calc _ = 3 * (((m : ℝ) ^ 2 * (R0 : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R.card : ℝ)) *
                ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) := by rw [← hgap0]; ring
        _ ≤ 3 * (((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) * (R0 : ℝ)) *
                ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) := by
              have := mul_le_mul_of_nonneg_right hrate hY_nn; linarith only [this]
        _ = (R0 : ℝ) * ((3 : ℝ) * ((m : ℝ) ^ 2 * (R.card : ℝ) - ((4 * (p : ℝ) - 3) * (p : ℝ) * (m : ℝ) - (p : ℝ) * (m : ℝ) ^ 2)) *
                (Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) := by ring
        _ ≤ (R0 : ℝ) * (((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R.card : ℝ) * (p : ℝ) ^ 3) * (shiftBoundary Y a : ℝ)) :=
              mul_le_mul_of_nonneg_left ha_ineq (le_of_lt hR0_R)
        _ = _ := by ring
    have hfac_pos : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (R.card : ℝ) := by
      have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      have : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by nlinarith only [hmR]
      positivity
    have hsb_ge : alpha * ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) ≤
        (p : ℝ) ^ 3 * (shiftBoundary Y a : ℝ) := by
      have hcomb' : ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (R.card : ℝ)) *
            (alpha * ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ)))) ≤
          ((m : ℝ) * ((m : ℝ) ^ 2 - 1) * (R0 : ℝ) * (R.card : ℝ)) *
            ((p : ℝ) ^ 3 * (shiftBoundary Y a : ℝ)) := by
        linarith only [hcomb]
      exact le_of_mul_le_mul_left hcomb' hfac_pos
    have hdiv_ge : alpha * (Y.card : ℝ) * (1 - (Y.card : ℝ) / (p : ℝ) ^ 3) ≤ (shiftBoundary Y a : ℝ) := by
      have hrew : alpha * (Y.card : ℝ) * (1 - (Y.card : ℝ) / (p : ℝ) ^ 3) =
          alpha * ((Y.card : ℝ) * ((p : ℝ) ^ 3 - (Y.card : ℝ))) / (p : ℝ) ^ 3 := by
        field_simp [ne_of_gt hp_pos]
      rw [hrew, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hgrow_half : ∀ (S' : Multiset (Fin 3 → ZMod p)),
      S' ≤ s → R0 + (p - 1) / 2 ≤ S'.card →
      ∃ T : Multiset (Fin 3 → ZMod p), T ≤ S' ∧ T.card = (p - 1) / 2 ∧
        p ^ 3 + 1 < 2 * (subsetSums T).card := by
    intro S' hS'_le hS'_card
    let t1 : ℕ := p / 8
    let t2 : ℕ := (p - 1) / 2 - t1
    have ht12 : t1 + t2 = (p - 1) / 2 := by dsimp only [t1, t2]; omega
    have hstage1 : ∀ k ≤ t1, ∃ T : Multiset (Fin 3 → ZMod p), T ≤ S' ∧ T.card = k ∧
        (p ^ 3 ≤ 32768 * (subsetSums T).card ∨ ((4 + (k : ℝ)) / 4) ^ 3 ≤ ((subsetSums T).card : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨0, Multiset.zero_le S', by simp, Or.inr (by simp [subsetSums_zero])⟩
      | succ k ih =>
        intro hk1
        obtain ⟨T, hT_le, hT_card, hT_inv⟩ := ih (by omega)
        have hrem_le : S' - T ≤ s := (Multiset.sub_le_self S' T).trans hS'_le
        have hrem_card : R0 ≤ (S' - T).card := by rw [Multiset.card_sub hT_le, hT_card]; omega
        have hrem_no : ¬ HasZeroSumLe p (S' - T) := fun ⟨t, ht_le, ht_ne, ht_c, ht_s⟩ =>
          hno ⟨t, ht_le.trans hrem_le, ht_ne, ht_c, ht_s⟩
        have hrem_3p : 3 * p - 2 ≤ (S' - T).card := by dsimp only [R0] at hrem_card; omega
        rcases hT_inv with hbig | hcur
        ·
          have hne : S' - T ≠ 0 := by intro h0; rw [h0] at hrem_3p; simp at hrem_3p; omega
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          refine ⟨a ::ₘ T, ?_, by simp [hT_card], Or.inl ?_⟩
          · have : ({a} : Multiset (Fin 3 → ZMod p)) ≤ S' - T := Multiset.singleton_le.mpr ha
            calc a ::ₘ T = {a} + T := by simp
              _ ≤ (S' - T) + T := add_le_add_left this T
              _ = S' := tsub_add_cancel_of_le hT_le
          · rw [card_subsetSums_cons]; omega
        · by_cases hbig : p ^ 3 ≤ 32768 * (subsetSums T).card
          · have hne : S' - T ≠ 0 := by intro h0; rw [h0] at hrem_3p; simp at hrem_3p; omega
            obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
            refine ⟨a ::ₘ T, ?_, by simp [hT_card], Or.inl ?_⟩
            · have : ({a} : Multiset (Fin 3 → ZMod p)) ≤ S' - T := Multiset.singleton_le.mpr ha
              calc a ::ₘ T = {a} + T := by simp
                _ ≤ (S' - T) + T := add_le_add_left this T
                _ = S' := tsub_add_cancel_of_le hT_le
            · rw [card_subsetSums_cons]; omega
          · obtain ⟨a, ha, hgrow⟩ :=
              loomis_whitney_cubic_step hp hp3 hrem_3p hrem_no (subsetSums T) k (by omega) hcur
            refine ⟨a ::ₘ T, ?_, by simp [hT_card], Or.inr ?_⟩
            · have : ({a} : Multiset (Fin 3 → ZMod p)) ≤ S' - T := Multiset.singleton_le.mpr ha
              calc a ::ₘ T = {a} + T := by simp
                _ ≤ (S' - T) + T := add_le_add_left this T
                _ = S' := tsub_add_cancel_of_le hT_le
            · conv_rhs => rw [card_subsetSums_cons, Nat.cast_add]
              exact hgrow
    obtain ⟨T1, hT1_le, hT1_card, hT1_inv⟩ := hstage1 t1 (le_refl t1)
    have hT1_ge : p ^ 3 ≤ 32768 * (subsetSums T1).card := by
      rcases hT1_inv with hbig | hcur
      · exact hbig
      · have ht1_ge : (p : ℝ) / 32 ≤ (4 + (t1 : ℝ)) / 4 := by
          have : p ≤ 8 * t1 + 7 := by dsimp only [t1]; omega
          have hR : (p : ℝ) ≤ 8 * (t1 : ℝ) + 7 := by exact_mod_cast this
          linarith
        have hcube : ((p : ℝ) / 32) ^ 3 ≤ ((4 + (t1 : ℝ)) / 4) ^ 3 :=
          pow_le_pow_left₀ (by positivity) ht1_ge 3
        have hR : (p : ℝ) ^ 3 ≤ 32768 * ((subsetSums T1).card : ℝ) := by
          have h32 : ((p : ℝ) / 32) ^ 3 = (p : ℝ) ^ 3 / 32768 := by ring
          rw [h32] at hcube
          linarith
        exact_mod_cast hR
    have hstage2 : ∀ j ≤ t2, ∃ T : Multiset (Fin 3 → ZMod p), T ≤ S' ∧ T.card = t1 + j ∧
        (p ^ 3 + 1 < 2 * (subsetSums T).card ∨
         (1 + alpha) ^ j * ((p : ℝ) ^ 3 - ((subsetSums T).card : ℝ)) ≤
           32767 * ((subsetSums T).card : ℝ)) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨T1, hT1_le, by simpa using hT1_card, Or.inr ?_⟩
        rw [pow_zero, one_mul]
        have hR : (p : ℝ) ^ 3 ≤ 32768 * ((subsetSums T1).card : ℝ) := by exact_mod_cast hT1_ge
        linarith
      | succ j ih =>
        intro hj1
        obtain ⟨T, hT_le, hT_card, hT_inv⟩ := ih (by omega)
        have hrem_le : S' - T ≤ s := (Multiset.sub_le_self S' T).trans hS'_le
        have hrem_card : R0 ≤ (S' - T).card := by rw [Multiset.card_sub hT_le, hT_card]; omega
        rcases hT_inv with hdone | hodds
        · have hne : S' - T ≠ 0 := by intro h0; rw [h0] at hrem_card; dsimp only [R0] at hrem_card; simp at hrem_card; omega
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          refine ⟨a ::ₘ T, ?_, by simp [hT_card]; omega, Or.inl ?_⟩
          · have : ({a} : Multiset (Fin 3 → ZMod p)) ≤ S' - T := Multiset.singleton_le.mpr ha
            calc a ::ₘ T = {a} + T := by simp
              _ ≤ (S' - T) + T := add_le_add_left this T
              _ = S' := tsub_add_cancel_of_le hT_le
          · rw [card_subsetSums_cons]; omega
        · obtain ⟨a, ha, hgrow⟩ := hfejer_step (S' - T) (subsetSums T) hrem_le hrem_card
          refine ⟨a ::ₘ T, ?_, by simp [hT_card]; omega, ?_⟩
          · have : ({a} : Multiset (Fin 3 → ZMod p)) ≤ S' - T := Multiset.singleton_le.mpr ha
            calc a ::ₘ T = {a} + T := by simp
              _ ≤ (S' - T) + T := add_le_add_left this T
              _ = S' := tsub_add_cancel_of_le hT_le
          · right
            set Y0 : ℝ := ((subsetSums T).card : ℝ)
            set Y1 : ℝ := ((subsetSums (a ::ₘ T)).card : ℝ)
            have hY1_eq : Y1 = Y0 + (shiftBoundary (subsetSums T) a : ℝ) := by
              dsimp only [Y1, Y0]; rw [card_subsetSums_cons, Nat.cast_add]
            have hY0_pos : 0 < Y0 := by
              have h0 : (0 : Fin 3 → ZMod p) ∈ subsetSums T := by
                rw [subsetSums, Finset.mem_image]
                exact ⟨0, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.zero_le T)), rfl⟩
              have : 0 < (subsetSums T).card := Finset.card_pos.mpr ⟨0, h0⟩
              dsimp only [Y0]; exact_mod_cast this
            have hY0_le : Y0 ≤ (p : ℝ) ^ 3 := by
              have hcard : (Finset.univ : Finset (Fin 3 → ZMod p)).card = p ^ 3 := by
                simp [Fintype.card_pi, ZMod.card]
              dsimp only [Y0]
              exact_mod_cast (hcard ▸ Finset.card_le_card (Finset.subset_univ (subsetSums T)))
            have hY1_ge : Y0 + alpha * Y0 * (1 - Y0 / (p : ℝ) ^ 3) ≤ Y1 := by
              rwa [hY1_eq]
            have hlog_step : Y0 * (((p : ℝ) ^ 3 - Y1) * (1 + alpha)) ≤ ((p : ℝ) ^ 3 - Y0) * Y1 := by
              have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
              have h1 : alpha * Y0 * ((p : ℝ) ^ 3 - Y0) ≤ (p : ℝ) ^ 3 * (Y1 - Y0) := by
                have hrew : alpha * Y0 * (1 - Y0 / (p : ℝ) ^ 3) =
                    alpha * Y0 * ((p : ℝ) ^ 3 - Y0) / (p : ℝ) ^ 3 := by
                  field_simp [ne_of_gt hp3_pos]
                rw [hrew] at hY1_ge
                have := (div_le_iff₀ hp3_pos).mp (by linarith only [hY1_ge] :
                  alpha * Y0 * ((p : ℝ) ^ 3 - Y0) / (p : ℝ) ^ 3 ≤ Y1 - Y0)
                linarith only [this]
              have hid : (p : ℝ) ^ 3 * (((p : ℝ) ^ 3 - Y0) * Y1 - Y0 * (((p : ℝ) ^ 3 - Y1) * (1 + alpha))) =
                  (p : ℝ) ^ 3 * ((p : ℝ) ^ 3 * (Y1 - Y0) - alpha * Y0 * ((p : ℝ) ^ 3 - Y0)) +
                  (p : ℝ) ^ 3 * (alpha * Y0 * (Y1 - Y0)) := by ring
              have hnonneg : 0 ≤ (p : ℝ) ^ 3 * (((p : ℝ) ^ 3 - Y0) * Y1 - Y0 * (((p : ℝ) ^ 3 - Y1) * (1 + alpha))) := by
                rw [hid]
                have hdiff_nn : 0 ≤ Y1 - Y0 := by
                  have : 0 ≤ (shiftBoundary (subsetSums T) a : ℝ) := Nat.cast_nonneg _
                  linarith only [hY1_eq, this]
                have ht1 : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) ^ 3 * (Y1 - Y0) - alpha * Y0 * ((p : ℝ) ^ 3 - Y0)) :=
                  mul_nonneg (le_of_lt hp3_pos) (sub_nonneg.mpr h1)
                have ht2 : 0 ≤ (p : ℝ) ^ 3 * (alpha * Y0 * (Y1 - Y0)) :=
                  mul_nonneg (le_of_lt hp3_pos) (mul_nonneg (mul_nonneg (le_of_lt halpha_pos) (le_of_lt hY0_pos)) hdiff_nn)
                linarith only [ht1, ht2]
              have hdiff : 0 ≤ ((p : ℝ) ^ 3 - Y0) * Y1 - Y0 * (((p : ℝ) ^ 3 - Y1) * (1 + alpha)) :=
                nonneg_of_mul_nonneg_right hnonneg hp3_pos
              linarith only [hdiff]
            have hpow_nn : 0 ≤ (1 + alpha) ^ j := by positivity
            have hY1_nn : 0 ≤ Y1 := by dsimp only [Y1]; exact Nat.cast_nonneg _
            have hmul : Y0 * ((1 + alpha) ^ (j + 1) * ((p : ℝ) ^ 3 - Y1)) ≤
                Y0 * (32767 * Y1) := by
              calc Y0 * ((1 + alpha) ^ (j + 1) * ((p : ℝ) ^ 3 - Y1))
                  = (1 + alpha) ^ j * (Y0 * (((p : ℝ) ^ 3 - Y1) * (1 + alpha))) := by
                    rw [pow_succ]; ring
                _ ≤ (1 + alpha) ^ j * (((p : ℝ) ^ 3 - Y0) * Y1) :=
                    mul_le_mul_of_nonneg_left hlog_step hpow_nn
                _ = ((1 + alpha) ^ j * ((p : ℝ) ^ 3 - Y0)) * Y1 := by ring
                _ ≤ (32767 * Y0) * Y1 :=
                    mul_le_mul_of_nonneg_right hodds hY1_nn
                _ = Y0 * (32767 * Y1) := by ring
            exact le_of_mul_le_mul_left hmul hY0_pos
    obtain ⟨T, hT_le, hT_card, hT_inv⟩ := hstage2 t2 (le_refl t2)
    refine ⟨T, hT_le, by omega, ?_⟩
    rcases hT_inv with hdone | hodds
    · exact hdone
    ·
      have hexp_step : Real.exp (alpha / (1 + alpha)) ≤ 1 + alpha := by
        have h1 := Real.add_one_le_exp (-(alpha / (1 + alpha)))
        have hrew : -(alpha / (1 + alpha)) + 1 = (1 + alpha)⁻¹ := by
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + alpha)]; ring
        rw [hrew, Real.exp_neg] at h1
        have hpos1 : 0 < 1 + alpha := by linarith
        have hpos2 : 0 < Real.exp (alpha / (1 + alpha)) := Real.exp_pos _
        rw [inv_le_inv₀ hpos1 hpos2] at h1
        exact h1
      have hpow_ge : Real.exp ((t2 : ℝ) * (alpha / (1 + alpha))) ≤ (1 + alpha) ^ t2 := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_step t2
      have harg_ge : (11 : ℝ) ≤ (t2 : ℝ) * (alpha / (1 + alpha)) := by
        have ht2_nat : 11 * p ≤ 31 * t2 := by dsimp only [t2, t1]; omega
        have ht2_R : (11 : ℝ) * (p : ℝ) ≤ 31 * (t2 : ℝ) := by exact_mod_cast ht2_nat
        have hp_pos : (0 : ℝ) < p := by positivity
        calc (11 : ℝ) ≤ (t2 : ℝ) * (31 / (p : ℝ)) := by
              rw [mul_div_assoc', le_div_iff₀ hp_pos]; linarith
          _ ≤ (t2 : ℝ) * (alpha / (1 + alpha)) :=
              mul_le_mul_of_nonneg_left halpha_rate (Nat.cast_nonneg _)
      have h32768 : (32768 : ℝ) < (1 + alpha) ^ t2 :=
        lt_of_lt_of_le exp_eleven_gt_32768 (le_trans (Real.exp_le_exp.mpr harg_ge) hpow_ge)
      by_contra hle
      have hleR : (2 : ℝ) * ((subsetSums T).card : ℝ) ≤ (p : ℝ) ^ 3 + 1 := by
        exact_mod_cast (show 2 * (subsetSums T).card ≤ p ^ 3 + 1 by omega)
      have hp3_big : (1030301 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp101
        have : (101 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hpR 3
        norm_num at this
        exact this
      have hdiff_pos : (0 : ℝ) < (p : ℝ) ^ 3 - ((subsetSums T).card : ℝ) := by linarith only [hleR, hp3_big]
      have hstrict : (32768 : ℝ) * ((p : ℝ) ^ 3 - ((subsetSums T).card : ℝ)) <
          (1 + alpha) ^ t2 * ((p : ℝ) ^ 3 - ((subsetSums T).card : ℝ)) :=
        mul_lt_mul_of_pos_right h32768 hdiff_pos
      linarith only [hleR, hp3_big, hstrict, hodds]
  obtain ⟨T₁, hT₁_le, hT₁_card, hT₁_big⟩ := hgrow_half s (le_refl s) (by dsimp only [R0]; omega)
  have hrem_card : R0 + (p - 1) / 2 ≤ (s - T₁).card := by
    rw [Multiset.card_sub hT₁_le, hT₁_card]; dsimp only [R0]; omega
  obtain ⟨T₂, hT₂_le, hT₂_card, hT₂_big⟩ :=
    hgrow_half (s - T₁) (Multiset.sub_le_self s T₁) hrem_card
  have hT12_le : T₁ + T₂ ≤ s := by
    calc T₁ + T₂ ≤ T₁ + (s - T₁) := add_le_add_right hT₂_le T₁
      _ = s := add_tsub_cancel_of_le hT₁_le
  exact hno (hasZeroSumLe_of_two_halves hT12_le (by omega) (by omega))

end C53a
