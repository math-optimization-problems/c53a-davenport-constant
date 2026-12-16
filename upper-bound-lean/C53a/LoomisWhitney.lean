module

public import C53a.Rank2Lift
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic


@[expose] public section

open Finset BigOperators

namespace C53a


def shiftBoundary {G : Type*} [AddCommGroup G] [DecidableEq G] (Y : Finset G) (a : G) : ℕ :=
  ((Y.image (· + a)) \ Y).card

theorem shiftBoundary_add_inter {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) (a : G) :
    shiftBoundary Y a + ((Y.image (· + a)) ∩ Y).card = Y.card := by
  unfold shiftBoundary
  rw [Finset.card_sdiff_add_card_inter, Finset.card_image_of_injective _ (add_left_injective a)]

theorem shiftBoundary_le_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) (a : G) : shiftBoundary Y a ≤ Y.card := by
  have := shiftBoundary_add_inter Y a; omega

theorem shiftBoundary_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) (a b : G) :
    shiftBoundary Y (a + b) ≤ shiftBoundary Y a + shiftBoundary Y b := by
  unfold shiftBoundary
  have hsub : (Y.image (· + (a + b))) \ Y ⊆
      (((Y.image (· + a)) \ Y).image (· + b)) ∪ ((Y.image (· + b)) \ Y) := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_image] at hz
    obtain ⟨⟨y, hy, rfl⟩, hnotY⟩ := hz
    rw [Finset.mem_union]
    by_cases hya : y + a ∈ Y
    · right
      rw [Finset.mem_sdiff, Finset.mem_image]
      exact ⟨⟨y + a, hya, by abel⟩, hnotY⟩
    · left
      rw [Finset.mem_image]
      refine ⟨y + a, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, hya⟩, by abel⟩
  calc ((Y.image (· + (a + b))) \ Y).card
      ≤ ((((Y.image (· + a)) \ Y).image (· + b)) ∪ ((Y.image (· + b)) \ Y)).card :=
        Finset.card_le_card hsub
    _ ≤ (((Y.image (· + a)) \ Y).image (· + b)).card + ((Y.image (· + b)) \ Y).card :=
        Finset.card_union_le _ _
    _ = ((Y.image (· + a)) \ Y).card + ((Y.image (· + b)) \ Y).card := by
        rw [Finset.card_image_of_injective _ (add_left_injective b)]

theorem shiftBoundary_nsmul_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) (a : G) : ∀ t : ℕ, shiftBoundary Y (t • a) ≤ t * shiftBoundary Y a
  | 0 => by simp [shiftBoundary]
  | t + 1 => by
    rw [succ_nsmul, Nat.succ_mul]
    exact le_trans (shiftBoundary_add_le Y (t • a) a)
      (Nat.add_le_add_right (shiftBoundary_nsmul_le Y a t) _)

theorem count_le_of_no_short_zeroSum {p : ℕ} (hp : p.Prime)
    {R : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p R) :
    (0 : Fin 3 → ZMod p) ∉ R ∧ ∀ v : Fin 3 → ZMod p, R.count v ≤ p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · intro h0
    apply hno
    exact ⟨{0}, Multiset.singleton_le.mpr h0, Multiset.singleton_ne_zero 0, by simp; omega, by simp⟩
  · intro v
    by_contra hgt
    push Not at hgt
    have hp_le : p ≤ R.count v := by omega
    apply hno
    refine ⟨Multiset.replicate p v, Multiset.le_count_iff_replicate_le.mp hp_le, ?_, by simp, ?_⟩
    · intro h0
      have hc := congrArg Multiset.card h0
      simp at hc; omega
    · simp only [Multiset.sum_replicate]
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem doubling_step {p : ℕ} (hp : p.Prime)
    {R : Multiset (Fin 3 → ZMod p)} (hR_pos : 0 < R.card) (hno : ¬ HasZeroSumLe p R)
    (Y : Finset (Fin 3 → ZMod p)) :
    ∃ a ∈ R, R.card * Y.card ≤ R.card * shiftBoundary Y a + Y.card * (Y.card - 1) * (p - 1) := by
  classical
  have ⟨h0not, hcnt⟩ := count_le_of_no_short_zeroSum hp hno
  obtain ⟨f, hf_le⟩ := multiset_indexed_sub R (le_refl R.card)
  have hf_eq : Finset.univ.val.map f = R :=
    Multiset.eq_of_le_of_card_le hf_le (by simp)
  have hinter_eq : ∀ a : Fin 3 → ZMod p,
      ((Y.image (· + a)) ∩ Y).card = ((Y ×ˢ Y).filter (fun xy => xy.1 - xy.2 = a)).card := by
    intro a
    refine Finset.card_bij (fun z _ => (z, z - a)) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_inter, Finset.mem_image] at hz
      obtain ⟨⟨y, hy, rfl⟩, hyaz⟩ := hz
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hyaz, by simpa using hy⟩, by ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring⟩
    · intro z₁ _ z₂ _ heq; exact congrArg Prod.fst heq
    · intro xy hxy
      rw [Finset.mem_filter, Finset.mem_product] at hxy
      refine ⟨xy.1, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨xy.2, hxy.1.2, ?_⟩, hxy.1.1⟩, ?_⟩
      · ext i; have := congrFun hxy.2 i; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linear_combination -this
      · refine Prod.ext rfl (funext fun i => ?_)
        have := congrFun hxy.2 i; simp only [Pi.sub_apply] at this ⊢; linear_combination this
  have hsum_inter : (∑ i : Fin R.card, ((Y.image (· + f i)) ∩ Y).card) ≤
      Y.card * (Y.card - 1) * (p - 1) := by
    have h1 : (∑ i : Fin R.card, ((Y.image (· + f i)) ∩ Y).card) =
        ∑ xy ∈ (Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2),
          (Finset.univ.filter (fun i : Fin R.card => f i = xy.1 - xy.2)).card := by
      have ha : ∀ i : Fin R.card, ((Y.image (· + f i)) ∩ Y).card =
          ∑ xy ∈ (Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2),
            if f i = xy.1 - xy.2 then 1 else 0 := by
        intro i
        rw [hinter_eq, ← Finset.card_filter]
        congr 1
        ext xy
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨h1, h2⟩, hdiff⟩
          refine ⟨⟨⟨h1, h2⟩, ?_⟩, hdiff.symm⟩
          intro heq
          rw [heq, sub_self] at hdiff
          have hfi : f i ∈ R := by
            rw [← hf_eq]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
          rw [← hdiff] at hfi
          exact h0not hfi
        · rintro ⟨⟨⟨h1, h2⟩, _⟩, hdiff⟩
          exact ⟨⟨h1, h2⟩, hdiff.symm⟩
      rw [Finset.sum_congr rfl (fun i _ => ha i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    have hcnt_f : ∀ v : Fin 3 → ZMod p,
        (Finset.univ.filter (fun i : Fin R.card => f i = v)).card ≤ p - 1 := by
      intro v
      have hEq : (Finset.univ.filter (fun i : Fin R.card => f i = v)).card = R.count v := by
        conv_rhs => rw [← hf_eq]
        rw [Multiset.count_map]
        change (Finset.univ.val.filter (fun i : Fin R.card => f i = v)).card =
            (Finset.univ.val.filter (fun i : Fin R.card => v = f i)).card
        congr 2; ext i; exact eq_comm
      rw [hEq]; exact hcnt v
    have hcard_off : ((Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2)).card = Y.card * (Y.card - 1) := by
      have hdiag : ((Y ×ˢ Y).filter (fun xy => xy.1 = xy.2)).card = Y.card := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy; exact (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
        · intro xy₁ h1 xy₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (e1.symm.trans (heq.trans e2))
        · intro y hy; exact ⟨(y, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hy⟩, rfl⟩, rfl⟩
      have htot : ((Y ×ˢ Y).filter (fun xy => xy.1 = xy.2)).card +
          ((Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2)).card = (Y ×ˢ Y).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext xy; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hdiag, Finset.card_product] at htot
      have hmul : Y.card * Y.card = Y.card + Y.card * (Y.card - 1) := by
        cases Y.card with
        | zero => simp
        | succ k => simp [Nat.mul_succ]; ring
      omega
    calc ∑ xy ∈ (Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2),
            (Finset.univ.filter (fun i : Fin R.card => f i = xy.1 - xy.2)).card
        ≤ ∑ _xy ∈ (Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2), (p - 1) :=
          Finset.sum_le_sum fun xy _ => hcnt_f (xy.1 - xy.2)
      _ = ((Y ×ˢ Y).filter (fun xy => xy.1 ≠ xy.2)).card * (p - 1) := by simp
      _ = Y.card * (Y.card - 1) * (p - 1) := by rw [hcard_off]
  have hsum_tot : (∑ i : Fin R.card, shiftBoundary Y (f i)) +
      (∑ i : Fin R.card, ((Y.image (· + f i)) ∩ Y).card) = R.card * Y.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [shiftBoundary_add_inter]
    simp
  have hne : (Finset.univ : Finset (Fin R.card)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hR_pos⟩⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => shiftBoundary Y (f i)) hne
  have hle_max : (∑ i : Fin R.card, shiftBoundary Y (f i)) ≤ R.card * shiftBoundary Y (f i₀) := by
    calc ∑ i : Fin R.card, shiftBoundary Y (f i)
        ≤ ∑ _i : Fin R.card, shiftBoundary Y (f i₀) :=
          Finset.sum_le_sum fun i hi => hi₀_max i hi
      _ = R.card * shiftBoundary Y (f i₀) := by simp
  have hf_mem : f i₀ ∈ R := by
    rw [← hf_eq]; exact Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
  exact ⟨f i₀, hf_mem, by omega⟩


def cross3 {p : ℕ} (u v : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem dot3_cross3_left {p : ℕ} (u v : Fin 3 → ZMod p) : dot3 (cross3 u v) u = 0 := by
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem dot3_cross3_right {p : ℕ} (u v : Fin 3 → ZMod p) : dot3 (cross3 u v) v = 0 := by
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem exists_smul_of_cross3_eq_zero {p : ℕ} (hp : p.Prime) {u v : Fin 3 → ZMod p}
    (hu : u ≠ 0) (hcr : cross3 u v = 0) : ∃ t : ZMod p, v = t • u := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun hcr 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun hcr 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun hcr 2
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 * (u 0)⁻¹, ?_⟩
    ext i; fin_cases i
    · change v 0 = v 0 * (u 0)⁻¹ * u 0; field_simp [hu0]
    · change v 1 = v 0 * (u 0)⁻¹ * u 1; field_simp [hu0]; linear_combination h2
    · change v 2 = v 0 * (u 0)⁻¹ * u 2; field_simp [hu0]; linear_combination -h1
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 * (u 1)⁻¹, ?_⟩
      ext i; fin_cases i
      · change v 0 = v 1 * (u 1)⁻¹ * u 0
        rw [hu0, mul_zero]
        have : u 1 * v 0 = 0 := by linear_combination -h2 + v 1 * hu0
        exact (mul_eq_zero.mp this).resolve_left hu1
      · change v 1 = v 1 * (u 1)⁻¹ * u 1; field_simp [hu1]
      · change v 2 = v 1 * (u 1)⁻¹ * u 2; field_simp [hu1]; linear_combination h0
    · push Not at hu1
      have hu2 : u 2 ≠ 0 := by
        intro h2z; apply hu; ext i; fin_cases i <;> assumption
      refine ⟨v 2 * (u 2)⁻¹, ?_⟩
      ext i; fin_cases i
      · change v 0 = v 2 * (u 2)⁻¹ * u 0
        rw [hu0, mul_zero]
        have : u 2 * v 0 = 0 := by linear_combination h1 + v 2 * hu0
        exact (mul_eq_zero.mp this).resolve_left hu2
      · change v 1 = v 2 * (u 2)⁻¹ * u 1
        rw [hu1, mul_zero]
        have : u 2 * v 1 = 0 := by linear_combination -h0 + v 2 * hu1
        exact (mul_eq_zero.mp this).resolve_left hu2
      · change v 2 = v 2 * (u 2)⁻¹ * u 2; field_simp [hu2]

theorem exists_basis_in_multiset {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {R : Multiset (Fin 3 → ZMod p)} (hR : 3 * p - 2 ≤ R.card) (hno : ¬ HasZeroSumLe p R) :
    ∃ e₀ ∈ R, ∃ e₁ ∈ R, ∃ e₂ ∈ R, dot3 (cross3 e₀ e₁) e₂ ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have ⟨h0not, _⟩ := count_le_of_no_short_zeroSum hp hno
  have hR_ne : R ≠ 0 := by intro h0; rw [h0] at hR; simp at hR; omega
  obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero hR_ne
  have he₀_ne : e₀ ≠ 0 := fun h => h0not (h ▸ he₀)
  obtain ⟨c₀, hc₀⟩ : ∃ c : Fin 3, e₀ c ≠ 0 := by
    by_contra hall; push Not at hall; exact he₀_ne (funext hall)
  let η : Fin 3 → ZMod p := liftOrtho c₀ e₀ ![1, 0]
  have ⟨hη_dot, hη_drop⟩ := liftOrtho_spec hp c₀ hc₀ ![1, 0]
  have hη_ne : η ≠ 0 := by
    intro h0
    have h := congrFun hη_drop 0
    change (dropCoord c₀ η) 0 = 1 at h
    rw [h0, map_zero] at h
    exact one_ne_zero h.symm
  have hη_cnt := (plane_counts_of_no_short_zeroSum hp hp3 hno hη_ne).1
  have hex_e₁ : ∃ e₁ ∈ R, dot3 η e₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hfilt : R.filter (fun v => dot3 η v = 0) = R :=
      Multiset.filter_eq_self.mpr hall
    rw [hfilt] at hη_cnt; omega
  obtain ⟨e₁, he₁, he₁_dot⟩ := hex_e₁
  have hcr_ne : cross3 e₀ e₁ ≠ 0 := by
    intro hcr0
    obtain ⟨t, rfl⟩ := exists_smul_of_cross3_eq_zero hp he₀_ne hcr0
    rw [dot3_smul_right, hη_dot, mul_zero] at he₁_dot
    exact he₁_dot rfl
  have hξ_cnt := (plane_counts_of_no_short_zeroSum hp hp3 hno hcr_ne).1
  have hex_e₂ : ∃ e₂ ∈ R, dot3 (cross3 e₀ e₁) e₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hfilt : R.filter (fun v => dot3 (cross3 e₀ e₁) v = 0) = R :=
      Multiset.filter_eq_self.mpr hall
    rw [hfilt] at hξ_cnt; omega
  obtain ⟨e₂, he₂, hdet⟩ := hex_e₂
  exact ⟨e₀, he₀, e₁, he₁, e₂, he₂, hdet⟩

noncomputable def basisEquiv {p : ℕ} (hp : p.Prime) (e₀ e₁ e₂ : Fin 3 → ZMod p)
    (hdet : dot3 (cross3 e₀ e₁) e₂ ≠ 0) : (Fin 3 → ZMod p) ≃+ (Fin 3 → ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (Fin 3 → ZMod p) →+ (Fin 3 → ZMod p) :=
    { toFun := fun x => x 0 • e₀ + x 1 • e₁ + x 2 • e₂
      map_zero' := by simp
      map_add' := fun x y => by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let z := x - y
    have hz : z 0 • e₀ + z 1 • e₁ + z 2 • e₂ = 0 := h0
    have hz2 : z 2 = 0 := by
      have hd : dot3 (cross3 e₀ e₁) (z 0 • e₀ + z 1 • e₁ + z 2 • e₂) = 0 := by rw [hz, dot3_zero_right]
      rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, zero_add, zero_add] at hd
      exact (mul_eq_zero.mp hd).resolve_right hdet
    have hdet1 : dot3 (cross3 e₁ e₂) e₀ = dot3 (cross3 e₀ e₁) e₂ := by
      simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hdet2 : dot3 (cross3 e₂ e₀) e₁ = dot3 (cross3 e₀ e₁) e₂ := by
      simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hz0 : z 0 = 0 := by
      have hd : dot3 (cross3 e₁ e₂) (z 0 • e₀ + z 1 • e₁ + z 2 • e₂) = 0 := by rw [hz, dot3_zero_right]
      rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, add_zero, add_zero, hdet1] at hd
      exact (mul_eq_zero.mp hd).resolve_right hdet
    have hz1 : z 1 = 0 := by
      have hd : dot3 (cross3 e₂ e₀) (z 0 • e₀ + z 1 • e₁ + z 2 • e₂) = 0 := by rw [hz, dot3_zero_right]
      rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, add_zero, zero_add, hdet2] at hd
      exact (mul_eq_zero.mp hd).resolve_right hdet
    have hz_all : z = 0 := by ext i; fin_cases i <;> assumption
    exact sub_eq_zero.mp hz_all
  exact AddEquiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem basisEquiv_stdBasis {p : ℕ} (hp : p.Prime) (e₀ e₁ e₂ : Fin 3 → ZMod p)
    (hdet : dot3 (cross3 e₀ e₁) e₂ ≠ 0) :
    basisEquiv hp e₀ e₁ e₂ hdet (stdBasis 3 p 0) = e₀ ∧
    basisEquiv hp e₀ e₁ e₂ hdet (stdBasis 3 p 1) = e₁ ∧
    basisEquiv hp e₀ e₁ e₂ hdet (stdBasis 3 p 2) = e₂ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; simp [basisEquiv, stdBasis])


theorem loomis_whitney_3d {p : ℕ} [NeZero p] (A : Finset (Fin 3 → ZMod p)) :
    A.card ^ 2 ≤
      (A.image (dropCoord 0)).card * (A.image (dropCoord 1)).card * (A.image (dropCoord 2)).card := by
  classical
  let P0 := A.image (dropCoord 0)
  let P1 := A.image (dropCoord 1)
  let P2 := A.image (dropCoord 2)
  let B : ZMod p → Finset (Fin 3 → ZMod p) := fun x => A.filter (fun v => v 0 = x)
  let a : ZMod p → ℕ := fun x => (P2.filter (fun w => w 0 = x)).card
  let b : ZMod p → ℕ := fun x => (P1.filter (fun w => w 0 = x)).card
  have hsum_B : (∑ x : ZMod p, (B x).card) = A.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp [B]
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hxy ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hsum_a : (∑ x : ZMod p, a x) = P2.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]
      intro w h1 h2; exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_b : (∑ x : ZMod p, b x) = P1.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]
      intro w h1 h2; exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hB_le_P0 : ∀ x : ZMod p, (B x).card ≤ P0.card := by
    intro x
    have hinj : Set.InjOn (dropCoord 0) (B x : Set (Fin 3 → ZMod p)) := by
      intro u hu v hv heq
      have hu0 : u 0 = x := (Finset.mem_filter.mp hu).2
      have hv0 : v 0 = x := (Finset.mem_filter.mp hv).2
      ext i
      fin_cases i
      · exact hu0.trans hv0.symm
      · exact congrFun heq 0
      · exact congrFun heq 1
    calc (B x).card = ((B x).image (dropCoord 0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P0.card := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hB_le_ab : ∀ x : ZMod p, (B x).card ≤ a x * b x := by
    intro x
    let f : (Fin 3 → ZMod p) → (Fin 2 → ZMod p) × (Fin 2 → ZMod p) :=
      fun v => (dropCoord 2 v, dropCoord 1 v)
    have hinj : Set.InjOn f (B x : Set (Fin 3 → ZMod p)) := by
      intro u _ v _ heq
      have h2 := congrArg Prod.fst heq
      have h1 := congrArg Prod.snd heq
      ext i; fin_cases i
      · exact congrFun h2 0
      · exact congrFun h2 1
      · exact congrFun h1 1
    have hsub : (B x).image f ⊆ (P2.filter (fun w => w 0 = x)) ×ˢ (P1.filter (fun w => w 0 = x)) := by
      intro pair hpair
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpair
      have ⟨hvA, hv0⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_image.mpr ⟨v, hvA, rfl⟩, by simpa [f, dropCoord] using hv0⟩,
        ⟨Finset.mem_image.mpr ⟨v, hvA, rfl⟩, by simpa [f, dropCoord] using hv0⟩⟩
    calc (B x).card = ((B x).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((P2.filter (fun w => w 0 = x)) ×ˢ (P1.filter (fun w => w 0 = x))).card :=
          Finset.card_le_card hsub
      _ = a x * b x := Finset.card_product _ _
  suffices hR : ((A.card : ℝ) ^ 2) ≤ (P0.card : ℝ) * (P1.card : ℝ) * (P2.card : ℝ) by
    exact_mod_cast hR
  have hterm : ∀ x : ZMod p, ((B x).card : ℝ) ≤ Real.sqrt (P0.card : ℝ) * (Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) := by
    intro x
    have hsq : ((B x).card : ℝ) ^ 2 ≤ (P0.card : ℝ) * ((a x : ℝ) * (b x : ℝ)) := by
      have h1 : ((B x).card : ℝ) ≤ (P0.card : ℝ) := by exact_mod_cast hB_le_P0 x
      have h2 : ((B x).card : ℝ) ≤ (a x : ℝ) * (b x : ℝ) := by exact_mod_cast hB_le_ab x
      nlinarith [Nat.cast_nonneg (α := ℝ) (B x).card]
    have hrhs_eq : (Real.sqrt (P0.card : ℝ) * (Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ))) ^ 2 =
        (P0.card : ℝ) * ((a x : ℝ) * (b x : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnonneg : 0 ≤ Real.sqrt (P0.card : ℝ) * (Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) := by
      positivity
    nlinarith [sq_nonneg (((B x).card : ℝ) - Real.sqrt (P0.card : ℝ) * (Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)))]
  have hsum_le : (A.card : ℝ) ≤
      Real.sqrt (P0.card : ℝ) * ∑ x : ZMod p, Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ) := by
    rw [← hsum_B, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hterm x
  have hcs : (∑ x : ZMod p, Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) ^ 2 ≤
      (∑ x : ZMod p, (Real.sqrt (a x : ℝ)) ^ 2) * (∑ x : ZMod p, (Real.sqrt (b x : ℝ)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hcs' : (∑ x : ZMod p, Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) ^ 2 ≤
      (P2.card : ℝ) * (P1.card : ℝ) := by
    have ha_sq : (∑ x : ZMod p, (Real.sqrt (a x : ℝ)) ^ 2) = (P2.card : ℝ) := by
      simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← Nat.cast_sum, hsum_a]
    have hb_sq : (∑ x : ZMod p, (Real.sqrt (b x : ℝ)) ^ 2) = (P1.card : ℝ) := by
      simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← Nat.cast_sum, hsum_b]
    rw [ha_sq, hb_sq] at hcs
    exact hcs
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hsq_le : (A.card : ℝ) ^ 2 ≤
      (Real.sqrt (P0.card : ℝ) * ∑ x : ZMod p, Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) ^ 2 := by
    nlinarith
  calc (A.card : ℝ) ^ 2
      ≤ (Real.sqrt (P0.card : ℝ)) ^ 2 * (∑ x : ZMod p, Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) ^ 2 := by
        rwa [mul_pow] at hsq_le
    _ = (P0.card : ℝ) * (∑ x : ZMod p, Real.sqrt (a x : ℝ) * Real.sqrt (b x : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ (P0.card : ℝ) * ((P2.card : ℝ) * (P1.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs' (Nat.cast_nonneg _)
    _ = (P0.card : ℝ) * (P1.card : ℝ) * (P2.card : ℝ) := by ring


theorem projection_sum_le_p2_add_boundary {p : ℕ} [NeZero p]
    (A : Finset (Fin 3 → ZMod p)) (c : Fin 3) :
    (A.image (dropCoord c)).card + ((Finset.univ \ A).image (dropCoord c)).card ≤
      p ^ 2 + shiftBoundary A (stdBasis 3 p c) := by
  classical
  let Pc := A.image (dropCoord c)
  let Qc := (Finset.univ \ A).image (dropCoord c)
  have hunion : (Pc ∪ Qc).card ≤ p ^ 2 := by
    have hcard2 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by
      simp [Fintype.card_pi, ZMod.card]
    rw [← hcard2]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hcard_ui : Pc.card + Qc.card = (Pc ∪ Qc).card + (Pc ∩ Qc).card :=
    (Finset.card_union_add_card_inter Pc Qc).symm
  have hfiber : ∀ w ∈ Pc ∩ Qc, ∃ z ∈ (A.image (· + stdBasis 3 p c)) \ A, dropCoord c z = w := by
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨u, huA, huw⟩ := Finset.mem_image.mp hw.1
    obtain ⟨v, hvAc, hvw⟩ := Finset.mem_image.mp hw.2
    have hvnotA : v ∉ A := (Finset.mem_sdiff.mp hvAc).2
    let k : ℕ := (v c - u c).val
    have hv_eq : v = u + (k : ℕ) • stdBasis 3 p c := by
      ext i
      by_cases hi : i = c
      · subst hi
        change v i = u i + ((k : ℕ) • stdBasis 3 p i) i
        rw [Pi.smul_apply, nsmul_eq_mul]
        simp only [stdBasis, ite_true, mul_one, k, ZMod.natCast_zmod_val]
        ring
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have hu_j : u (c.succAbove j) = w j := congrFun huw j
        have hv_j : v (c.succAbove j) = w j := congrFun hvw j
        simp only [Pi.add_apply, Pi.smul_apply, stdBasis, hi, ite_false, smul_zero, add_zero]
        exact hv_j.trans hu_j.symm
    have hex_step : ∃ t : ℕ, u + t • stdBasis 3 p c ∈ A ∧ u + (t + 1) • stdBasis 3 p c ∉ A := by
      have h0 : u + (0 : ℕ) • stdBasis 3 p c ∈ A := by simpa using huA
      have hk : u + k • stdBasis 3 p c ∉ A := by rwa [← hv_eq]
      suffices ∀ m : ℕ, u + m • stdBasis 3 p c ∉ A →
          ∃ t : ℕ, u + t • stdBasis 3 p c ∈ A ∧ u + (t + 1) • stdBasis 3 p c ∉ A from this k hk
      intro m
      induction m with
      | zero => intro hz; exact (hz h0).elim
      | succ m ih =>
        intro hm1
        by_cases hm : u + m • stdBasis 3 p c ∈ A
        · exact ⟨m, hm, hm1⟩
        · exact ih hm
    obtain ⟨t, htA, ht1notA⟩ := hex_step
    refine ⟨u + (t + 1) • stdBasis 3 p c, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨u + t • stdBasis 3 p c, htA, ?_⟩, ht1notA⟩, ?_⟩
    · rw [succ_nsmul]; abel
    · ext j
      have : dropCoord c (stdBasis 3 p c) = 0 := by
        ext j'; simp [dropCoord, stdBasis, Fin.succAbove_ne]
      rw [map_add, map_nsmul, this, smul_zero, add_zero]
      exact congrFun huw j
  have hinter_le : (Pc ∩ Qc).card ≤ shiftBoundary A (stdBasis 3 p c) := by
    have hsub : Pc ∩ Qc ⊆ ((A.image (· + stdBasis 3 p c)) \ A).image (dropCoord c) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hfiber w hw
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
    calc (Pc ∩ Qc).card
        ≤ (((A.image (· + stdBasis 3 p c)) \ A).image (dropCoord c)).card :=
          Finset.card_le_card hsub
      _ ≤ ((A.image (· + stdBasis 3 p c)) \ A).card := Finset.card_image_le
  change Pc.card + Qc.card ≤ p ^ 2 + shiftBoundary A (stdBasis 3 p c)
  omega

theorem am_gm_three_nat (x y z : ℕ) : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have hZ : (27 : ℤ) * (x * y * z) ≤ (x + y + z : ℤ) ^ 3 := by
    have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg x
    have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg y
    have hz : (0 : ℤ) ≤ z := Int.natCast_nonneg z
    have h1 : (0 : ℤ) ≤ (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 := by
      positivity
    have hid : 2 * ((x + y + z : ℤ) ^ 3 - 27 * (x * y * z)) =
        (x + y + z : ℤ) * (((x : ℤ) - y) ^ 2 + ((y : ℤ) - z) ^ 2 + ((z : ℤ) - x) ^ 2) +
        6 * ((z : ℤ) * ((x : ℤ) - y) ^ 2 + (x : ℤ) * ((y : ℤ) - z) ^ 2 + (y : ℤ) * ((z : ℤ) - x) ^ 2) := by
      ring
    have hnn : (0 : ℤ) ≤
        (x + y + z : ℤ) * (((x : ℤ) - y) ^ 2 + ((y : ℤ) - z) ^ 2 + ((z : ℤ) - x) ^ 2) +
        6 * ((z : ℤ) * ((x : ℤ) - y) ^ 2 + (x : ℤ) * ((y : ℤ) - z) ^ 2 + (y : ℤ) * ((z : ℤ) - x) ^ 2) := by
      positivity
    linarith
  exact_mod_cast hZ

theorem loomis_whitney_step {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {R : Multiset (Fin 3 → ZMod p)} (hR : 3 * p - 2 ≤ R.card) (hno : ¬ HasZeroSumLe p R)
    (Y : Finset (Fin 3 → ZMod p)) (u v : ℕ)
    (hu : u ^ 3 ≤ Y.card ^ 2) (hv : v ^ 3 ≤ (p ^ 3 - Y.card) ^ 2) :
    (∃ a ∈ R, u + v ≤ p ^ 2 + shiftBoundary Y a) ∧
    ((u ^ 3 < Y.card ^ 2 ∨ v ^ 3 < (p ^ 3 - Y.card) ^ 2) →
      ∃ a ∈ R, u + v + 1 ≤ p ^ 2 + shiftBoundary Y a) := by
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
        refine ⟨⟨y, hy, ?_⟩, ?_⟩
        · rw [map_add, AddEquiv.apply_symm_apply]
        · intro hmem
          apply hnot
          refine ⟨φ (φ.symm y + x), hmem, ?_⟩
          rw [AddEquiv.symm_apply_apply]
      · rintro ⟨⟨y, hy, rfl⟩, hnotY⟩
        refine ⟨φ.symm y + x, ⟨⟨φ.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩, ?_⟩
        · rintro ⟨y', hy', hy'eq⟩
          apply hnotY
          have : y + φ x = y' := by
            have := congrArg φ hy'eq
            rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at this
            exact this.symm
          rwa [this]
        · rw [map_add, AddEquiv.apply_symm_apply]
    rw [← h1, Finset.card_image_of_injective _ φ.injective]
  have ⟨hφ0, hφ1, hφ2⟩ := basisEquiv_stdBasis hp e₀ e₁ e₂ hdet
  have hb0 : shiftBoundary A (stdBasis 3 p 0) = shiftBoundary Y e₀ := by rw [hbd_eq, hφ0]
  have hb1 : shiftBoundary A (stdBasis 3 p 1) = shiftBoundary Y e₁ := by rw [hbd_eq, hφ1]
  have hb2 : shiftBoundary A (stdBasis 3 p 2) = shiftBoundary Y e₂ := by rw [hbd_eq, hφ2]
  let P0 := (A.image (dropCoord 0)).card
  let P1 := (A.image (dropCoord 1)).card
  let P2 := (A.image (dropCoord 2)).card
  let Q0 := ((Finset.univ \ A).image (dropCoord 0)).card
  let Q1 := ((Finset.univ \ A).image (dropCoord 1)).card
  let Q2 := ((Finset.univ \ A).image (dropCoord 2)).card
  have hLW_A : A.card ^ 2 ≤ P0 * P1 * P2 := loomis_whitney_3d A
  have hLW_Ac : (Finset.univ \ A).card ^ 2 ≤ Q0 * Q1 * Q2 := loomis_whitney_3d (Finset.univ \ A)
  rw [hA_card] at hLW_A
  rw [hAc_card] at hLW_Ac
  have hP_sum : 3 * u ≤ P0 + P1 + P2 := by
    have hcube : (3 * u) ^ 3 ≤ (P0 + P1 + P2) ^ 3 := by
      have h1 := am_gm_three_nat P0 P1 P2
      have h2 : (3 * u) ^ 3 = 27 * u ^ 3 := by ring
      omega
    by_contra hlt
    have hlt' : P0 + P1 + P2 < 3 * u := by omega
    have := Nat.pow_lt_pow_left hlt' (by decide : 3 ≠ 0)
    omega
  have hQ_sum : 3 * v ≤ Q0 + Q1 + Q2 := by
    have hcube : (3 * v) ^ 3 ≤ (Q0 + Q1 + Q2) ^ 3 := by
      have h1 := am_gm_three_nat Q0 Q1 Q2
      have h2 : (3 * v) ^ 3 = 27 * v ^ 3 := by ring
      omega
    by_contra hlt
    have hlt' : Q0 + Q1 + Q2 < 3 * v := by omega
    have := Nat.pow_lt_pow_left hlt' (by decide : 3 ≠ 0)
    omega
  have hproj0 := projection_sum_le_p2_add_boundary A 0
  have hproj1 := projection_sum_le_p2_add_boundary A 1
  have hproj2 := projection_sum_le_p2_add_boundary A 2
  rw [hb0] at hproj0
  rw [hb1] at hproj1
  rw [hb2] at hproj2
  have htot : (P0 + P1 + P2) + (Q0 + Q1 + Q2) ≤
      3 * p ^ 2 + shiftBoundary Y e₀ + shiftBoundary Y e₁ + shiftBoundary Y e₂ := by
    change P0 + Q0 ≤ p ^ 2 + shiftBoundary Y e₀ at hproj0
    change P1 + Q1 ≤ p ^ 2 + shiftBoundary Y e₁ at hproj1
    change P2 + Q2 ≤ p ^ 2 + shiftBoundary Y e₂ at hproj2
    omega
  constructor
  · by_contra hall
    push Not at hall
    have h0 := hall e₀ he₀
    have h1 := hall e₁ he₁
    have h2 := hall e₂ he₂
    omega
  · intro hstrict
    have hstrict_sum : 3 * u + 3 * v < (P0 + P1 + P2) + (Q0 + Q1 + Q2) := by
      rcases hstrict with hu' | hv'
      · have hP_gt : 3 * u < P0 + P1 + P2 := by
          have hcube : (3 * u) ^ 3 < (P0 + P1 + P2) ^ 3 := by
            have h1 := am_gm_three_nat P0 P1 P2
            have h2 : (3 * u) ^ 3 = 27 * u ^ 3 := by ring
            omega
          by_contra hle
          have hle' : P0 + P1 + P2 ≤ 3 * u := by omega
          have := Nat.pow_le_pow_left hle' 3
          omega
        omega
      · have hQ_gt : 3 * v < Q0 + Q1 + Q2 := by
          have hcube : (3 * v) ^ 3 < (Q0 + Q1 + Q2) ^ 3 := by
            have h1 := am_gm_three_nat Q0 Q1 Q2
            have h2 : (3 * v) ^ 3 = 27 * v ^ 3 := by ring
            omega
          by_contra hle
          have hle' : Q0 + Q1 + Q2 ≤ 3 * v := by omega
          have := Nat.pow_le_pow_left hle' 3
          omega
        omega
    by_contra hall
    push Not at hall
    have h0 := hall e₀ he₀
    have h1 := hall e₁ he₁
    have h2 := hall e₂ he₂
    omega

end C53a
