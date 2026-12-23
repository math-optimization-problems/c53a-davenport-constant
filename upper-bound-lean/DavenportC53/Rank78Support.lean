module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import DavenportC53.J5Rank9CoordFree
public import DavenportC53.HanZhang

@[expose] public section


namespace DavenportC53

open Finset BigOperators

noncomputable section

section AffinePlanePencil

variable {p : ℕ} [Fact p.Prime]

lemma exists_evalLe1_sep (a b : Fin 3 → ZMod p) (hab : a ≠ b) :
    ∃ c : Fin 4 → ZMod p, evalLe1 c a = 0 ∧ evalLe1 c b = 1 := by
  have hex : ∃ r : Fin 3, a r ≠ b r := by
    by_contra hall; push Not at hall; exact hab (funext hall)
  obtain ⟨r, hr⟩ := hex
  let inv : ZMod p := (b r - a r)⁻¹
  have hne : b r - a r ≠ 0 := sub_ne_zero.mpr hr.symm
  let c : Fin 4 → ZMod p := fun k =>
    if k = 0 then -(a r * inv)
    else if k = r.succ then inv
    else 0
  have hev : ∀ x : Fin 3 → ZMod p, evalLe1 c x = (x r - a r) * inv := by
    intro x
    simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, c]
    fin_cases r <;> simp <;> ring
  refine ⟨c, ?_, ?_⟩
  · rw [hev, sub_self, zero_mul]
  · rw [hev, mul_inv_cancel₀ hne]

lemma exists_affine_plane_through_three (p₁ p₂ p₃ : Fin 3 → ZMod p) :
    ∃ c : Fin 4 → ZMod p, (c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0) ∧
      evalLe1 c p₁ = 0 ∧ evalLe1 c p₂ = 0 ∧ evalLe1 c p₃ = 0 := by
  let f : Fin 3 → Fin 3 → ZMod p := ![p₁, p₂, p₃]
  have hdim := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i : Fin 3 => monLe1Vec (f i)) Finset.univ
  have hrk : vecRank (K := ZMod p) (fun i : Fin 3 => monLe1Vec (f i)) Finset.univ ≤ 3 := by
    have h1 := finrank_span_le_card (R := ZMod p) ((fun i : Fin 3 => monLe1Vec (f i)) '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)))
    have h2 : (((fun i : Fin 3 => monLe1Vec (f i)) '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).toFinset).card ≤ 3 := by
      have heq : ((fun i : Fin 3 => monLe1Vec (f i)) '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).toFinset =
          (Finset.univ : Finset (Fin 3)).image (fun i => monLe1Vec (f i)) := by ext v; simp
      rw [heq]; exact Finset.card_image_le.trans (by simp)
    exact le_trans h1 h2
  have : Nontrivial (LinearMap.ker (evalOn (fun i : Fin 3 => monLe1Vec (f i)) Finset.univ)) :=
    Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker (evalOn (fun i : Fin 3 => monLe1Vec (f i)) Finset.univ))
  have hc0 : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
  have hvan : ∀ i : Fin 3, evalLe1 c (f i) = 0 := fun i => by
    have := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨i, Finset.mem_univ i⟩
    simpa [evalOn, evalLe1] using this
  have hnonconst : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    by_contra hlin; push Not at hlin
    rcases hlin with ⟨h1, h2, h3⟩
    have hc0_eq0 : c 0 = 0 := by
      have hv0 := hvan 0
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, h1, h2, h3, zero_mul, add_zero, mul_one,
        Matrix.cons_val_zero] at hv0
      exact hv0
    apply hc0; ext k; fin_cases k <;> assumption
  exact ⟨c, hnonconst, hvan 0, hvan 1, hvan 2⟩

lemma exists_line_pencil (u v : Fin 3 → ZMod p) (huv : u ≠ v) :
    ∃ (α β : Fin 4 → ZMod p),
      evalLe1 α u = 0 ∧ evalLe1 α v = 0 ∧ evalLe1 β u = 0 ∧ evalLe1 β v = 0 ∧
      (β 1 ≠ 0 ∨ β 2 ≠ 0 ∨ β 3 ≠ 0) ∧
      (∀ t : ZMod p, (α - t • β) 1 ≠ 0 ∨ (α - t • β) 2 ≠ 0 ∨ (α - t • β) 3 ≠ 0) ∧
      (∀ x : Fin 3 → ZMod p, (evalLe1 α x = 0 ∧ evalLe1 β x = 0) ↔ ∃ s : ZMod p, x = u + s • (v - u)) := by
  let f : Fin 2 → Fin 3 → ZMod p := ![u, v]
  have hind : LinearIndependent (ZMod p) (fun i : Fin 2 => monLe1Vec (f i)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      f, Matrix.cons_val_zero, monLe1Vec, mul_one] at h0
    have hc1 : c 1 = -c 0 := by linear_combination h0
    have hex : ∃ r : Fin 3, u r ≠ v r := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hkr := congrFun hc r.succ
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      f, Matrix.cons_val_zero, Matrix.cons_val_one] at hkr
    have hkr' : c 0 * u r + c 1 * v r = 0 := by
      have hsr : ∀ x : Fin 3 → ZMod p, monLe1Vec x r.succ = x r := fun x => by fin_cases r <;> rfl
      simpa [hsr] using hkr
    have hmul : c 0 * (u r - v r) = 0 := by rw [hc1] at hkr'; linear_combination hkr'
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr)
    intro j; fin_cases j <;> simp [hc0, hc1]
  have hrk2 : vecRank (K := ZMod p) (fun i : Fin 2 => monLe1Vec (f i)) Finset.univ = 2 := by
    have hrange : Set.range (fun i : Fin 2 => monLe1Vec (f i)) =
        (fun i : Fin 2 => monLe1Vec (f i)) '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by ext y; simp
    unfold vecRank; rw [← hrange, finrank_span_eq_card hind, Fintype.card_fin]
  have hdim := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i : Fin 2 => monLe1Vec (f i)) Finset.univ
  have hker2 : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i : Fin 2 => monLe1Vec (f i)) Finset.univ)) = 2 := by
    omega
  let B := Module.finBasisOfFinrankEq (ZMod p) _ hker2
  let α : Fin 4 → ZMod p := (B 0).val
  let β : Fin 4 → ZMod p := (B 1).val
  have hα_ker : evalLe1 α u = 0 ∧ evalLe1 α v = 0 := by
    have h0 := congrFun (LinearMap.mem_ker.mp (B 0).property) ⟨0, Finset.mem_univ 0⟩
    have h1 := congrFun (LinearMap.mem_ker.mp (B 0).property) ⟨1, Finset.mem_univ 1⟩
    change evalLe1 α (f 0) = 0 at h0
    change evalLe1 α (f 1) = 0 at h1
    exact ⟨h0, h1⟩
  have hβ_ker : evalLe1 β u = 0 ∧ evalLe1 β v = 0 := by
    have h0 := congrFun (LinearMap.mem_ker.mp (B 1).property) ⟨0, Finset.mem_univ 0⟩
    have h1 := congrFun (LinearMap.mem_ker.mp (B 1).property) ⟨1, Finset.mem_univ 1⟩
    change evalLe1 β (f 0) = 0 at h0
    change evalLe1 β (f 1) = 0 at h1
    exact ⟨h0, h1⟩
  have hnonconst_of_ker : ∀ c : Fin 4 → ZMod p, c ≠ 0 → evalLe1 c u = 0 →
      c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    intro c hc0 hcu
    by_contra hlin; push Not at hlin; rcases hlin with ⟨h1, h2, h3⟩
    have hc00 : c 0 = 0 := by
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, h1, h2, h3, zero_mul, add_zero, mul_one,
        Matrix.cons_val_zero] at hcu
      exact hcu
    apply hc0; ext k; fin_cases k <;> assumption
  have hβ_ne : β ≠ 0 := fun h => by
    have := B.linearIndependent.ne_zero 1; exact this (Subtype.ext h)
  have hαβ_ne : ∀ t : ZMod p, α - t • β ≠ 0 := fun t h => by
    have hlin : (1 : ZMod p) • B 0 + (-t) • B 1 = 0 := Subtype.ext (by
      change (1 : ZMod p) • α + (-t) • β = 0
      rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h)
    have hli := Fintype.linearIndependent_iff.mp B.linearIndependent ![1, -t] (by
      simpa [Fin.sum_univ_two] using hlin) 0
    exact one_ne_zero hli
  have hev_sub : ∀ (a b : Fin 4 → ZMod p) (t : ZMod p) (x : Fin 3 → ZMod p),
      evalLe1 (a - t • b) x = evalLe1 a x - t * evalLe1 b x := fun a b t x => by
    simp only [evalLe1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  refine ⟨α, β, hα_ker.1, hα_ker.2, hβ_ker.1, hβ_ker.2,
    hnonconst_of_ker β hβ_ne hβ_ker.1,
    fun t => hnonconst_of_ker (α - t • β) (hαβ_ne t) (by rw [hev_sub, hα_ker.1, hβ_ker.1]; ring),
    fun x => ?_⟩
  constructor
  · rintro ⟨hαx, hβx⟩
    have hmem_span : monLe1Vec x ∈ Submodule.span (ZMod p) (Set.range fun i : Fin 2 => monLe1Vec (f i)) := by
      let S := Submodule.span (ZMod p) (Set.range fun i : Fin 2 => monLe1Vec (f i))
      by_contra hnot
      let g : Fin 3 → Fin 3 → ZMod p := ![u, v, x]
      have hsub_ker : LinearMap.ker (evalOn (fun i : Fin 2 => monLe1Vec (f i)) Finset.univ) ≤
          LinearMap.ker (evalOn (fun i : Fin 3 => monLe1Vec (g i)) Finset.univ) := by
        intro c hc
        have hceq : c = B.repr ⟨c, hc⟩ 0 • α + B.repr ⟨c, hc⟩ 1 • β := by
          have h1 := congrArg Subtype.val (B.sum_repr ⟨c, hc⟩)
          simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] at h1
          exact h1.symm
        rw [LinearMap.mem_ker]; ext ⟨j, _⟩
        change evalLe1 c (g j) = 0
        rw [hceq]
        have hev_add : ∀ (a b : Fin 4 → ZMod p) (s₁ s₂ : ZMod p) (y : Fin 3 → ZMod p),
            evalLe1 (s₁ • a + s₂ • b) y = s₁ * evalLe1 a y + s₂ * evalLe1 b y := fun a b s₁ s₂ y => by
          simp only [evalLe1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hev_add]
        fin_cases j
        · simp [g, hα_ker.1, hβ_ker.1]
        · simp [g, hα_ker.2, hβ_ker.2]
        · simp [g, hαx, hβx]
      have hker_ge2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i : Fin 3 => monLe1Vec (g i)) Finset.univ)) :=
        hker2 ▸ Submodule.finrank_mono hsub_ker
      have hdim3 := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i : Fin 3 => monLe1Vec (g i)) Finset.univ
      have hlt : S < Submodule.span (ZMod p) ((fun i : Fin 3 => monLe1Vec (g i)) '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Submodule.subset_span ⟨0, Finset.mem_univ _, rfl⟩
          · exact Submodule.subset_span ⟨1, Finset.mem_univ _, rfl⟩
        · intro heq; change monLe1Vec x ∉ S at hnot; apply hnot; rw [heq]; exact Submodule.subset_span ⟨2, Finset.mem_univ _, rfl⟩
      have hS2 : Module.finrank (ZMod p) S = 2 := by rw [finrank_span_eq_card hind, Fintype.card_fin]
      have hrk3 : 3 ≤ vecRank (K := ZMod p) (fun i : Fin 3 => monLe1Vec (g i)) Finset.univ := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        unfold vecRank; omega
      omega
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
    rcases hmem_span with ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, f,
      Matrix.cons_val_zero, monLe1Vec, mul_one] at h0
    refine ⟨c 1, ?_⟩
    ext r
    have hsr : ∀ y : Fin 3 → ZMod p, monLe1Vec y r.succ = y r := fun y => by fin_cases r <;> rfl
    have hkr := congrFun hc r.succ
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsr] at hkr
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hc0 : c 0 = 1 - c 1 := by linear_combination h0
    rw [hc0] at hkr; linear_combination -hkr
  · rintro ⟨s, rfl⟩
    have hev_aff : ∀ c : Fin 4 → ZMod p, evalLe1 c u = 0 → evalLe1 c v = 0 →
        evalLe1 c (u + s • (v - u)) = 0 := fun c hcu hcv => by
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hcu hcv ⊢
      linear_combination (1 - s) * hcu + s * hcv
    exact ⟨hev_aff α hα_ker.1 hα_ker.2, hev_aff β hβ_ker.1 hβ_ker.2⟩

lemma linearIndependent_monLe2Vec_of_triangular {m : ℕ}
    (pts : Fin m → Fin 3 → ZMod p) (qs : Fin m → Fin 10 → ZMod p)
    (hbelow : ∀ j k : Fin m, j < k → evalLe2 (qs k) (pts j) = 0)
    (hdiag : ∀ k : Fin m, evalLe2 (qs k) (pts k) ≠ 0) :
    LinearIndependent (ZMod p) (fun i : Fin m => monLe2Vec (pts i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ n : ℕ, ∀ (k : Fin m), m - 1 - k.val = n → c k = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      have hdot : ∑ i : Fin m, c i * evalLe2 (qs k) (pts i) = 0 := by
        have h0 : ∑ t : Fin 10, qs k t * (∑ i : Fin m, c i • monLe2Vec (pts i)) t = 0 := by
          rw [hc]; simp
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
        rw [Finset.sum_comm] at h0
        simpa [evalLe2, Finset.mul_sum, mul_left_comm, mul_comm] using h0
      rw [Finset.sum_eq_single k] at hdot
      · exact (mul_eq_zero.mp hdot).resolve_right (hdiag k)
      · intro j _ hjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [hbelow j k hlt, mul_zero]
        · have hj0 : c j = 0 := ih (m - 1 - j.val) (by omega) j rfl
          rw [hj0, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
  intro k; exact hzero (m - 1 - k.val) k rfl

lemma rank_monLe2_collinear_three_plus_two
    {a d y₁ y₂ : Fin 3 → ZMod p} (hd : d ≠ 0)
    {t₀ t₁ t₂ : ZMod p} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    {ℓ : Fin 4 → ZMod p} (hℓ_line : ∀ t : ZMod p, evalLe1 ℓ (a + t • d) = 0)
    (hℓy₁ : evalLe1 ℓ y₁ ≠ 0) (hℓy₂ : evalLe1 ℓ y₂ ≠ 0) (hy12 : y₁ ≠ y₂) :
    LinearIndependent (ZMod p)
      (fun i : Fin 5 => monLe2Vec (![a + t₀ • d, a + t₁ • d, a + t₂ • d, y₁, y₂] i)) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, d r ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  let linCoord (t0 : ZMod p) : Fin 4 → ZMod p := fun k =>
    if k = 0 then -(a r + t0 * d r) * (d r)⁻¹
    else if k = r.succ then (d r)⁻¹
    else 0
  have hlinCoord : ∀ (t0 t : ZMod p), evalLe1 (linCoord t0) (a + t • d) = t - t0 := by
    intro t0 t
    have hinv : d r * (d r)⁻¹ = 1 := mul_inv_cancel₀ hr
    fin_cases r <;> (
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, linCoord]
      simp at hinv ⊢
      linear_combination (t - t0) * hinv)
  let q0 : Fin 10 → ZMod p := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hq0 : ∀ x : Fin 3 → ZMod p, evalLe2 q0 x = 1 := fun x => by
    simp [q0, evalLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval,
      Fin.sum_univ_succ, Fin.prod_univ_three]
  obtain ⟨q1, hq1⟩ := exists_mul_evalLe1 (linCoord t₀) ![1, 0, 0, 0]
  obtain ⟨q2, hq2⟩ := exists_mul_evalLe1 (linCoord t₀) (linCoord t₁)
  obtain ⟨q3, hq3⟩ := exists_mul_evalLe1 ℓ ![1, 0, 0, 0]
  obtain ⟨m, hm1, hm2⟩ := exists_evalLe1_sep y₁ y₂ hy12
  obtain ⟨q4, hq4⟩ := exists_mul_evalLe1 ℓ m
  have h1c : ∀ x : Fin 3 → ZMod p, evalLe1 ![1, 0, 0, 0] x = 1 := fun x => by
    simp [evalLe1, monLe1Vec, Fin.sum_univ_four]
  refine linearIndependent_monLe2Vec_of_triangular
    ![a + t₀ • d, a + t₁ • d, a + t₂ • d, y₁, y₂] ![q0, q1, q2, q3, q4] ?_ ?_
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> (dsimp only at hjk; try exact absurd hjk (by decide))
    all_goals simp [hq1, hq2, hq3, hq4, h1c, hlinCoord, hℓ_line, hm1]
  · intro k
    fin_cases k
    · simp [hq0]
    · simp [hq1, h1c, hlinCoord, sub_ne_zero.mpr h01.symm]
    · simp [hq2, hlinCoord, mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)]
    · simp [hq3, h1c, hℓy₁]
    · simp [hq4, hℓy₂, hm2]

lemma rank_monLe2_collinear_three_plus_one
    {a d y₁ : Fin 3 → ZMod p} (hd : d ≠ 0)
    {t₀ t₁ t₂ : ZMod p} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    {ℓ : Fin 4 → ZMod p} (hℓ_line : ∀ t : ZMod p, evalLe1 ℓ (a + t • d) = 0)
    (hℓy₁ : evalLe1 ℓ y₁ ≠ 0) :
    LinearIndependent (ZMod p)
      (fun i : Fin 4 => monLe2Vec (![a + t₀ • d, a + t₁ • d, a + t₂ • d, y₁] i)) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, d r ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  let linCoord (t0 : ZMod p) : Fin 4 → ZMod p := fun k =>
    if k = 0 then -(a r + t0 * d r) * (d r)⁻¹
    else if k = r.succ then (d r)⁻¹
    else 0
  have hlinCoord : ∀ (t0 t : ZMod p), evalLe1 (linCoord t0) (a + t • d) = t - t0 := by
    intro t0 t
    have hinv : d r * (d r)⁻¹ = 1 := mul_inv_cancel₀ hr
    fin_cases r <;> (
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, linCoord]
      simp at hinv ⊢
      linear_combination (t - t0) * hinv)
  let q0 : Fin 10 → ZMod p := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hq0 : ∀ x : Fin 3 → ZMod p, evalLe2 q0 x = 1 := fun x => by
    simp [q0, evalLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval,
      Fin.sum_univ_succ, Fin.prod_univ_three]
  have h1c : ∀ x : Fin 3 → ZMod p, evalLe1 ![1, 0, 0, 0] x = 1 := fun x => by
    simp [evalLe1, monLe1Vec, Fin.sum_univ_four]
  obtain ⟨q1, hq1⟩ := exists_mul_evalLe1 (linCoord t₀) ![1, 0, 0, 0]
  obtain ⟨q2, hq2⟩ := exists_mul_evalLe1 (linCoord t₀) (linCoord t₁)
  obtain ⟨q3, hq3⟩ := exists_mul_evalLe1 ℓ ![1, 0, 0, 0]
  refine linearIndependent_monLe2Vec_of_triangular
    ![a + t₀ • d, a + t₁ • d, a + t₂ • d, y₁] ![q0, q1, q2, q3] ?_ ?_
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> (dsimp only at hjk; try exact absurd hjk (by decide))
    all_goals simp [hq1, hq2, hq3, h1c, hlinCoord, hℓ_line]
  · intro k
    fin_cases k
    · simp [hq0]
    · simp [hq1, h1c, hlinCoord, sub_ne_zero.mpr h01.symm]
    · simp [hq2, hlinCoord, mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)]
    · simp [hq3, h1c, hℓy₁]

lemma exists_evalLe1_line_not_mem {a b c : Fin 3 → ZMod p}
    (hab : a ≠ b) (hnot : ∀ s : ZMod p, c ≠ a + s • (b - a)) :
    ∃ ℓ : Fin 4 → ZMod p, evalLe1 ℓ a = 0 ∧ evalLe1 ℓ b = 0 ∧ evalLe1 ℓ c ≠ 0 := by
  obtain ⟨α, β, hαa, hαb, hβa, hβb, _, _, hiff⟩ := exists_line_pencil a b hab
  by_cases hαc : evalLe1 α c ≠ 0
  · exact ⟨α, hαa, hαb, hαc⟩
  · push Not at hαc
    have hβc : evalLe1 β c ≠ 0 := by
      intro hβ0
      obtain ⟨s, hs⟩ := (hiff c).mp ⟨hαc, hβ0⟩
      exact hnot s hs
    exact ⟨β, hβa, hβb, hβc⟩

lemma rank_monLe2_four_no_three_collinear {pts : Fin 4 → Fin 3 → ZMod p}
    (hinj : Function.Injective pts)
    (hno3 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∀ s : ZMod p, pts k ≠ pts i + s • (pts j - pts i)) :
    LinearIndependent (ZMod p) (fun i : Fin 4 => monLe2Vec (pts i)) := by
  let q0 : Fin 10 → ZMod p := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hq0 : ∀ x : Fin 3 → ZMod p, evalLe2 q0 x = 1 := fun x => by
    simp [q0, evalLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval,
      Fin.sum_univ_succ, Fin.prod_univ_three]
  have h1c : ∀ x : Fin 3 → ZMod p, evalLe1 ![1, 0, 0, 0] x = 1 := fun x => by
    simp [evalLe1, monLe1Vec, Fin.sum_univ_four]
  obtain ⟨m1, hm10, hm11⟩ := exists_evalLe1_sep (pts 0) (pts 1) (fun h => by have := hinj h; omega)
  obtain ⟨q1, hq1⟩ := exists_mul_evalLe1 m1 ![1, 0, 0, 0]
  obtain ⟨ℓ, hℓ0, hℓ1, hℓ2⟩ := exists_evalLe1_line_not_mem (a := pts 0) (b := pts 1) (c := pts 2)
    (fun h => by have := hinj h; omega) (hno3 0 1 2 (by decide) (by decide) (by decide))
  obtain ⟨q2, hq2⟩ := exists_mul_evalLe1 ℓ ![1, 0, 0, 0]
  obtain ⟨ℓ', hℓ'0, hℓ'1, hℓ'3⟩ := exists_evalLe1_line_not_mem (a := pts 0) (b := pts 1) (c := pts 3)
    (fun h => by have := hinj h; omega) (hno3 0 1 3 (by decide) (by decide) (by decide))
  obtain ⟨m3, hm32, hm33⟩ := exists_evalLe1_sep (pts 2) (pts 3) (fun h => by have := hinj h; omega)
  obtain ⟨q3, hq3⟩ := exists_mul_evalLe1 ℓ' m3
  refine linearIndependent_monLe2Vec_of_triangular pts ![q0, q1, q2, q3] ?_ ?_
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> (dsimp only at hjk; try exact absurd hjk (by decide))
    all_goals simp [hq1, hq2, hq3, h1c, hm10, hℓ0, hℓ1, hℓ'0, hℓ'1, hm32]
  · intro k
    fin_cases k
    · simp [hq0]
    · simp [hq1, h1c, hm11]
    · simp [hq2, h1c, hℓ2]
    · simp [hq3, hℓ'3, hm33]

lemma rank_monLe2_five_no_three_collinear {pts : Fin 5 → Fin 3 → ZMod p}
    (hinj : Function.Injective pts)
    (hno3 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ s : ZMod p, pts k ≠ pts i + s • (pts j - pts i)) :
    LinearIndependent (ZMod p) (fun i : Fin 5 => monLe2Vec (pts i)) := by
  have hsep : ∀ k : Fin 5, ∃ q : Fin 10 → ZMod p,
      (∀ j : Fin 5, j ≠ k → evalLe2 q (pts j) = 0) ∧ evalLe2 q (pts k) ≠ 0 := by
    intro k
    have hbuild : ∀ (a b c d : Fin 5),
        a ≠ b → a ≠ k → b ≠ k → c ≠ d → c ≠ k → d ≠ k →
        (∀ j : Fin 5, j ≠ k → j = a ∨ j = b ∨ j = c ∨ j = d) →
        ∃ q : Fin 10 → ZMod p, (∀ j : Fin 5, j ≠ k → evalLe2 q (pts j) = 0) ∧ evalLe2 q (pts k) ≠ 0 := by
      intro a b c d hab hak hbk hcd hck hdk hcov
      obtain ⟨ℓ₁, h1a, h1b, h1k⟩ := exists_evalLe1_line_not_mem (a := pts a) (b := pts b) (c := pts k)
        (fun h => hab (hinj h)) (hno3 a b k hab hak hbk)
      obtain ⟨ℓ₂, h2c, h2d, h2k⟩ := exists_evalLe1_line_not_mem (a := pts c) (b := pts d) (c := pts k)
        (fun h => hcd (hinj h)) (hno3 c d k hcd hck hdk)
      obtain ⟨q, hq⟩ := exists_mul_evalLe1 ℓ₁ ℓ₂
      refine ⟨q, fun j hjk => ?_, by rw [hq]; exact mul_ne_zero h1k h2k⟩
      rw [hq]
      rcases hcov j hjk with rfl | rfl | rfl | rfl
      · rw [h1a, zero_mul]
      · rw [h1b, zero_mul]
      · rw [h2c, mul_zero]
      · rw [h2d, mul_zero]
    fin_cases k
    · exact hbuild 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hbuild 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hbuild 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hbuild 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hbuild 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  choose qs hq_zero hq_ne using hsep
  exact linearIndependent_monLe2Vec_of_triangular pts qs (fun j k hjk => hq_zero k j (ne_of_lt hjk)) hq_ne

end AffinePlanePencil

section Rank7And8Caps

private lemma card_le_of_pencil_bound {p : ℕ} [Fact p.Prime]
    (P : Finset (Fin 3 → ZMod p)) (u v : Fin 3 → ZMod p) (_huv : u ≠ v) (a b : ℕ)
    (α β : Fin 4 → ZMod p)
    (hL_cap : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0).card ≤ a)
    (hβ_cap : (P.filter fun x => evalLe1 β x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)).card ≤ b)
    (ht_cap : ∀ t : ZMod p,
      (P.filter fun x => evalLe1 (α - t • β) x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)).card ≤ b) :
    P.card ≤ a + (p + 1) * b := by
  classical
  let PL := P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0
  let Pβ := P.filter fun x => evalLe1 β x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)
  let Pt : ZMod p → Finset (Fin 3 → ZMod p) := fun t =>
    P.filter fun x => evalLe1 (α - t • β) x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)
  have hcov : P ⊆ PL ∪ (Pβ ∪ Finset.univ.biUnion Pt) := by
    intro x hx
    by_cases hL : evalLe1 α x = 0 ∧ evalLe1 β x = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hL⟩)
    · apply Finset.mem_union_right
      by_cases hβ : evalLe1 β x = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hβ, hL⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨evalLe1 α x * (evalLe1 β x)⁻¹, Finset.mem_univ _, ?_⟩
        refine Finset.mem_filter.mpr ⟨hx, ?_, hL⟩
        have hev : evalLe1 (α - (evalLe1 α x * (evalLe1 β x)⁻¹) • β) x =
            evalLe1 α x - (evalLe1 α x * (evalLe1 β x)⁻¹) * evalLe1 β x := by
          simp only [evalLe1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hev, mul_assoc, inv_mul_cancel₀ hβ, mul_one, sub_self]
  have h1 : P.card ≤ PL.card + (Pβ.card + (Finset.univ.biUnion Pt).card) :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 : (Finset.univ.biUnion Pt).card ≤ ∑ t : ZMod p, (Pt t).card := Finset.card_biUnion_le
  have h3 : ∑ t : ZMod p, (Pt t).card ≤ ∑ _t : ZMod p, b := Finset.sum_le_sum fun t _ => ht_cap t
  have h4 : ∑ _t : ZMod p, b = p * b := by simp [Finset.sum_const, ZMod.card, smul_eq_mul]
  have hPL : PL.card ≤ a := hL_cap
  have hPβ : Pβ.card ≤ b := hβ_cap
  have hmul : (p + 1) * b = b + p * b := by ring
  have hpt : (Finset.univ.biUnion Pt).card ≤ p * b := h2.trans (h3.trans (le_of_eq h4))
  omega

private lemma card_le_vecRank_of_linIndep_image {α : Type*} [DecidableEq α] {p k : ℕ} [Fact p.Prime]
    {S : α → Fin 3 → ZMod p} {Y : Finset α} {pts : Fin k → Fin 3 → ZMod p}
    (hmem : ∀ i : Fin k, pts i ∈ Y.image S)
    (hli : LinearIndependent (ZMod p) (fun i : Fin k => monLe2Vec (pts i))) :
    k ≤ vecRank (K := ZMod p) (fun x => monLe2Vec (S x)) Y := by
  have hsub : Submodule.span (ZMod p) (Set.range fun i : Fin k => monLe2Vec (pts i)) ≤
      Submodule.span (ZMod p) ((fun x => monLe2Vec (S x)) '' (Y : Set α)) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rcases Finset.mem_image.mp (hmem i) with ⟨x, hxY, hxS⟩
    exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxY, by dsimp only; rw [hxS]⟩
  have hfr := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hfr
  exact hfr

private lemma plane_quadric_rank_le_of_card_ge {α : Type*} [DecidableEq α] {p r : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) [Fact p.Prime]
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {S : α → Fin 3 → ZMod p} {Y : Finset α} (hYs : Y.val.map S ≤ s)
    (hYcard : 8 * p - 5 ≤ Y.card)
    (hrk : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y ≤ r)
    (c₁ : Fin 4 → ZMod p) (hc₁ : c₁ 1 ≠ 0 ∨ c₁ 2 ≠ 0 ∨ c₁ 3 ≠ 0) :
    vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) (Y.filter fun i => evalLe1 c₁ (S i) = 0) ≤ r - 4 := by
  let Y₁ := Y.filter fun i => evalLe1 c₁ (S i) = 0
  let Y₂ := Y.filter fun i => evalLe1 c₁ (S i) ≠ 0
  have hsplit := quadric_rank_split_plane (f := S) (A := Y) c₁
  change vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y₂ ≤
      vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y -
        vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y₁ at hsplit
  have hY₁_card : Y₁.card ≤ 4 * p - 3 := by
    have hY₁s : Y₁.val.map S ≤ s :=
      le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ Y))) hYs
    have hdim := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (S i)) Y₁
    have hc_ne : c₁ ≠ 0 := by
      intro h0; rcases hc₁ with h | h | h <;> exact h (by simp [h0])
    have hc_ker : c₁ ∈ LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) Y₁) := by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩
      simpa [evalOn, evalLe1] using (Finset.mem_filter.mp hi).2
    have hge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) Y₁)) := by
      have hfr := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_ker))
      rwa [finrank_span_singleton hc_ne] at hfr
    exact (card_le_of_vecRank_monLe1_le hp hp3 hno hY₁s).2.2 (by omega)
  change vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y₁ ≤ r - 4
  by_contra hgt
  have hY₂_rk : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y₂ ≤ 3 := by omega
  have hY₂s : Y₂.val.map S ≤ s :=
    le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ Y))) hYs
  have hY₂_card : Y₂.card ≤ 4 * p - 3 := (card_le_of_vecRank_monLe1_le hp hp3 hno hY₂s).2.2 hY₂_rk
  have hsum : Y₁.card + Y₂.card = Y.card :=
    Finset.card_filter_add_card_filter_not (s := Y) (p := fun i => evalLe1 c₁ (S i) = 0)
  omega

theorem card_image_le_p_add_3_of_rank_le_7 {α : Type*} [DecidableEq α] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) [Fact p.Prime]
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {S : α → Fin 3 → ZMod p} {Y : Finset α} (hYs : Y.val.map S ≤ s)
    (hYcard : 8 * p - 5 ≤ Y.card)
    (hrk : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y ≤ 7) :
    (Y.image S).card ≤ p + 3 := by
  classical
  set P := Y.image S
  by_cases hP1 : P.card ≤ 1
  · omega
  obtain ⟨u, huP, v, hvP, huv⟩ : ∃ u ∈ P, ∃ v ∈ P, u ≠ v := Finset.one_lt_card.mp (by omega)
  have hno3 : ∀ a b c : Fin 3 → ZMod p, a ∈ P → b ∈ P → c ∈ P →
      a ≠ b → a ≠ c → b ≠ c → ∀ s0 : ZMod p, c ≠ a + s0 • (b - a) := by
    intro a b c haP hbP hcP hab hac hbc s0 hc_eq
    obtain ⟨α, β, hαa, hαb, hβa, hβb, _, _, hiff⟩ := exists_line_pencil a b hab
    have hex_off : ∃ y ∈ P, ¬(evalLe1 α y = 0 ∧ evalLe1 β y = 0) := by
      by_contra hall; push Not at hall
      have hline : ∀ x ∈ Y.val.map S, ∃ t : ZMod p, x = a + t • (b - a) := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact (hiff (S i)).mp (hall (S i) (Finset.mem_image_of_mem S hi))
      have hle := card_le_of_subset_affine_line hp hYs hno a (b - a) (sub_ne_zero.mpr hab.symm) hline
      simp at hle; omega
    obtain ⟨y, hyP, hy_off⟩ := hex_off
    obtain ⟨cH, hcH_nc, hHa, hHb, hHy⟩ := exists_affine_plane_through_three a b y
    have hHc : evalLe1 cH c = 0 := by
      rw [hc_eq]
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hHa hHb ⊢
      linear_combination (1 - s0) * hHa + s0 * hHb
    obtain ⟨ℓ, hℓa, hℓb, hℓy⟩ := exists_evalLe1_line_not_mem hab (fun t ht => hy_off ((hiff y).mpr ⟨t, ht⟩))
    have hℓ_line : ∀ t : ZMod p, evalLe1 ℓ (a + t • (b - a)) = 0 := fun t => by
      simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hℓa hℓb ⊢
      linear_combination (1 - t) * hℓa + t * hℓb
    have hs0_ne0 : s0 ≠ 0 := by intro h0; subst h0; simp at hc_eq; exact hac hc_eq.symm
    have hs0_ne1 : s0 ≠ 1 := by intro h1; subst h1; simp at hc_eq; exact hbc hc_eq.symm
    have hli4 := rank_monLe2_collinear_three_plus_one (a := a) (d := b - a) (y₁ := y)
      (sub_ne_zero.mpr hab.symm) (t₀ := 0) (t₁ := 1) (t₂ := s0) zero_ne_one hs0_ne0.symm hs0_ne1.symm
      hℓ_line hℓy
    have hYH_rk : 4 ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) (Y.filter fun i => evalLe1 cH (S i) = 0) := by
      apply card_le_vecRank_of_linIndep_image _ hli4
      intro i; fin_cases i
      · rcases Finset.mem_image.mp haP with ⟨x, hxY, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHa⟩, by simp⟩
      · rcases Finset.mem_image.mp hbP with ⟨x, hxY, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHb⟩, by simp⟩
      · rcases Finset.mem_image.mp hcP with ⟨x, hxY, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHc⟩, by dsimp only; exact hc_eq⟩
      · rcases Finset.mem_image.mp hyP with ⟨x, hxY, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHy⟩, rfl⟩
    have hcap := plane_quadric_rank_le_of_card_ge hp hp3 hno hYs hYcard hrk cH hcH_nc
    omega
  have hplane3 : ∀ cH : Fin 4 → ZMod p, (cH 1 ≠ 0 ∨ cH 2 ≠ 0 ∨ cH 3 ≠ 0) →
      (P.filter fun x => evalLe1 cH x = 0).card ≤ 3 := by
    intro cH hcH
    by_contra hgt
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (P.filter fun x => evalLe1 cH x = 0).card by omega)
    obtain ⟨e⟩ : Nonempty (Fin 4 ≃ Q) := ⟨(Fintype.equivFinOfCardEq (by simp [hQcard])).symm⟩
    let pts : Fin 4 → Fin 3 → ZMod p := fun i => (e i).val
    have hinj : Function.Injective pts := fun i j h => e.injective (Subtype.ext h)
    have hpts_P : ∀ i, pts i ∈ P := fun i => (Finset.mem_filter.mp (hQsub (e i).property)).1
    have hpts_H : ∀ i, evalLe1 cH (pts i) = 0 := fun i => (Finset.mem_filter.mp (hQsub (e i).property)).2
    have hli4 := rank_monLe2_four_no_three_collinear (pts := pts) hinj (fun i j k hij hik hjk =>
      hno3 (pts i) (pts j) (pts k) (hpts_P i) (hpts_P j) (hpts_P k)
        (fun h => hij (hinj h)) (fun h => hik (hinj h)) (fun h => hjk (hinj h)))
    have hrk4 : 4 ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) (Y.filter fun i => evalLe1 cH (S i) = 0) := by
      apply card_le_vecRank_of_linIndep_image _ hli4
      intro i
      rcases Finset.mem_image.mp (hpts_P i) with ⟨x, hxY, hxS⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hxS.symm ▸ hpts_H i⟩, hxS⟩
    have hcap := plane_quadric_rank_le_of_card_ge hp hp3 hno hYs hYcard hrk cH hcH
    omega
  obtain ⟨α, β, hαu, hαv, hβu, hβv, hβnc, hαβnc, hiff⟩ := exists_line_pencil u v huv
  have hL_le2 : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0).card ≤ 2 := by
    have hsub : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0) ⊆ {u, v} := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxP, hxL⟩
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨s0, hs0⟩ := (hiff x).mp hxL
      exact hno3 u v x huP hvP hxP huv (Ne.symm hnot.1) (Ne.symm hnot.2) s0 hs0
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair huv])
  have hplane_off : ∀ cH : Fin 4 → ZMod p, (cH 1 ≠ 0 ∨ cH 2 ≠ 0 ∨ cH 3 ≠ 0) →
      evalLe1 cH u = 0 → evalLe1 cH v = 0 →
      (P.filter fun x => evalLe1 cH x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)).card ≤ 1 := by
    intro cH hcH hHu hHv
    let S_all := P.filter fun x => evalLe1 cH x = 0
    let S_off := P.filter fun x => evalLe1 cH x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)
    have hdisj : Disjoint ({u, v} : Finset (Fin 3 → ZMod p)) S_off := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      have hnotL := (Finset.mem_filter.mp hx2).2.2
      rcases hx1 with rfl | rfl
      · exact hnotL ⟨hαu, hβu⟩
      · exact hnotL ⟨hαv, hβv⟩
    have hsub : ({u, v} : Finset (Fin 3 → ZMod p)) ∪ S_off ⊆ S_all := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huP, hHu⟩
        · exact Finset.mem_filter.mpr ⟨hvP, hHv⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv] at hc
    have h3 : S_all.card ≤ 3 := hplane3 cH hcH
    change S_off.card ≤ 1
    omega
  have hev_sub : ∀ (t : ZMod p) (x : Fin 3 → ZMod p),
      evalLe1 (α - t • β) x = evalLe1 α x - t * evalLe1 β x := fun t x => by
    simp only [evalLe1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hpen := card_le_of_pencil_bound P u v huv 2 1 α β hL_le2
    (hplane_off β hβnc hβu hβv)
    (fun t => hplane_off (α - t • β) (hαβnc t) (by rw [hev_sub, hαu, hβu]; ring)
      (by rw [hev_sub, hαv, hβv]; ring))
  omega

theorem card_image_le_2p_add_4_of_rank_le_8 {α : Type*} [DecidableEq α] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) [Fact p.Prime]
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {S : α → Fin 3 → ZMod p} {Y : Finset α} (hYs : Y.val.map S ≤ s)
    (hYcard : 8 * p - 5 ≤ Y.card)
    (hrk : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y ≤ 8) :
    (Y.image S).card ≤ 2 * p + 4 := by
  classical
  set P := Y.image S
  by_cases hP1 : P.card ≤ 1
  · omega
  by_cases hcol3 : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ s0 : ZMod p, c = a + s0 • (b - a)
  ·
    rcases hcol3 with ⟨a, haP, b, hbP, c, hcP, hab, hac, hbc, s0, hc_eq⟩
    obtain ⟨α, β, hαa, hαb, hβa, hβb, hβnc, hαβnc, hiff⟩ := exists_line_pencil a b hab
    have hs0_ne0 : s0 ≠ 0 := by intro h0; subst h0; simp at hc_eq; exact hac hc_eq.symm
    have hs0_ne1 : s0 ≠ 1 := by intro h1; subst h1; simp at hc_eq; exact hbc hc_eq.symm
    have hL_le_p : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0).card ≤ p := by
      have hsub : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0) ⊆
          (Finset.univ : Finset (ZMod p)).image (fun t => a + t • (b - a)) := by
        intro x hx
        obtain ⟨t, ht⟩ := (hiff x).mp (Finset.mem_filter.mp hx).2
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [ZMod.card]))
    have hplane_off1 : ∀ cH : Fin 4 → ZMod p, (cH 1 ≠ 0 ∨ cH 2 ≠ 0 ∨ cH 3 ≠ 0) →
        evalLe1 cH a = 0 → evalLe1 cH b = 0 →
        (P.filter fun x => evalLe1 cH x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)).card ≤ 1 := by
      intro cH hcH hHa hHb
      by_contra hgt
      obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp
        (show 1 < (P.filter fun x => evalLe1 cH x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)).card by omega)
      rcases Finset.mem_filter.mp hy₁ with ⟨hy₁P, hy₁H, hy₁off⟩
      rcases Finset.mem_filter.mp hy₂ with ⟨hy₂P, hy₂H, hy₂off⟩
      obtain ⟨ℓ, hℓa, hℓb, hℓy₁, hℓy₂⟩ : ∃ ℓ : Fin 4 → ZMod p,
          evalLe1 ℓ a = 0 ∧ evalLe1 ℓ b = 0 ∧ evalLe1 ℓ y₁ ≠ 0 ∧ evalLe1 ℓ y₂ ≠ 0 := by
        by_cases h1β : evalLe1 β y₁ ≠ 0
        · by_cases h2β : evalLe1 β y₂ ≠ 0
          · exact ⟨β, hβa, hβb, h1β, h2β⟩
          · push Not at h2β
            have h2α : evalLe1 α y₂ ≠ 0 := fun h => hy₂off ⟨h, h2β⟩
            by_cases h1α : evalLe1 α y₁ ≠ 0
            · exact ⟨α, hαa, hαb, h1α, h2α⟩
            · push Not at h1α
              refine ⟨α + β, ?_, ?_, ?_, ?_⟩ <;>
                simp only [evalLe1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
              · change evalLe1 α a + evalLe1 β a = 0; simp [hαa, hβa]
              · change evalLe1 α b + evalLe1 β b = 0; simp [hαb, hβb]
              · change evalLe1 α y₁ + evalLe1 β y₁ ≠ 0; simp [h1α, h1β]
              · change evalLe1 α y₂ + evalLe1 β y₂ ≠ 0; simp [h2α, h2β]
        · push Not at h1β
          have h1α : evalLe1 α y₁ ≠ 0 := fun h => hy₁off ⟨h, h1β⟩
          by_cases h2α : evalLe1 α y₂ ≠ 0
          · exact ⟨α, hαa, hαb, h1α, h2α⟩
          · push Not at h2α
            have h2β : evalLe1 β y₂ ≠ 0 := fun h => hy₂off ⟨h2α, h⟩
            refine ⟨α + β, ?_, ?_, ?_, ?_⟩ <;>
              simp only [evalLe1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            · change evalLe1 α a + evalLe1 β a = 0; simp [hαa, hβa]
            · change evalLe1 α b + evalLe1 β b = 0; simp [hαb, hβb]
            · change evalLe1 α y₁ + evalLe1 β y₁ ≠ 0; simp [h1α, h1β]
            · change evalLe1 α y₂ + evalLe1 β y₂ ≠ 0; simp [h2α, h2β]
      have hℓ_line : ∀ t : ZMod p, evalLe1 ℓ (a + t • (b - a)) = 0 := fun t => by
        simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hℓa hℓb ⊢
        linear_combination (1 - t) * hℓa + t * hℓb
      have hHc : evalLe1 cH c = 0 := by
        rw [hc_eq]
        simp only [evalLe1, monLe1Vec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hHa hHb ⊢
        linear_combination (1 - s0) * hHa + s0 * hHb
      have hli5 := rank_monLe2_collinear_three_plus_two (a := a) (d := b - a) (y₁ := y₁) (y₂ := y₂)
        (sub_ne_zero.mpr hab.symm) (t₀ := 0) (t₁ := 1) (t₂ := s0) zero_ne_one hs0_ne0.symm hs0_ne1.symm
        hℓ_line hℓy₁ hℓy₂ hy12
      have hrk5 : 5 ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) (Y.filter fun i => evalLe1 cH (S i) = 0) := by
        apply card_le_vecRank_of_linIndep_image _ hli5
        intro i; fin_cases i
        · rcases Finset.mem_image.mp haP with ⟨x, hxY, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHa⟩, by simp⟩
        · rcases Finset.mem_image.mp hbP with ⟨x, hxY, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHb⟩, by simp⟩
        · rcases Finset.mem_image.mp hcP with ⟨x, hxY, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hHc⟩, by dsimp only; exact hc_eq⟩
        · rcases Finset.mem_image.mp hy₁P with ⟨x, hxY, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hy₁H⟩, rfl⟩
        · rcases Finset.mem_image.mp hy₂P with ⟨x, hxY, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hy₂H⟩, rfl⟩
      have hcap := plane_quadric_rank_le_of_card_ge hp hp3 hno hYs hYcard hrk cH hcH
      omega
    have hev_sub : ∀ (t : ZMod p) (x : Fin 3 → ZMod p),
        evalLe1 (α - t • β) x = evalLe1 α x - t * evalLe1 β x := fun t x => by
      simp only [evalLe1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    have hpen := card_le_of_pencil_bound P a b hab p 1 α β hL_le_p
      (hplane_off1 β hβnc hβa hβb)
      (fun t => hplane_off1 (α - t • β) (hαβnc t) (by rw [hev_sub, hαa, hβa]; ring)
        (by rw [hev_sub, hαb, hβb]; ring))
    omega
  ·
    push Not at hcol3
    obtain ⟨u, huP, v, hvP, huv⟩ : ∃ u ∈ P, ∃ v ∈ P, u ≠ v := Finset.one_lt_card.mp (by omega)
    have hplane4 : ∀ cH : Fin 4 → ZMod p, (cH 1 ≠ 0 ∨ cH 2 ≠ 0 ∨ cH 3 ≠ 0) →
        (P.filter fun x => evalLe1 cH x = 0).card ≤ 4 := by
      intro cH hcH
      by_contra hgt
      obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (P.filter fun x => evalLe1 cH x = 0).card by omega)
      obtain ⟨e⟩ : Nonempty (Fin 5 ≃ Q) := ⟨(Fintype.equivFinOfCardEq (by simp [hQcard])).symm⟩
      let pts : Fin 5 → Fin 3 → ZMod p := fun i => (e i).val
      have hinj : Function.Injective pts := fun i j h => e.injective (Subtype.ext h)
      have hpts_P : ∀ i, pts i ∈ P := fun i => (Finset.mem_filter.mp (hQsub (e i).property)).1
      have hpts_H : ∀ i, evalLe1 cH (pts i) = 0 := fun i => (Finset.mem_filter.mp (hQsub (e i).property)).2
      have hli5 := rank_monLe2_five_no_three_collinear (pts := pts) hinj (fun i j k hij hik hjk =>
        hcol3 (pts i) (hpts_P i) (pts j) (hpts_P j) (pts k) (hpts_P k)
          (fun h => hij (hinj h)) (fun h => hik (hinj h)) (fun h => hjk (hinj h)))
      have hrk5 : 5 ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) (Y.filter fun i => evalLe1 cH (S i) = 0) := by
        apply card_le_vecRank_of_linIndep_image _ hli5
        intro i
        rcases Finset.mem_image.mp (hpts_P i) with ⟨x, hxY, hxS⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY, hxS.symm ▸ hpts_H i⟩, hxS⟩
      have hcap := plane_quadric_rank_le_of_card_ge hp hp3 hno hYs hYcard hrk cH hcH
      omega
    obtain ⟨α, β, hαu, hαv, hβu, hβv, hβnc, hαβnc, hiff⟩ := exists_line_pencil u v huv
    have hL_le2 : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0).card ≤ 2 := by
      have hsub : (P.filter fun x => evalLe1 α x = 0 ∧ evalLe1 β x = 0) ⊆ {u, v} := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxP, hxL⟩
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        obtain ⟨s0, hs0⟩ := (hiff x).mp hxL
        exact hcol3 u huP v hvP x hxP huv (Ne.symm hnot.1) (Ne.symm hnot.2) s0 hs0
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair huv])
    have hplane_off2 : ∀ cH : Fin 4 → ZMod p, (cH 1 ≠ 0 ∨ cH 2 ≠ 0 ∨ cH 3 ≠ 0) →
        evalLe1 cH u = 0 → evalLe1 cH v = 0 →
        (P.filter fun x => evalLe1 cH x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)).card ≤ 2 := by
      intro cH hcH hHu hHv
      let S_all := P.filter fun x => evalLe1 cH x = 0
      let S_off := P.filter fun x => evalLe1 cH x = 0 ∧ ¬(evalLe1 α x = 0 ∧ evalLe1 β x = 0)
      have hdisj : Disjoint ({u, v} : Finset (Fin 3 → ZMod p)) S_off := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        have hnotL := (Finset.mem_filter.mp hx2).2.2
        rcases hx1 with rfl | rfl
        · exact hnotL ⟨hαu, hβu⟩
        · exact hnotL ⟨hαv, hβv⟩
      have hsub : ({u, v} : Finset (Fin 3 → ZMod p)) ∪ S_off ⊆ S_all := by
        intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨huP, hHu⟩
          · exact Finset.mem_filter.mpr ⟨hvP, hHv⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv] at hc
      have h4 : S_all.card ≤ 4 := hplane4 cH hcH
      change S_off.card ≤ 2
      omega
    have hev_sub : ∀ (t : ZMod p) (x : Fin 3 → ZMod p),
        evalLe1 (α - t • β) x = evalLe1 α x - t * evalLe1 β x := fun t x => by
      simp only [evalLe1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    have hpen := card_le_of_pencil_bound P u v huv 2 2 α β hL_le2
      (hplane_off2 β hβnc hβu hβv)
      (fun t => hplane_off2 (α - t • β) (hαβnc t) (by rw [hev_sub, hαu, hβu]; ring)
        (by rw [hev_sub, hαv, hβv]; ring))
    omega

end Rank7And8Caps

section Rank9QuadricCap

private lemma card_quad_roots_le_two {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (ha : a ≠ 0) :
    ((Finset.univ : Finset (ZMod p)).filter fun x => a * x ^ 2 + b * x + c = 0).card ≤ 2 := by
  by_contra hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ ((Finset.univ : Finset (ZMod p)).filter fun x => a * x ^ 2 + b * x + c = 0).card by omega)
  obtain ⟨e⟩ : Nonempty (Fin 3 ≃ S) := ⟨(Fintype.equivFinOfCardEq (by simp [hScard])).symm⟩
  let x₀ := (e 0).val; let x₁ := (e 1).val; let x₂ := (e 2).val
  have h01 : x₀ ≠ x₁ := fun h => by have := e.injective (Subtype.ext h); omega
  have h02 : x₀ ≠ x₂ := fun h => by have := e.injective (Subtype.ext h); omega
  have h12 : x₁ ≠ x₂ := fun h => by have := e.injective (Subtype.ext h); omega
  have r0 : a * x₀ ^ 2 + b * x₀ + c = 0 := (Finset.mem_filter.mp (hSsub (e 0).property)).2
  have r1 : a * x₁ ^ 2 + b * x₁ + c = 0 := (Finset.mem_filter.mp (hSsub (e 1).property)).2
  have r2 : a * x₂ ^ 2 + b * x₂ + c = 0 := (Finset.mem_filter.mp (hSsub (e 2).property)).2
  have d01 : a * (x₀ + x₁) + b = 0 := by
    have hmul : (x₀ - x₁) * (a * (x₀ + x₁) + b) = 0 := by linear_combination r0 - r1
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h01)
  have d02 : a * (x₀ + x₂) + b = 0 := by
    have hmul : (x₀ - x₂) * (a * (x₀ + x₂) + b) = 0 := by linear_combination r0 - r2
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h02)
  have hmul : a * (x₁ - x₂) = 0 := by linear_combination d01 - d02
  exact h12 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha))

private lemma card_diag_conic_zero_le {p : ℕ} [Fact p.Prime] (a b : ZMod p) (_ha : a ≠ 0) (hb : b ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy => a * xy.1 ^ 2 + b * xy.2 ^ 2 = 0).card ≤ 2 * p - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set S := (Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy => a * xy.1 ^ 2 + b * xy.2 ^ 2 = 0
  have hpart : S.card = ∑ x : ZMod p, (S.filter fun xy => xy.1 = x).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext xy; simp
    · intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro xy h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : (S.filter fun xy => xy.1 = 0).card ≤ 1 := by
    have hsub : S.filter (fun xy => xy.1 = 0) ⊆ {(0, 0)} := by
      intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hS, hx0⟩
      have heq := (Finset.mem_filter.mp hS).2
      rw [hx0] at heq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at heq
      have hy0 : xy.2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left hb)
      exact Finset.mem_singleton.mpr (Prod.ext hx0 hy0)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hrest : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (S.filter fun xy => xy.1 = x).card ≤ 2 := by
    intro x _
    have hmap : (S.filter fun xy => xy.1 = x).card ≤
        ((Finset.univ : Finset (ZMod p)).filter fun y => b * y ^ 2 + 0 * y + a * x ^ 2 = 0).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro xy hxy
        rcases Finset.mem_filter.mp hxy with ⟨hS, hxx⟩
        have heq := (Finset.mem_filter.mp hS).2
        rw [hxx] at heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination heq⟩
      · intro p1 hp1 p2 hp2 hy
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) hy
    exact hmap.trans (card_quad_roots_le_two b 0 (a * x ^ 2) hb)
  have hsum_le : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (S.filter fun xy => xy.1 = x).card ≤ 2 * (p - 1) := by
    calc _ ≤ ∑ _x ∈ (Finset.univ : Finset (ZMod p)).erase 0, 2 := Finset.sum_le_sum hrest
      _ = ((Finset.univ : Finset (ZMod p)).erase 0).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = (p - 1) * 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      _ = 2 * (p - 1) := mul_comm _ _
  omega

private lemma card_diag_conic_nonzero_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a b c : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy => a * xy.1 ^ 2 + b * xy.2 ^ 2 = c).card ≤ p + 1 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2; have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by omega) hdvd; omega
  set S := (Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy => a * xy.1 ^ 2 + b * xy.2 ^ 2 = c
  by_cases hemp : S = ∅
  · rw [hemp]; simp
  obtain ⟨⟨x₀, y₀⟩, h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have h0eq : a * x₀ ^ 2 + b * y₀ ^ 2 = c := (Finset.mem_filter.mp h0).2
  by_cases hy0 : y₀ = 0
  · let S' := S.erase (x₀, y₀)
    have hinj : Set.InjOn (fun xy : ZMod p × ZMod p => (xy.2 - y₀) * (xy.1 - x₀)⁻¹) S' := by
      intro p1 hp1 p2 hp2 hteq
      have h1S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp1)).2
      have h2S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp2)).2
      have h1x : p1.1 ≠ x₀ := by
        intro hx; rw [hx] at h1S; rw [hy0] at h0eq
        have hy1 : p1.2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by linear_combination h1S - h0eq : b * p1.2 ^ 2 = 0)).resolve_left hb)
        exact (Finset.ne_of_mem_erase hp1) (Prod.ext hx (hy1.trans hy0.symm))
      have h2x : p2.1 ≠ x₀ := by
        intro hx; rw [hx] at h2S; rw [hy0] at h0eq
        have hy2 : p2.2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by linear_combination h2S - h0eq : b * p2.2 ^ 2 = 0)).resolve_left hb)
        exact (Finset.ne_of_mem_erase hp2) (Prod.ext hx (hy2.trans hy0.symm))
      set t := (p1.2 - y₀) * (p1.1 - x₀)⁻¹
      have h1y : p1.2 - y₀ = t * (p1.1 - x₀) := by simp [t, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h1x)]
      have h2y : p2.2 - y₀ = t * (p2.1 - x₀) := by
        have ht2 : t = (p2.2 - y₀) * (p2.1 - x₀)⁻¹ := hteq
        rw [ht2, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h2x), mul_one]
      have heq1 : (a + b * t ^ 2) * (p1.1 - x₀) = -(2 * a * x₀) := by
        have hmul : (p1.1 - x₀) * ((a + b * t ^ 2) * (p1.1 - x₀) + 2 * a * x₀) = 0 := by
          rw [hy0] at h0eq h1y; linear_combination h1S - h0eq - b * (p1.2 + t * (p1.1 - x₀)) * h1y
        linear_combination (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1x)
      have heq2 : (a + b * t ^ 2) * (p2.1 - x₀) = -(2 * a * x₀) := by
        have hmul : (p2.1 - x₀) * ((a + b * t ^ 2) * (p2.1 - x₀) + 2 * a * x₀) = 0 := by
          rw [hy0] at h0eq h2y; linear_combination h2S - h0eq - b * (p2.2 + t * (p2.1 - x₀)) * h2y
        linear_combination (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h2x)
      have hdenom : a + b * t ^ 2 ≠ 0 := by
        intro hd0; rw [hd0, zero_mul] at heq1
        have hx0_0 : x₀ = 0 := by
          have : 2 * a * x₀ = 0 := by linear_combination heq1
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2ne ha)
        rw [hx0_0, hy0] at h0eq; simp at h0eq; exact hc h0eq.symm
      have hx12 : p1.1 = p2.1 := by
        have : (a + b * t ^ 2) * (p1.1 - p2.1) = 0 := by linear_combination heq1 - heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdenom)
      exact Prod.ext hx12 (by linear_combination h1y - h2y + t * hx12)
    have hcard' : S'.card ≤ p := by
      have h := Finset.card_le_card_of_injOn (fun xy : ZMod p × ZMod p => (xy.2 - y₀) * (xy.1 - x₀)⁻¹)
        (fun _ _ => Finset.mem_univ _) hinj
      simpa [ZMod.card] using h
    have he : S'.card + 1 = S.card := by
      have := Finset.card_erase_add_one h0; exact this
    omega
  ·
    let t_tan : ZMod p := -(a * x₀) * (b * y₀)⁻¹
    let S' := S \ {(x₀, y₀), (x₀, -y₀)}
    have hmap_ne_tan : ∀ xy ∈ S', (xy.2 - y₀) * (xy.1 - x₀)⁻¹ ∈ (Finset.univ : Finset (ZMod p)).erase t_tan := by
      intro xy hxy
      rcases Finset.mem_sdiff.mp hxy with ⟨hxyS, hnot2⟩
      have heq := (Finset.mem_filter.mp hxyS).2
      have hxne : xy.1 ≠ x₀ := by
        intro hx; apply hnot2
        have hy2 : xy.2 ^ 2 = y₀ ^ 2 := by
          have : b * (xy.2 ^ 2 - y₀ ^ 2) = 0 := by rw [hx] at heq; linear_combination heq - h0eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hx hy))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hx hy)))
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro htan
      have hy_rel : xy.2 - y₀ = t_tan * (xy.1 - x₀) := by
        rw [← htan, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hxne), mul_one]
      have htan_mul : b * y₀ * t_tan = -(a * x₀) := by
        dsimp only [t_tan]
        rw [mul_comm (-(a * x₀)), ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hb hy0), one_mul]
      have hquad : (a + b * t_tan ^ 2) * (xy.1 - x₀) ^ 2 = 0 := by
        linear_combination heq - h0eq - b * (xy.2 + y₀ + t_tan * (xy.1 - x₀)) * hy_rel
          - 2 * (xy.1 - x₀) * htan_mul
      have hd0 : a + b * t_tan ^ 2 = 0 :=
        (mul_eq_zero.mp hquad).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hxne))
      have hc0' : (b * y₀) ^ 2 * (a + b * t_tan ^ 2) = a * b * c := by
        have h1 : (b * y₀ * t_tan) ^ 2 = (a * x₀) ^ 2 := by rw [htan_mul]; ring
        linear_combination b * h1 + a * b * h0eq
      rw [hd0, mul_zero] at hc0'
      exact mul_ne_zero (mul_ne_zero ha hb) hc hc0'.symm
    have hinj : Set.InjOn (fun xy : ZMod p × ZMod p => (xy.2 - y₀) * (xy.1 - x₀)⁻¹) S' := by
      intro p1 hp1 p2 hp2 hteq
      have h1x : p1.1 ≠ x₀ := by
        intro hx; rcases Finset.mem_sdiff.mp hp1 with ⟨h1S, hnot⟩; apply hnot
        have hy2 : p1.2 ^ 2 = y₀ ^ 2 := by
          have : b * (p1.2 ^ 2 - y₀ ^ 2) = 0 := by
            have := (Finset.mem_filter.mp h1S).2; rw [hx] at this; linear_combination this - h0eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hx hy))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hx hy)))
      have h2x : p2.1 ≠ x₀ := by
        intro hx; rcases Finset.mem_sdiff.mp hp2 with ⟨h2S, hnot⟩; apply hnot
        have hy2 : p2.2 ^ 2 = y₀ ^ 2 := by
          have : b * (p2.2 ^ 2 - y₀ ^ 2) = 0 := by
            have := (Finset.mem_filter.mp h2S).2; rw [hx] at this; linear_combination this - h0eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hx hy))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hx hy)))
      set t := (p1.2 - y₀) * (p1.1 - x₀)⁻¹
      have h1S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).2
      have h2S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).2
      have h1y : p1.2 - y₀ = t * (p1.1 - x₀) := by simp [t, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h1x)]
      have h2y : p2.2 - y₀ = t * (p2.1 - x₀) := by
        have ht2 : t = (p2.2 - y₀) * (p2.1 - x₀)⁻¹ := hteq
        rw [ht2, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h2x), mul_one]
      have heq1 : (a + b * t ^ 2) * (p1.1 - x₀) = -2 * (a * x₀ + b * y₀ * t) := by
        have hmul : (p1.1 - x₀) * ((a + b * t ^ 2) * (p1.1 - x₀) + 2 * (a * x₀ + b * y₀ * t)) = 0 := by
          linear_combination h1S - h0eq - b * (p1.2 + y₀ + t * (p1.1 - x₀)) * h1y
        linear_combination (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1x)
      have heq2 : (a + b * t ^ 2) * (p2.1 - x₀) = -2 * (a * x₀ + b * y₀ * t) := by
        have hmul : (p2.1 - x₀) * ((a + b * t ^ 2) * (p2.1 - x₀) + 2 * (a * x₀ + b * y₀ * t)) = 0 := by
          linear_combination h2S - h0eq - b * (p2.2 + y₀ + t * (p2.1 - x₀)) * h2y
        linear_combination (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h2x)
      have hdenom : a + b * t ^ 2 ≠ 0 := by
        intro hd0; rw [hd0, zero_mul] at heq1
        have hlin : a * x₀ + b * y₀ * t = 0 := by
          have : 2 * (a * x₀ + b * y₀ * t) = 0 := by linear_combination heq1
          exact (mul_eq_zero.mp this).resolve_left h2ne
        have ht_is_tan : t = t_tan := by
          have : b * y₀ * (t - t_tan) = 0 := by
            have htm : b * y₀ * t_tan = -(a * x₀) := by
              dsimp only [t_tan]
              rw [mul_comm (-(a * x₀)), ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hb hy0), one_mul]
            linear_combination hlin - htm
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hb hy0))
        exact (Finset.mem_erase.mp (hmap_ne_tan p1 hp1)).1 ht_is_tan
      have hx12 : p1.1 = p2.1 := by
        have : (a + b * t ^ 2) * (p1.1 - p2.1) = 0 := by linear_combination heq1 - heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdenom)
      exact Prod.ext hx12 (by linear_combination h1y - h2y + t * hx12)
    have hcard' : S'.card ≤ p - 1 := by
      have h := Finset.card_le_card_of_injOn _ hmap_ne_tan hinj
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h
    have hsub : S ⊆ S' ∪ {(x₀, y₀), (x₀, -y₀)} := fun x hx => by
      by_cases h2 : x ∈ ({(x₀, y₀), (x₀, -y₀)} : Finset _)
      · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2le : ({(x₀, y₀), (x₀, -y₀)} : Finset (ZMod p × ZMod p)).card ≤ 2 := Finset.card_le_two
    omega

private lemma card_quadric_two_diag_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (h2ne : (2 : ZMod p) ≠ 0)
    (P : Finset (Fin 3 → ZMod p)) (d0 d1 d2 l0 l1 l2 : ZMod p)
    (hP_van : ∀ u ∈ P, 1 + l0 * u 0 + l1 * u 1 + l2 * u 2 +
      d0 * u 0 ^ 2 + d1 * u 1 ^ 2 + d2 * u 2 ^ 2 = 0)
    (hno_two_planes : ∀ (a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ : ZMod p),
      (a₁ ≠ 0 ∨ b₁ ≠ 0 ∨ c₁ ≠ 0) → (a₂ ≠ 0 ∨ b₂ ≠ 0 ∨ c₂ ≠ 0) →
      (∀ u ∈ P, (e₁ + a₁ * u 0 + b₁ * u 1 + c₁ * u 2) * (e₂ + a₂ * u 0 + b₂ * u 1 + c₂ * u 2) = 0) →
      False)
    (e : Equiv.Perm (Fin 3))
    (hda : ![d0, d1, d2] (e 0) ≠ 0) (hdb : ![d0, d1, d2] (e 1) ≠ 0) :
    P.card ≤ p * p + 3 * p - 4 := by
  classical
  have hp3 : 3 ≤ p := by omega
  let da := ![d0, d1, d2] (e 0); let db := ![d0, d1, d2] (e 1); let dc := ![d0, d1, d2] (e 2)
  let la := ![l0, l1, l2] (e 0); let lb := ![l0, l1, l2] (e 1); let lc := ![l0, l1, l2] (e 2)
  let perm : (Fin 3 → ZMod p) → (ZMod p × ZMod p × ZMod p) := fun u => (u (e 0), u (e 1), u (e 2))
  have hperm_inj : Function.Injective perm := by
    intro u v h; ext k
    have h0 : u (e 0) = v (e 0) := congrArg Prod.fst h
    have h1 : u (e 1) = v (e 1) := congrArg (fun t => t.2.1) h
    have h2 : u (e 2) = v (e 2) := congrArg (fun t => t.2.2) h
    obtain ⟨j, rfl⟩ := e.surjective k
    fin_cases j <;> assumption
  have hPe_eq : ∀ u ∈ P,
      1 + la * u (e 0) + lb * u (e 1) + lc * u (e 2) +
        da * u (e 0) ^ 2 + db * u (e 1) ^ 2 + dc * u (e 2) ^ 2 = 0 := by
    intro u hu
    have h := hP_van u hu
    have hsumL : la * u (e 0) + lb * u (e 1) + lc * u (e 2) = l0 * u 0 + l1 * u 1 + l2 * u 2 := by
      have := Equiv.sum_comp e (fun k : Fin 3 => ![l0, l1, l2] k * u k)
      simpa [Fin.sum_univ_three, la, lb, lc] using this
    have hsumD : da * u (e 0) ^ 2 + db * u (e 1) ^ 2 + dc * u (e 2) ^ 2 =
        d0 * u 0 ^ 2 + d1 * u 1 ^ 2 + d2 * u 2 ^ 2 := by
      have := Equiv.sum_comp e (fun k : Fin 3 => ![d0, d1, d2] k * u k ^ 2)
      simpa [Fin.sum_univ_three, da, db, dc] using this
    linear_combination h + hsumL + hsumD
  let xa : ZMod p := la * (2 * da)⁻¹
  let yb : ZMod p := lb * (2 * db)⁻¹
  let c0 : ZMod p := da * xa ^ 2 + db * yb ^ 2 - 1
  let fz : ZMod p → ZMod p := fun z => (-dc) * z ^ 2 + (-lc) * z + c0
  have hcomp_sq : ∀ u ∈ P, da * (u (e 0) + xa) ^ 2 + db * (u (e 1) + yb) ^ 2 = fz (u (e 2)) := by
    intro u hu
    have h := hPe_eq u hu
    have hx : 2 * da * xa = la := by
      dsimp only [xa]; rw [mul_comm la, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h2ne hda), one_mul]
    have hy : 2 * db * yb = lb := by
      dsimp only [yb]; rw [mul_comm lb, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h2ne hdb), one_mul]
    dsimp only [fz, c0]
    linear_combination h + u (e 0) * hx + u (e 1) * hy
  by_cases hfz0 : dc = 0 ∧ lc = 0 ∧ c0 = 0
  · by_cases hsq : ∃ r : ZMod p, da + db * r ^ 2 = 0
    · rcases hsq with ⟨r, hr⟩
      exfalso
      have hfac : ∀ u ∈ P, ((u (e 1) + yb) - r * (u (e 0) + xa)) * ((u (e 1) + yb) + r * (u (e 0) + xa)) = 0 := by
        intro u hu
        have h := hcomp_sq u hu
        simp [fz, hfz0.1, hfz0.2.1, hfz0.2.2] at h
        have : db * (((u (e 1) + yb) - r * (u (e 0) + xa)) * ((u (e 1) + yb) + r * (u (e 0) + xa))) = 0 := by
          linear_combination h - (u (e 0) + xa) ^ 2 * hr
        exact (mul_eq_zero.mp this).resolve_left hdb
      let c1v : Fin 3 → ZMod p := fun k => (if k = e 1 then 1 else 0) - r * (if k = e 0 then 1 else 0)
      let c2v : Fin 3 → ZMod p := fun k => (if k = e 1 then 1 else 0) + r * (if k = e 0 then 1 else 0)
      have hc1_e1 : c1v (e 1) = 1 := by
        have hne : e 1 ≠ e 0 := fun h => absurd (e.injective h) (by decide)
        simp [c1v, hne]
      have hc2_e1 : c2v (e 1) = 1 := by
        have hne : e 1 ≠ e 0 := fun h => absurd (e.injective h) (by decide)
        simp [c2v, hne]
      have hnc1 : c1v 0 ≠ 0 ∨ c1v 1 ≠ 0 ∨ c1v 2 ≠ 0 := by
        have h1 := hc1_e1; generalize he1 : e 1 = idx at h1; fin_cases idx <;> simp_all
      have hnc2 : c2v 0 ≠ 0 ∨ c2v 1 ≠ 0 ∨ c2v 2 ≠ 0 := by
        have h1 := hc2_e1; generalize he1 : e 1 = idx at h1; fin_cases idx <;> simp_all
      apply hno_two_planes (c1v 0) (c1v 1) (c1v 2) (yb - r * xa) (c2v 0) (c2v 1) (c2v 2) (yb + r * xa) hnc1 hnc2
      intro u hu
      have hsum1 : c1v 0 * u 0 + c1v 1 * u 1 + c1v 2 * u 2 = u (e 1) - r * u (e 0) := by
        have hne : e 1 ≠ e 0 := fun h => absurd (e.injective h) (by decide)
        have := Equiv.sum_comp e (fun k : Fin 3 => c1v k * u k)
        simp only [Fin.sum_univ_three] at this
        rw [← this]; simp [c1v, hne, show e 0 ≠ e 1 from hne.symm,
          show e 2 ≠ e 0 from fun h => absurd (e.injective h) (by decide),
          show e 2 ≠ e 1 from fun h => absurd (e.injective h) (by decide)]; ring
      have hsum2 : c2v 0 * u 0 + c2v 1 * u 1 + c2v 2 * u 2 = u (e 1) + r * u (e 0) := by
        have hne : e 1 ≠ e 0 := fun h => absurd (e.injective h) (by decide)
        have := Equiv.sum_comp e (fun k : Fin 3 => c2v k * u k)
        simp only [Fin.sum_univ_three] at this
        rw [← this]; simp [c2v, hne, show e 0 ≠ e 1 from hne.symm,
          show e 2 ≠ e 0 from fun h => absurd (e.injective h) (by decide),
          show e 2 ≠ e 1 from fun h => absurd (e.injective h) (by decide)]; ring
      have := hfac u hu
      linear_combination this + (yb + r * xa + u (e 1) + r * u (e 0)) * hsum1 +
        (yb - r * xa + c1v 0 * u 0 + c1v 1 * u 1 + c1v 2 * u 2) * hsum2
    · push Not at hsq
      have huniq : ∀ u ∈ P, u (e 0) = -xa ∧ u (e 1) = -yb := by
        intro u hu
        have h := hcomp_sq u hu
        simp [fz, hfz0.1, hfz0.2.1, hfz0.2.2] at h
        by_cases hx : u (e 0) + xa = 0
        · have hy : u (e 1) + yb = 0 := by
            rw [hx] at h; simp at h
            exact h.resolve_left hdb
          exact ⟨by linear_combination hx, by linear_combination hy⟩
        · exfalso; apply hsq ((u (e 1) + yb) * (u (e 0) + xa)⁻¹)
          have hmul : (u (e 0) + xa) ^ 2 * (da + db * ((u (e 1) + yb) * (u (e 0) + xa)⁻¹) ^ 2) = 0 := by
            have hinv : (u (e 0) + xa) * (u (e 0) + xa)⁻¹ = 1 := mul_inv_cancel₀ hx
            calc _ = da * (u (e 0) + xa) ^ 2 + db * (u (e 1) + yb) ^ 2 * ((u (e 0) + xa) * (u (e 0) + xa)⁻¹) ^ 2 := by ring
              _ = da * (u (e 0) + xa) ^ 2 + db * (u (e 1) + yb) ^ 2 := by rw [hinv]; ring
              _ = 0 := h
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hx)
      have hle_p : P.card ≤ p := by
        have h := Finset.card_le_card_of_injOn (fun u : Fin 3 → ZMod p => u (e 2))
          (fun _ _ => Finset.mem_univ _) (fun u hu v hv hz => hperm_inj (Prod.ext
            ((huniq u hu).1.trans (huniq v hv).1.symm)
            (Prod.ext ((huniq u hu).2.trans (huniq v hv).2.symm) hz)))
        simpa [ZMod.card] using h
      have : p ≤ p * p + 3 * p - 4 := by omega
      omega
  · let Z0 := (Finset.univ : Finset (ZMod p)).filter fun z => fz z = 0
    have hZ0_le2 : Z0.card ≤ 2 := by
      by_cases hdc : dc ≠ 0
      · exact card_quad_roots_le_two (-dc) (-lc) c0 (neg_ne_zero.mpr hdc)
      · push Not at hdc
        by_cases hlc : lc ≠ 0
        · have hsub : Z0 ⊆ {c0 * lc⁻¹} := by
            intro z hz; have h := (Finset.mem_filter.mp hz).2
            simp [fz, hdc] at h
            refine Finset.mem_singleton.mpr ?_
            have : lc * z = c0 := by linear_combination -h
            calc z = lc⁻¹ * (lc * z) := by rw [← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
              _ = c0 * lc⁻¹ := by rw [this, mul_comm]
          exact (Finset.card_le_card hsub).trans (by simp)
        · push Not at hlc
          have hc0_ne : c0 ≠ 0 := fun h => hfz0 ⟨hdc, hlc, h⟩
          have hemp : Z0 = ∅ := by
            ext z; simp [Z0, fz, hdc, hlc, hc0_ne]
          rw [hemp]; simp
    have hpart : P.card = ∑ z : ZMod p, (P.filter fun u => u (e 2) = z).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib_zero : ∀ z ∈ Z0, (P.filter fun u => u (e 2) = z).card ≤ 2 * p - 1 := by
      intro z hz
      have hfzz : fz z = 0 := (Finset.mem_filter.mp hz).2
      have hinj : (P.filter fun u => u (e 2) = z).card ≤
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy => da * xy.1 ^ 2 + db * xy.2 ^ 2 = 0).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u (e 0) + xa, u (e 1) + yb)) ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huP, huz⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := hcomp_sq u huP; rw [huz, hfzz] at this; exact this
        · intro u hu v hv heq
          have h0 : u (e 0) = v (e 0) := by have := congrArg Prod.fst heq; linear_combination this
          have h1 : u (e 1) = v (e 1) := by have := congrArg Prod.snd heq; linear_combination this
          have h2 : u (e 2) = v (e 2) := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
          exact hperm_inj (Prod.ext h0 (Prod.ext h1 h2))
      exact hinj.trans (card_diag_conic_zero_le da db hda hdb)
    have hfib_nz : ∀ z ∉ Z0, (P.filter fun u => u (e 2) = z).card ≤ p + 1 := by
      intro z hz
      have hfzz : fz z ≠ 0 := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hinj : (P.filter fun u => u (e 2) = z).card ≤
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun xy => da * xy.1 ^ 2 + db * xy.2 ^ 2 = fz z).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u (e 0) + xa, u (e 1) + yb)) ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huP, huz⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := hcomp_sq u huP; rw [huz] at this; exact this
        · intro u hu v hv heq
          have h0 : u (e 0) = v (e 0) := by have := congrArg Prod.fst heq; linear_combination this
          have h1 : u (e 1) = v (e 1) := by have := congrArg Prod.snd heq; linear_combination this
          have h2 : u (e 2) = v (e 2) := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
          exact hperm_inj (Prod.ext h0 (Prod.ext h1 h2))
      exact hinj.trans (card_diag_conic_nonzero_le hp3 da db (fz z) hda hdb hfzz)
    rw [hpart, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p)) (fun z => fz z = 0)]
    have hs1 : ∑ z ∈ Z0, (P.filter fun u => u (e 2) = z).card ≤ Z0.card * (2 * p - 1) := by
      calc _ ≤ ∑ _z ∈ Z0, (2 * p - 1) := Finset.sum_le_sum hfib_zero
        _ = Z0.card * (2 * p - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ z ∈ (Finset.univ : Finset (ZMod p)).filter (fun z => ¬ fz z = 0),
        (P.filter fun u => u (e 2) = z).card ≤ (p - Z0.card) * (p + 1) := by
      have hfc : ((Finset.univ : Finset (ZMod p)).filter (fun z => ¬ fz z = 0)).card = p - Z0.card := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p))) (p := fun z => fz z = 0)
        rw [Finset.card_univ, ZMod.card] at h
        change Z0.card + _ = p at h
        omega
      calc _ ≤ ∑ _z ∈ (Finset.univ : Finset (ZMod p)).filter (fun z => ¬ fz z = 0), (p + 1) :=
            Finset.sum_le_sum fun z hz => hfib_nz z (fun hmem => (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hmem).2)
        _ = (p - Z0.card) * (p + 1) := by rw [Finset.sum_const, smul_eq_mul, hfc]
    have hbound : Z0.card * (2 * p - 1) + (p - Z0.card) * (p + 1) ≤ p * p + 3 * p - 4 := by
      have hcases : Z0.card = 0 ∨ Z0.card = 1 ∨ Z0.card = 2 := by omega
      rcases hcases with h | h | h
      · rw [h, zero_mul, zero_add, Nat.sub_zero]
        zify [show 4 ≤ p * p + 3 * p by omega]; nlinarith
      · rw [h, one_mul]
        zify [show 1 ≤ 2 * p by omega, show 1 ≤ p by omega, show 4 ≤ p * p + 3 * p by omega]; nlinarith
      · rw [h]
        zify [show 1 ≤ 2 * p by omega, show 2 ≤ p by omega, show 4 ≤ p * p + 3 * p by omega]; nlinarith
    change (∑ z ∈ Z0, (P.filter fun u => u (e 2) = z).card) +
        (∑ z ∈ (Finset.univ : Finset (ZMod p)).filter (fun z => ¬ fz z = 0),
          (P.filter fun u => u (e 2) = z).card) ≤ p * p + 3 * p - 4
    omega

theorem card_image_le_quadric_of_rank_9 {α : Type*} [DecidableEq α] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) [Fact p.Prime]
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {S : α → Fin 3 → ZMod p} {Y : Finset α} (hYs : Y.val.map S ≤ s)
    (hYcard : 8 * p - 5 ≤ Y.card)
    (hrk : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y = 9)
    (h0 : monLe2Vec (0 : Fin 3 → ZMod p) ∉
      Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (Y : Set α))) :
    (Y.image S).card ≤ p * p + 3 * p - 4 := by
  classical
  have hp3 : 3 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2; have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨q, hq0, hqY, _⟩ := exists_unique_quadric_of_rank9_zero_not_mem hrk h0
  obtain ⟨T, d0, d1, d2, hT_quad⟩ :=
    exists_diag_linearEquiv_quad3 hp hp3 (q 9) (q 6) (q 4) (q 8) (q 7) (q 5)
  let linFun : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun u => q 3 * (T u) 0 + q 2 * (T u) 1 + q 1 * (T u) 2
      map_add' := fun x y => by simp [map_add]; ring
      map_smul' := fun r x => by simp [map_smul]; ring }
  let l0 : ZMod p := linFun (Pi.single 0 1)
  let l1 : ZMod p := linFun (Pi.single 1 1)
  let l2 : ZMod p := linFun (Pi.single 2 1)
  have hT : ∀ u : Fin 3 → ZMod p,
      1 + l0 * u 0 + l1 * u 1 + l2 * u 2 + d0 * u 0 ^ 2 + d1 * u 1 ^ 2 + d2 * u 2 ^ 2 =
        evalLe2 q (T u) := by
    intro u
    have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
      ext k; fin_cases k <;> simp
    have hlin_u : q 3 * (T u) 0 + q 2 * (T u) 1 + q 1 * (T u) 2 = l0 * u 0 + l1 * u 1 + l2 * u 2 := by
      change linFun u = _
      conv_lhs => rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
      simp [l0, l1, l2, smul_eq_mul]; ring
    have hq_ev : evalLe2 q (T u) =
        q 0 + (q 3 * (T u) 0 + q 2 * (T u) 1 + q 1 * (T u) 2) +
        (q 9 * (T u) 0 ^ 2 + q 6 * (T u) 1 ^ 2 + q 4 * (T u) 2 ^ 2 +
          q 8 * (T u) 0 * (T u) 1 + q 7 * (T u) 0 * (T u) 2 + q 5 * (T u) 1 * (T u) 2) := by
      unfold evalLe2
      rw [Fin.sum_univ_def]
      have h10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
      rw [h10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, expVec3, Finsupp.add_apply,
        Finsupp.single_apply, Fin.prod_univ_three]
      norm_num; ring
    have hqd := hT_quad u; dsimp only at hqd
    rw [hq_ev, hq0, hlin_u, hqd]; ring
  have hcard_eq : (Y.image S).card = (Y.image (fun i => T.symm (S i))).card := by
    have heq : Y.image (fun i => T.symm (S i)) = (Y.image S).image T.symm := by
      ext v; simp
    rw [heq, Finset.card_image_of_injective _ T.symm.injective]
  rw [hcard_eq]
  set P := Y.image (fun i => T.symm (S i))
  have hP_van : ∀ u ∈ P, 1 + l0 * u 0 + l1 * u 1 + l2 * u 2 +
      d0 * u 0 ^ 2 + d1 * u 1 ^ 2 + d2 * u 2 ^ 2 = 0 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hiY, rfl⟩
    have hq := hqY i hiY
    have hTi := hT (T.symm (S i))
    rw [T.apply_symm_apply] at hTi
    rw [hTi]; exact hq
  have hno_two_planes : ∀ (a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ : ZMod p),
      (a₁ ≠ 0 ∨ b₁ ≠ 0 ∨ c₁ ≠ 0) → (a₂ ≠ 0 ∨ b₂ ≠ 0 ∨ c₂ ≠ 0) →
      (∀ u ∈ P, (e₁ + a₁ * u 0 + b₁ * u 1 + c₁ * u 2) * (e₂ + a₂ * u 0 + b₂ * u 1 + c₂ * u 2) = 0) →
      False := by
    intro a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ h1nc h2nc hcov
    let φ₁ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => a₁ * (T.symm v) 0 + b₁ * (T.symm v) 1 + c₁ * (T.symm v) 2
        map_add' := fun x y => by simp [map_add]; ring
        map_smul' := fun r x => by simp [map_smul]; ring }
    let φ₂ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => a₂ * (T.symm v) 0 + b₂ * (T.symm v) 1 + c₂ * (T.symm v) 2
        map_add' := fun x y => by simp [map_add]; ring
        map_smul' := fun r x => by simp [map_smul]; ring }
    let f₁ : Fin 4 → ZMod p := ![e₁, φ₁ (Pi.single 0 1), φ₁ (Pi.single 1 1), φ₁ (Pi.single 2 1)]
    let f₂ : Fin 4 → ZMod p := ![e₂, φ₂ (Pi.single 0 1), φ₂ (Pi.single 1 1), φ₂ (Pi.single 2 1)]
    have hf_ev : ∀ (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (e : ZMod p) (v : Fin 3 → ZMod p),
        evalLe1 ![e, φ (Pi.single 0 1), φ (Pi.single 1 1), φ (Pi.single 2 1)] v = e + φ v := by
      intro φ e v
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp
      conv_rhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
      simp [evalLe1, monLe1Vec, Fin.sum_univ_four]; ring
    have hf1_ne : f₁ ≠ 0 := by
      intro h0
      have hφ0 : ∀ v, φ₁ v = 0 := fun v => by
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
          ext k; fin_cases k <;> simp
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
        have h1 := congrFun h0 1; have h2 := congrFun h0 2; have h3 := congrFun h0 3
        simp [f₁] at h1 h2 h3; simp [h1, h2, h3]
      rcases h1nc with ha | hb | hc
      · have := hφ0 (T (Pi.single 0 1)); simp [φ₁] at this; exact ha this
      · have := hφ0 (T (Pi.single 1 1)); simp [φ₁] at this; exact hb this
      · have := hφ0 (T (Pi.single 2 1)); simp [φ₁] at this; exact hc this
    have hf2_ne : f₂ ≠ 0 := by
      intro h0
      have hφ0 : ∀ v, φ₂ v = 0 := fun v => by
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
          ext k; fin_cases k <;> simp
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
        have h1 := congrFun h0 1; have h2 := congrFun h0 2; have h3 := congrFun h0 3
        simp [f₂] at h1 h2 h3; simp [h1, h2, h3]
      rcases h2nc with ha | hb | hc
      · have := hφ0 (T (Pi.single 0 1)); simp [φ₂] at this; exact ha this
      · have := hφ0 (T (Pi.single 1 1)); simp [φ₂] at this; exact hb this
      · have := hφ0 (T (Pi.single 2 1)); simp [φ₂] at this; exact hc this
    have hle := card_le_of_union_two_planes hp hp3 hno hYs hf1_ne hf2_ne (fun i hi => by
      rw [hf_ev, hf_ev]
      simp only [φ₁, φ₂, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination hcov (T.symm (S i)) (Finset.mem_image_of_mem _ hi))
    omega
  by_cases h01 : d0 ≠ 0 ∧ d1 ≠ 0
  · exact card_quadric_two_diag_le hp5 h2ne P d0 d1 d2 l0 l1 l2 hP_van hno_two_planes
      (Equiv.refl _) h01.1 h01.2
  by_cases h02 : d0 ≠ 0 ∧ d2 ≠ 0
  · exact card_quadric_two_diag_le hp5 h2ne P d0 d1 d2 l0 l1 l2 hP_van hno_two_planes
      (Equiv.swap 1 2)
      (by rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; exact h02.1)
      (by rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]; exact h02.2)
  by_cases h12 : d1 ≠ 0 ∧ d2 ≠ 0
  · exact card_quadric_two_diag_le hp5 h2ne P d0 d1 d2 l0 l1 l2 hP_van hno_two_planes
      (Equiv.swap 0 2)
      (by rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide]; exact h12.2)
      (by rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]; exact h12.1)
  have hlin_var : ∀ (j : Fin 3), ![d0, d1, d2] j = 0 → ![l0, l1, l2] j ≠ 0 →
      P.card ≤ p * p := by
    intro j hdj hlj
    let proj : (Fin 3 → ZMod p) → (ZMod p × ZMod p) := fun u => (u (j.succAbove 0), u (j.succAbove 1))
    have hinj : Set.InjOn proj P := by
      intro u hu v hv heq
      have h0' : u (j.succAbove 0) = v (j.succAbove 0) := congrArg Prod.fst heq
      have h1' : u (j.succAbove 1) = v (j.succAbove 1) := congrArg Prod.snd heq
      have hru := hP_van u hu; have hrv := hP_van v hv
      have huj : u j = v j := by
        fin_cases j <;> simp [Fin.succAbove] at hdj hlj h0' h1' ⊢
        · have : l0 * (u 0 - v 0) = 0 := by rw [hdj] at hru hrv; linear_combination hru - hrv - l1 * h0' - l2 * h1' - d1 * (u 1 + v 1) * h0' - d2 * (u 2 + v 2) * h1'
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlj)
        · have : l1 * (u 1 - v 1) = 0 := by rw [hdj] at hru hrv; linear_combination hru - hrv - l0 * h0' - l2 * h1' - d0 * (u 0 + v 0) * h0' - d2 * (u 2 + v 2) * h1'
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlj)
        · have : l2 * (u 2 - v 2) = 0 := by rw [hdj] at hru hrv; linear_combination hru - hrv - l0 * h0' - l1 * h1' - d0 * (u 0 + v 0) * h0' - d1 * (u 1 + v 1) * h1'
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlj)
      ext k
      by_cases hkj : k = j
      · rw [hkj]; exact huj
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj
        fin_cases m <;> assumption
    have h := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    simpa [ZMod.card] using h
  by_cases hc0 : d0 = 0 ∧ l0 ≠ 0
  · have := hlin_var 0 hc0.1 hc0.2; omega
  by_cases hc1 : d1 = 0 ∧ l1 ≠ 0
  · have := hlin_var 1 hc1.1 hc1.2; omega
  by_cases hc2 : d2 = 0 ∧ l2 ≠ 0
  · have := hlin_var 2 hc2.1 hc2.2; omega
  exfalso
  have h1var : ∀ (k : Fin 3),
      (∀ u ∈ P, 1 + ![l0, l1, l2] k * u k + ![d0, d1, d2] k * u k ^ 2 = 0) → False := by
    intro k hkv
    have hdk : ![d0, d1, d2] k ≠ 0 := by
      intro hd0
      have hlk : ![l0, l1, l2] k = 0 := by
        fin_cases k
        · by_contra h; exact hc0 ⟨hd0, h⟩
        · by_contra h; exact hc1 ⟨hd0, h⟩
        · by_contra h; exact hc2 ⟨hd0, h⟩
      have hPne : P.Nonempty := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        exact ⟨T.symm (S i), Finset.mem_image_of_mem _ hi⟩
      obtain ⟨u, hu⟩ := hPne
      have := hkv u hu; rw [hd0, hlk] at this; simp at this
    let R := (Finset.univ : Finset (ZMod p)).filter fun x => 1 + ![l0, l1, l2] k * x + ![d0, d1, d2] k * x ^ 2 = 0
    have hR2 : R.card ≤ 2 := by
      have h := card_quad_roots_le_two (![d0, d1, d2] k) (![l0, l1, l2] k) 1 hdk
      convert h using 2; ext x; simp [R]; constructor <;> intro hh <;> linear_combination hh
    obtain ⟨r₁, r₂, hRsub⟩ : ∃ r₁ r₂ : ZMod p, ∀ x ∈ R, x = r₁ ∨ x = r₂ := by
      by_cases hR0 : R = ∅
      · exact ⟨0, 0, fun x hx => by rw [hR0] at hx; simp at hx⟩
      · obtain ⟨r₁, hr₁⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
        by_cases hR1 : (R.erase r₁) = ∅
        · refine ⟨r₁, r₁, fun x hx => Or.inl ?_⟩
          by_contra hne; have : x ∈ R.erase r₁ := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [hR1] at this; simp at this
        · obtain ⟨r₂, hr₂⟩ := Finset.nonempty_iff_ne_empty.mpr hR1
          refine ⟨r₁, r₂, fun x hx => ?_⟩
          by_cases hx1 : x = r₁
          · exact Or.inl hx1
          · right; by_contra hx2
            have h3 : ({r₁, r₂, x} : Finset (ZMod p)) ⊆ R := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact hr₁
              · exact Finset.mem_of_mem_erase hr₂
              · exact hx
            have hc3 : ({r₁, r₂, x} : Finset (ZMod p)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [Ne.symm (Finset.ne_of_mem_erase hr₂), Ne.symm hx1]),
                Finset.card_pair (Ne.symm hx2)]
            have := Finset.card_le_card h3; omega
    let cv : Fin 3 → ZMod p := fun i => if i = k then 1 else 0
    have hnc : cv 0 ≠ 0 ∨ cv 1 ≠ 0 ∨ cv 2 ≠ 0 := by fin_cases k <;> simp [cv]
    apply hno_two_planes (cv 0) (cv 1) (cv 2) (-r₁) (cv 0) (cv 1) (cv 2) (-r₂) hnc hnc
    intro u hu
    have hmemR : u k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv u hu⟩
    have hsum : cv 0 * u 0 + cv 1 * u 1 + cv 2 * u 2 = u k := by fin_cases k <;> simp [cv]
    rcases hRsub (u k) hmemR with h1 | h2
    · rw [show (-r₁) + cv 0 * u 0 + cv 1 * u 1 + cv 2 * u 2 = u k - r₁ by linear_combination hsum, h1, sub_self, zero_mul]
    · rw [show (-r₂) + cv 0 * u 0 + cv 1 * u 1 + cv 2 * u 2 = u k - r₂ by linear_combination hsum, h2, sub_self, mul_zero]
  by_cases hd0 : d0 ≠ 0
  · have hd1 : d1 = 0 := by by_contra h; exact h01 ⟨hd0, h⟩
    have hd2 : d2 = 0 := by by_contra h; exact h02 ⟨hd0, h⟩
    have hl1 : l1 = 0 := by by_contra h; exact hc1 ⟨hd1, h⟩
    have hl2 : l2 = 0 := by by_contra h; exact hc2 ⟨hd2, h⟩
    exact h1var 0 fun u hu => by have := hP_van u hu; simp [hd1, hd2, hl1, hl2] at this ⊢; linear_combination this
  · push Not at hd0
    have hl0 : l0 = 0 := by by_contra h; exact hc0 ⟨hd0, h⟩
    by_cases hd1 : d1 ≠ 0
    · have hd2 : d2 = 0 := by by_contra h; exact h12 ⟨hd1, h⟩
      have hl2 : l2 = 0 := by by_contra h; exact hc2 ⟨hd2, h⟩
      exact h1var 1 fun u hu => by have := hP_van u hu; simp [hd0, hd2, hl0, hl2] at this ⊢; linear_combination this
    · push Not at hd1
      have hl1 : l1 = 0 := by by_contra h; exact hc1 ⟨hd1, h⟩
      exact h1var 2 fun u hu => by have := hP_van u hu; simp [hd0, hd1, hl0, hl1] at this ⊢; linear_combination this

end Rank9QuadricCap

section J5AugIdealBridge

private lemma zmod_choose_eq_poly_of_lt_prime {p k : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k < p) :
    ∃ c : Fin k → ZMod p, ∀ v : ZMod p,
      ((v.val.choose k : ℕ) : ZMod p) = ∑ i : Fin k, c i * v ^ (i.val + 1) := by
  have hfac_ne : ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle : p ≤ k := (Fact.out : p.Prime).dvd_factorial.mp hdvd
    omega
  have hdesc : ∀ m : ℕ, 1 ≤ m →
      ∃ a : Fin m → ZMod p, ∀ v : ZMod p,
        (∏ j ∈ Finset.range m, (v - (j : ZMod p))) = ∑ i : Fin m, a i * v ^ (i.val + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨fun _ => 1, fun v => by simp⟩
    | succ m hm ih =>
      obtain ⟨a, ha⟩ := ih
      let a' : Fin (m + 1) → ZMod p := fun i =>
        (if h1 : 0 < i.val then a ⟨i.val - 1, by omega⟩ else 0) -
        (if h2 : i.val < m then (m : ZMod p) * a ⟨i.val, h2⟩ else 0)
      refine ⟨a', fun v => ?_⟩
      rw [Finset.prod_range_succ, ha v, mul_sub, Finset.sum_mul, Finset.sum_mul]
      have hshift : (∑ i : Fin m, a i * v ^ (i.val + 1) * v) =
          ∑ i : Fin (m + 1), (if h1 : 0 < i.val then a ⟨i.val - 1, by omega⟩ else 0) * v ^ (i.val + 1) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, pow_succ]
        ring
      have hscale : (∑ i : Fin m, a i * v ^ (i.val + 1) * (m : ZMod p)) =
          ∑ i : Fin (m + 1), (if h2 : i.val < m then (m : ZMod p) * a ⟨i.val, h2⟩ else 0) * v ^ (i.val + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]; ring
      rw [hshift, hscale, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [a', sub_mul]
  obtain ⟨a, ha⟩ := hdesc k hk1
  refine ⟨fun i => ((k.factorial : ℕ) : ZMod p)⁻¹ * a i, fun v => ?_⟩
  have hprod_all : ∀ m : ℕ, ((v.val.descFactorial m : ℕ) : ZMod p) = ∏ j ∈ Finset.range m, (v - (j : ZMod p)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      by_cases hvm : m ≤ v.val
      · rw [Nat.cast_sub hvm, ZMod.natCast_zmod_val, mul_comm]
      · have h0 : v.val - m = 0 := by omega
        have hmem : v.val ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hp0 : ∏ j ∈ Finset.range m, (v - (j : ZMod p)) = 0 :=
          Finset.prod_eq_zero hmem (by rw [ZMod.natCast_zmod_val, sub_self])
        rw [h0, Nat.cast_zero, zero_mul, hp0, zero_mul]
  have hprod := hprod_all k
  have hcf : ((v.val.choose k : ℕ) : ZMod p) * ((k.factorial : ℕ) : ZMod p) =
      ((v.val.descFactorial k : ℕ) : ZMod p) := by
    rw [mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  calc ((v.val.choose k : ℕ) : ZMod p)
      = ((k.factorial : ℕ) : ZMod p)⁻¹ * (((v.val.choose k : ℕ) : ZMod p) * ((k.factorial : ℕ) : ZMod p)) := by
          rw [← mul_assoc, mul_comm _ ((v.val.choose k : ℕ) : ZMod p), mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one]
    _ = ((k.factorial : ℕ) : ZMod p)⁻¹ * ∑ i : Fin k, a i * v ^ (i.val + 1) := by rw [hcf, hprod, ha v]
    _ = ∑ i : Fin k, (((k.factorial : ℕ) : ZMod p)⁻¹ * a i) * v ^ (i.val + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

theorem j5_block_mem_augIdeal_pow5 {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (S : ι → Fin 3 → ZMod p) (sub : Finset (Finset ι)) (w : Finset ι → ZMod p)
    (hw1 : ∑ T ∈ sub, w T = 1)
    (hmom : ∀ α : Fin 3 → ℕ, 1 ≤ (∑ r : Fin 3, α r) → (∑ r : Fin 3, α r) < 5 →
      ∑ T ∈ sub, w T * monomEval (∑ x ∈ T, S x) α = 0) :
    (1 : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) -
        ∑ T ∈ sub, w T • AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p) ∈
      (augIdeal p p 3) ^ 5 := by
  have hvan_choose : ∀ (a b c : ℕ), 1 ≤ a + b + c → a + b + c < 5 →
      ∑ T ∈ sub, w T *
        (((∑ x ∈ T, S x) 0).val.choose a * ((∑ x ∈ T, S x) 1).val.choose b *
          ((∑ x ∈ T, S x) 2).val.choose c : ZMod p) = 0 := by
    intro a b c h1 h5
    have hpoly : ∀ (k : ℕ), k < 5 →
        ∃ (f : Fin (k + 1) → ZMod p), (1 ≤ k → f 0 = 0) ∧
          ∀ v : ZMod p, ((v.val.choose k : ℕ) : ZMod p) = ∑ i : Fin (k + 1), f i * v ^ i.val := by
      intro k hk5
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨fun _ => 1, fun h => by omega, fun v => by simp⟩
      · obtain ⟨ck, hck⟩ := zmod_choose_eq_poly_of_lt_prime (p := p) (k := k) (by omega) (by omega)
        let f : Fin (k + 1) → ZMod p := fun i => if h : 0 < i.val then ck ⟨i.val - 1, by omega⟩ else 0
        refine ⟨f, fun _ => by simp [f], fun v => ?_⟩
        rw [hck v, Fin.sum_univ_succ]
        simp only [f, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    obtain ⟨fa, hfa0, hfa⟩ := hpoly a (by omega)
    obtain ⟨fb, hfb0, hfb⟩ := hpoly b (by omega)
    obtain ⟨fc, hfc0, hfc⟩ := hpoly c (by omega)
    have hterm : ∀ T ∈ sub,
        w T * ((((∑ x ∈ T, S x) 0).val.choose a : ℕ) : ZMod p) *
          ((((∑ x ∈ T, S x) 1).val.choose b : ℕ) : ZMod p) *
          ((((∑ x ∈ T, S x) 2).val.choose c : ℕ) : ZMod p) =
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ l : Fin (c + 1),
          (fa i * fb j * fc l) * (w T * monomEval (∑ x ∈ T, S x) ![i.val, j.val, l.val]) := by
      intro T _
      rw [hfa, hfb, hfc]
      have h1 : w T * (∑ i : Fin (a + 1), fa i * ((∑ x ∈ T, S x) 0) ^ i.val) =
          ∑ i : Fin (a + 1), w T * (fa i * ((∑ x ∈ T, S x) 0) ^ i.val) := Finset.mul_sum ..
      rw [h1, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (w T * (fa i * ((∑ x ∈ T, S x) 0) ^ i.val)) *
          (∑ j : Fin (b + 1), fb j * ((∑ x ∈ T, S x) 1) ^ j.val) =
          ∑ j : Fin (b + 1), (w T * (fa i * ((∑ x ∈ T, S x) 0) ^ i.val)) *
            (fb j * ((∑ x ∈ T, S x) 1) ^ j.val) := Finset.mul_sum ..
      rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [monomEval, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    calc ∑ T ∈ sub, w T *
          (((∑ x ∈ T, S x) 0).val.choose a * ((∑ x ∈ T, S x) 1).val.choose b *
            ((∑ x ∈ T, S x) 2).val.choose c : ZMod p)
        = ∑ T ∈ sub, w T * ((((∑ x ∈ T, S x) 0).val.choose a : ℕ) : ZMod p) *
            ((((∑ x ∈ T, S x) 1).val.choose b : ℕ) : ZMod p) *
            ((((∑ x ∈ T, S x) 2).val.choose c : ℕ) : ZMod p) := by
          refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T ∈ sub, ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ l : Fin (c + 1),
            (fa i * fb j * fc l) * (w T * monomEval (∑ x ∈ T, S x) ![i.val, j.val, l.val]) :=
          Finset.sum_congr rfl hterm
      _ = ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ l : Fin (c + 1),
            (fa i * fb j * fc l) * (∑ T ∈ sub, w T * monomEval (∑ x ∈ T, S x) ![i.val, j.val, l.val]) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
          have hi := i.isLt; have hj := j.isLt; have hl := l.isLt
          by_cases h0 : i.val + j.val + l.val = 0
          · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            have hl0 : l = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            subst hi0; subst hj0; subst hl0
            have hor : 1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c := by omega
            rcases hor with ha1 | hb1 | hc1
            · rw [hfa0 ha1]; simp
            · rw [hfb0 hb1]; simp
            · rw [hfc0 hc1]; simp
          · have hmom0 := hmom ![i.val, j.val, l.val] (by simp [Fin.sum_univ_three]; omega)
              (by simp [Fin.sum_univ_three]; omega)
            rw [hmom0, mul_zero]
  have hsingle_exp : ∀ v : Fin 3 → ZMod p,
      AddMonoidAlgebra.single v (1 : ZMod p) =
        ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p,
          (((v 0).val.choose a * (v 1).val.choose b * (v 2).val.choose c : ℕ) : ZMod p) •
            (augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c) := by
    intro v
    rw [single_eq_prod_one_add_augGen p p 3 v, Fin.prod_univ_three]
    have hbin : ∀ i : Fin 3,
        (1 + augGen p p 3 i) ^ (v i).val =
          ∑ k ∈ Finset.range p, (((v i).val.choose k : ℕ) : ZMod p) • augGen p p 3 i ^ k := by
      intro i
      rw [add_comm, add_pow]
      have hsub : Finset.range ((v i).val + 1) ⊆ Finset.range p := by
        intro k hk; rw [Finset.mem_range] at hk ⊢; have := ZMod.val_lt (v i); omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
      · intro k _ hk; rw [Finset.mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hbin 0, hbin 1, hbin 2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ((((v 0).val.choose a : ℕ) : ZMod p) • augGen p p 3 0 ^ a) *
        (∑ k ∈ Finset.range p, (((v 1).val.choose k : ℕ) : ZMod p) • augGen p p 3 1 ^ k) =
        ∑ b ∈ Finset.range p, ((((v 0).val.choose a : ℕ) : ZMod p) • augGen p p 3 0 ^ a) *
          ((((v 1).val.choose b : ℕ) : ZMod p) • augGen p p 3 1 ^ b) := Finset.mul_sum ..
    rw [h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm]
    push_cast; simp [mul_assoc]
  have hgen_mem : ∀ i : Fin 3, augGen p p 3 i ∈ augIdeal p p 3 := fun i =>
    Ideal.subset_span ⟨i, rfl⟩
  have hmon_mem : ∀ a b c : ℕ, 5 ≤ a + b + c →
      augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c ∈ (augIdeal p p 3) ^ 5 := by
    intro a b c h5
    have h1 : augGen p p 3 0 ^ a ∈ (augIdeal p p 3) ^ a := Ideal.pow_mem_pow (hgen_mem 0) a
    have h2 : augGen p p 3 1 ^ b ∈ (augIdeal p p 3) ^ b := Ideal.pow_mem_pow (hgen_mem 1) b
    have h3 : augGen p p 3 2 ^ c ∈ (augIdeal p p 3) ^ c := Ideal.pow_mem_pow (hgen_mem 2) c
    have hmul : augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c ∈
        (augIdeal p p 3) ^ (a + b + c) := by
      rw [pow_add, pow_add]; exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h1 h2) h3
    exact Ideal.pow_le_pow_right h5 hmul
  have hsum_eq : ∑ T ∈ sub, w T • AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p) =
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p,
        (∑ T ∈ sub, w T * ((((∑ x ∈ T, S x) 0).val.choose a * ((∑ x ∈ T, S x) 1).val.choose b *
          ((∑ x ∈ T, S x) 2).val.choose c : ℕ) : ZMod p)) •
          (augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c) := by
    simp_rw [hsingle_exp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
  rw [hsum_eq]
  have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hone : (1 : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) =
      (∑ T ∈ sub, w T * ((((∑ x ∈ T, S x) 0).val.choose 0 * ((∑ x ∈ T, S x) 1).val.choose 0 *
        ((∑ x ∈ T, S x) 2).val.choose 0 : ℕ) : ZMod p)) •
        (augGen p p 3 0 ^ 0 * augGen p p 3 1 ^ 0 * augGen p p 3 2 ^ 0) := by
    simp [hw1]
  have hneg_sum : (1 : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) -
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p,
        (∑ T ∈ sub, w T * ((((∑ x ∈ T, S x) 0).val.choose a * ((∑ x ∈ T, S x) 1).val.choose b *
          ((∑ x ∈ T, S x) 2).val.choose c : ℕ) : ZMod p)) •
          (augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c) =
      -(∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p,
        if a + b + c = 0 then (0 : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p))
        else (∑ T ∈ sub, w T * ((((∑ x ∈ T, S x) 0).val.choose a * ((∑ x ∈ T, S x) 1).val.choose b *
          ((∑ x ∈ T, S x) 2).val.choose c : ℕ) : ZMod p)) •
          (augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c)) := by
    have hsplit_0 : ∀ F : ℕ → ℕ → ℕ → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p),
        F 0 0 0 - ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p, F a b c =
        -(∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p,
          if a + b + c = 0 then 0 else F a b c) := by
      intro F
      have hsum_add : (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p, F a b c) =
          F 0 0 0 + ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, ∑ c ∈ Finset.range p,
            if a + b + c = 0 then 0 else F a b c := by
        have h1 : ∀ a b c : ℕ, F a b c = (if a + b + c = 0 then F a b c else 0) +
            (if a + b + c = 0 then 0 else F a b c) := fun a b c => by split_ifs <;> simp
        conv_lhs =>
          arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [h1 a b c]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro c _ hc; simp [hc]
            · intro h; exact absurd h0_mem h
          · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by
              exact ite_eq_right_iff.mpr fun h => by omega
          · intro h; exact absurd h0_mem h
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
            exact ite_eq_right_iff.mpr fun h => by omega
        · intro h; exact absurd h0_mem h
      rw [hsum_add]; abel
    conv_lhs => rw [hone]
    exact hsplit_0 _
  rw [hneg_sum]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => ?_
  split_ifs with h0
  · exact Submodule.zero_mem _
  · by_cases h5 : a + b + c < 5
    · have hc0 := hvan_choose a b c (by omega) h5
      have hc0' : ∑ T ∈ sub, w T * ((((∑ x ∈ T, S x) 0).val.choose a * ((∑ x ∈ T, S x) 1).val.choose b *
          ((∑ x ∈ T, S x) 2).val.choose c : ℕ) : ZMod p) = 0 := by
        simpa [Nat.cast_mul] using hc0
      rw [hc0', zero_smul]; exact Submodule.zero_mem _
    · rw [← one_mul (augGen p p 3 0 ^ a * augGen p p 3 1 ^ b * augGen p p 3 2 ^ c), ← smul_mul_assoc]
      exact Ideal.mul_mem_left _ _ (hmon_mem a b c (by omega))

end J5AugIdealBridge

end

end DavenportC53
