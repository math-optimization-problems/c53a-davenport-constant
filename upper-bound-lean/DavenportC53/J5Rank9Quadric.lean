module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import DavenportC53.J5QuadricBlock


@[expose] public section

namespace DavenportC53

open Finset BigOperators MvPolynomial

noncomputable section

section QuadricMoments

private def vec6 {p : ℕ} (a0 a1 a2 a3 a4 a5 : ZMod p) : Fin 6 → ZMod p
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

private def vec10 {p : ℕ} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ZMod p) : Fin 10 → ZMod p
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7 | ⟨8, _⟩ => a8 | ⟨9, _⟩ => a9

private lemma sum_fin10 {α : Type*} [AddCommMonoid α] (g : Fin 10 → α) :
    (∑ k : Fin 10, g k) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) := by
  rw [Fin.sum_univ_def]
  have h : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma sum_fin35 {α : Type*} [AddCommMonoid α] (g : Fin 35 → α) :
    (∑ k : Fin 35, g k) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 +
      (g 10 + (g 11 + (g 12 + (g 13 + (g 14 + (g 15 + (g 16 + (g 17 + (g 18 + (g 19 +
      (g 20 + (g 21 + (g 22 + (g 23 + (g 24 + (g 25 + (g 26 + (g 27 + (g 28 + (g 29 +
      (g 30 + (g 31 + (g 32 + (g 33 + g 34))))))))))))))))))))))))))))))))) := by
  rw [Fin.sum_univ_def]
  have h : List.finRange 35 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
       20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] := by decide
  rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma evalLe2_eq {p : ℕ} (q : Fin 10 → ZMod p) (u : Fin 3 → ZMod p) :
    evalLe2 q u =
      q 0 + q 1 * u 2 + q 2 * u 1 + q 3 * u 0 +
      q 4 * u 2 ^ 2 + q 5 * (u 1 * u 2) + q 6 * u 1 ^ 2 +
      q 7 * (u 0 * u 2) + q 8 * (u 0 * u 1) + q 9 * u 0 ^ 2 := by
  unfold evalLe2
  rw [sum_fin10]
  simp only [monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, expVec3, Finsupp.add_apply,
    Finsupp.single_apply, Fin.prod_univ_three]
  norm_num; ring

private lemma evalLe4_eq {p : ℕ} (c : Fin 35 → ZMod p) (u : Fin 3 → ZMod p) :
    evalLe4 c u =
      c 0 + c 1 * u 2 + c 2 * u 1 + c 3 * u 0 +
      c 4 * u 2 ^ 2 + c 5 * (u 1 * u 2) + c 6 * u 1 ^ 2 + c 7 * (u 0 * u 2) + c 8 * (u 0 * u 1) + c 9 * u 0 ^ 2 +
      c 10 * u 2 ^ 3 + c 11 * (u 1 * u 2 ^ 2) + c 12 * (u 1 ^ 2 * u 2) + c 13 * u 1 ^ 3 +
      c 14 * (u 0 * u 2 ^ 2) + c 15 * (u 0 * u 1 * u 2) + c 16 * (u 0 * u 1 ^ 2) +
      c 17 * (u 0 ^ 2 * u 2) + c 18 * (u 0 ^ 2 * u 1) + c 19 * u 0 ^ 3 +
      c 20 * u 2 ^ 4 + c 21 * (u 1 * u 2 ^ 3) + c 22 * (u 1 ^ 2 * u 2 ^ 2) + c 23 * (u 1 ^ 3 * u 2) + c 24 * u 1 ^ 4 +
      c 25 * (u 0 * u 2 ^ 3) + c 26 * (u 0 * u 1 * u 2 ^ 2) + c 27 * (u 0 * u 1 ^ 2 * u 2) + c 28 * (u 0 * u 1 ^ 3) +
      c 29 * (u 0 ^ 2 * u 2 ^ 2) + c 30 * (u 0 ^ 2 * u 1 * u 2) + c 31 * (u 0 ^ 2 * u 1 ^ 2) +
      c 32 * (u 0 ^ 3 * u 2) + c 33 * (u 0 ^ 3 * u 1) + c 34 * u 0 ^ 4 := by
  unfold evalLe4
  rw [sum_fin35]
  simp only [monLe4Vec, monLe4, tripleLe4, tripleLe3, tripleLe2, tripleEq3, tripleEq4,
    tripleToMonom, monomEval, expVec3, Finsupp.add_apply, Finsupp.single_apply, Fin.prod_univ_three]
  norm_num; ring

theorem exists_weight_of_rank9_ortho {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {f : ι → Fin 3 → ZMod p} {B : Finset ι} {q : Fin 10 → ZMod p}
    (hrk : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B = 9)
    (hq_ne : q ≠ 0) (hq_van : ∀ i ∈ B, evalLe2 q (f i) = 0)
    (v : Fin 10 → ZMod p) (hortho : (∑ k : Fin 10, q k * v k) = 0) :
    ∃ w : ι → ZMod p, ∀ k : Fin 10, (∑ i ∈ B, w i * monLe2Vec (f i) k) = v k := by
  classical
  let S : Submodule (ZMod p) (Fin 10 → ZMod p) :=
    Submodule.span (ZMod p) ((fun i ↦ monLe2Vec (f i)) '' (B : Set ι))
  let φ : (Fin 10 → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun u ↦ ∑ k : Fin 10, q k * u k
      map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring }
  have hS_le : S ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact hq_van i hi
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hq_ne; ext k
    have hk := LinearMap.congr_fun h0 (Pi.single k 1)
    simpa [φ, Pi.single_apply] using hk
  have hrange : LinearMap.range φ = ⊤ := by
    have hle1 : Module.finrank (ZMod p) (LinearMap.range φ) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
    have hge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.range φ) := by
      have hex : ∃ u : Fin 10 → ZMod p, φ u ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ_ne (LinearMap.ext hall)
      obtain ⟨u, hu⟩ := hex
      have hsp : Submodule.span (ZMod p) {φ u} ≤ LinearMap.range φ :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨u, rfl⟩)
      have hfr := Submodule.finrank_mono hsp
      rwa [finrank_span_singleton hu] at hfr
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  have hSeq : S = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hS_le (by change vecRank _ B = _; omega)
  have hv_mem : v ∈ S := by rw [hSeq, LinearMap.mem_ker]; exact hortho
  rw [Finsupp.mem_span_image_iff_linearCombination] at hv_mem
  rcases hv_mem with ⟨l, hl_supp, hl_eq⟩
  refine ⟨fun i ↦ l i, fun k ↦ ?_⟩
  have hlin : ∑ i ∈ B, l i • monLe2Vec (f i) = v := by
    rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi; exact hl_supp (Finset.mem_coe.mpr hi)
    · intro i _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
  have hk := congrFun hlin k
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk

theorem exists_weight_quad_moment {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {f : ι → Fin 3 → ZMod p} {B : Finset ι} {q : Fin 10 → ZMod p}
    (hrk : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B = 9)
    (hq_ne : q ≠ 0) (hq_van : ∀ i ∈ B, evalLe2 q (f i) = 0)
    (S : Fin 6 → ZMod p)
    (hortho : q 4 * S 0 + q 5 * S 1 + q 6 * S 2 + q 7 * S 3 + q 8 * S 4 + q 9 * S 5 = 0) :
    ∃ w : ι → ZMod p,
      (∑ i ∈ B, w i = 0) ∧
      (∑ i ∈ B, w i * f i 2 = 0) ∧
      (∑ i ∈ B, w i * f i 1 = 0) ∧
      (∑ i ∈ B, w i * f i 0 = 0) ∧
      (∑ i ∈ B, w i * (f i 2) ^ 2 = S 0) ∧
      (∑ i ∈ B, w i * (f i 1 * f i 2) = S 1) ∧
      (∑ i ∈ B, w i * (f i 1) ^ 2 = S 2) ∧
      (∑ i ∈ B, w i * (f i 0 * f i 2) = S 3) ∧
      (∑ i ∈ B, w i * (f i 0 * f i 1) = S 4) ∧
      (∑ i ∈ B, w i * (f i 0) ^ 2 = S 5) := by
  let v : Fin 10 → ZMod p := vec10 0 0 0 0 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5)
  have hvo : (∑ k : Fin 10, q k * v k) = 0 := by
    rw [sum_fin10]; dsimp only [v, vec10]; linear_combination hortho
  obtain ⟨w, hw⟩ := exists_weight_of_rank9_ortho hrk hq_ne hq_van v hvo
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
  have h4 := hw 4; have h5 := hw 5; have h6 := hw 6; have h7 := hw 7; have h8 := hw 8; have h9 := hw 9
  simp only [monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, v, vec10]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7
  · simpa using h8
  · simpa using h9

def quadShiftOp4 {p : ℕ} (c : Fin 35 → ZMod p) (S : Fin 6 → ZMod p) : Fin 6 → ZMod p
  | ⟨0, _⟩ => 6 * c 20 * S 0 + 3 * c 21 * S 1 + c 22 * S 2 + 3 * c 25 * S 3 + c 26 * S 4 + c 29 * S 5
  | ⟨1, _⟩ => 3 * c 21 * S 0 + 4 * c 22 * S 1 + 3 * c 23 * S 2 + 2 * c 26 * S 3 + 2 * c 27 * S 4 + c 30 * S 5
  | ⟨2, _⟩ => c 22 * S 0 + 3 * c 23 * S 1 + 6 * c 24 * S 2 + c 27 * S 3 + 3 * c 28 * S 4 + c 31 * S 5
  | ⟨3, _⟩ => 3 * c 25 * S 0 + 2 * c 26 * S 1 + c 27 * S 2 + 4 * c 29 * S 3 + 2 * c 30 * S 4 + 3 * c 32 * S 5
  | ⟨4, _⟩ => c 26 * S 0 + 2 * c 27 * S 1 + 3 * c 28 * S 2 + 2 * c 30 * S 3 + 4 * c 31 * S 4 + 3 * c 33 * S 5
  | ⟨5, _⟩ => c 29 * S 0 + c 30 * S 1 + c 31 * S 2 + 3 * c 32 * S 3 + 3 * c 33 * S 4 + 6 * c 34 * S 5

def quadShiftOp3 {p : ℕ} (c : Fin 35 → ZMod p) (S : Fin 6 → ZMod p) : Fin 3 → ZMod p
  | ⟨0, _⟩ => 3 * c 10 * S 0 + 2 * c 11 * S 1 + c 12 * S 2 + 2 * c 14 * S 3 + c 15 * S 4 + c 17 * S 5
  | ⟨1, _⟩ => c 11 * S 0 + 2 * c 12 * S 1 + 3 * c 13 * S 2 + c 15 * S 3 + 2 * c 16 * S 4 + c 18 * S 5
  | ⟨2, _⟩ => c 14 * S 0 + c 15 * S 1 + c 16 * S 2 + 2 * c 17 * S 3 + 2 * c 18 * S 4 + 3 * c 19 * S 5

private def gradX4 {p : ℕ} (c : Fin 35 → ZMod p) (u : Fin 3 → ZMod p) : ZMod p :=
  let x := u 0; let y := u 1; let z := u 2
  c 3 + c 7 * z + c 8 * y + 2 * c 9 * x +
  c 14 * z ^ 2 + c 15 * y * z + c 16 * y ^ 2 + 2 * c 17 * x * z + 2 * c 18 * x * y + 3 * c 19 * x ^ 2 +
  c 25 * z ^ 3 + c 26 * y * z ^ 2 + c 27 * y ^ 2 * z + c 28 * y ^ 3 +
  2 * c 29 * x * z ^ 2 + 2 * c 30 * x * y * z + 2 * c 31 * x * y ^ 2 +
  3 * c 32 * x ^ 2 * z + 3 * c 33 * x ^ 2 * y + 4 * c 34 * x ^ 3

private def gradY4 {p : ℕ} (c : Fin 35 → ZMod p) (u : Fin 3 → ZMod p) : ZMod p :=
  let x := u 0; let y := u 1; let z := u 2
  c 2 + c 5 * z + 2 * c 6 * y + c 8 * x +
  c 11 * z ^ 2 + 2 * c 12 * y * z + 3 * c 13 * y ^ 2 + c 15 * x * z + 2 * c 16 * x * y + c 18 * x ^ 2 +
  c 21 * z ^ 3 + 2 * c 22 * y * z ^ 2 + 3 * c 23 * y ^ 2 * z + 4 * c 24 * y ^ 3 +
  c 26 * x * z ^ 2 + 2 * c 27 * x * y * z + 3 * c 28 * x * y ^ 2 +
  c 30 * x ^ 2 * z + 2 * c 31 * x ^ 2 * y + c 33 * x ^ 3

private def gradZ4 {p : ℕ} (c : Fin 35 → ZMod p) (u : Fin 3 → ZMod p) : ZMod p :=
  let x := u 0; let y := u 1; let z := u 2
  c 1 + 2 * c 4 * z + c 5 * y + c 7 * x +
  3 * c 10 * z ^ 2 + 2 * c 11 * y * z + c 12 * y ^ 2 + 2 * c 14 * x * z + c 15 * x * y + c 17 * x ^ 2 +
  4 * c 20 * z ^ 3 + 3 * c 21 * y * z ^ 2 + 2 * c 22 * y ^ 2 * z + c 23 * y ^ 3 +
  3 * c 25 * x * z ^ 2 + 2 * c 26 * x * y * z + c 27 * x * y ^ 2 +
  2 * c 29 * x ^ 2 * z + c 30 * x ^ 2 * y + c 32 * x ^ 3

private def evalLe4_shift_deg2_vec {p : ℕ} (c : Fin 35 → ZMod p) (b : Fin 3 → ZMod p) : Fin 10 → ZMod p :=
  let bx := b 0; let by_ := b 1; let bz := b 2
  let Sb : Fin 6 → ZMod p := vec6 (bz ^ 2) (by_ * bz) (by_ ^ 2) (bx * bz) (bx * by_) (bx ^ 2)
  let c0 : ZMod p :=
    c 4 * bz ^ 2 + c 5 * by_ * bz + c 6 * by_ ^ 2 + c 7 * bx * bz + c 8 * bx * by_ + c 9 * bx ^ 2 +
    c 10 * bz ^ 3 + c 11 * by_ * bz ^ 2 + c 12 * by_ ^ 2 * bz + c 13 * by_ ^ 3 +
    c 14 * bx * bz ^ 2 + c 15 * bx * by_ * bz + c 16 * bx * by_ ^ 2 +
    c 17 * bx ^ 2 * bz + c 18 * bx ^ 2 * by_ + c 19 * bx ^ 3 +
    c 20 * bz ^ 4 + c 21 * by_ * bz ^ 3 + c 22 * by_ ^ 2 * bz ^ 2 + c 23 * by_ ^ 3 * bz + c 24 * by_ ^ 4 +
    c 25 * bx * bz ^ 3 + c 26 * bx * by_ * bz ^ 2 + c 27 * bx * by_ ^ 2 * bz + c 28 * bx * by_ ^ 3 +
    c 29 * bx ^ 2 * bz ^ 2 + c 30 * bx ^ 2 * by_ * bz + c 31 * bx ^ 2 * by_ ^ 2 +
    c 32 * bx ^ 3 * bz + c 33 * bx ^ 3 * by_ + c 34 * bx ^ 4
  let c1 : ZMod p := quadShiftOp3 c Sb 0 +
    (4 * c 20 * bz ^ 3 + 3 * c 21 * by_ * bz ^ 2 + 2 * c 22 * by_ ^ 2 * bz + c 23 * by_ ^ 3 +
     3 * c 25 * bx * bz ^ 2 + 2 * c 26 * bx * by_ * bz + c 27 * bx * by_ ^ 2 +
     2 * c 29 * bx ^ 2 * bz + c 30 * bx ^ 2 * by_ + c 32 * bx ^ 3)
  let c2 : ZMod p := quadShiftOp3 c Sb 1 +
    (c 21 * bz ^ 3 + 2 * c 22 * by_ * bz ^ 2 + 3 * c 23 * by_ ^ 2 * bz + 4 * c 24 * by_ ^ 3 +
     c 26 * bx * bz ^ 2 + 2 * c 27 * bx * by_ * bz + 3 * c 28 * bx * by_ ^ 2 +
     c 30 * bx ^ 2 * bz + 2 * c 31 * bx ^ 2 * by_ + c 33 * bx ^ 3)
  let c3 : ZMod p := quadShiftOp3 c Sb 2 +
    (c 25 * bz ^ 3 + c 26 * by_ * bz ^ 2 + c 27 * by_ ^ 2 * bz + c 28 * by_ ^ 3 +
     2 * c 29 * bx * bz ^ 2 + 2 * c 30 * bx * by_ * bz + 2 * c 31 * bx * by_ ^ 2 +
     3 * c 32 * bx ^ 2 * bz + 3 * c 33 * bx ^ 2 * by_ + 4 * c 34 * bx ^ 3)
  vec10 c0 c1 c2 c3
    (quadShiftOp4 c Sb 0) (quadShiftOp4 c Sb 1) (quadShiftOp4 c Sb 2)
    (quadShiftOp4 c Sb 3) (quadShiftOp4 c Sb 4) (quadShiftOp4 c Sb 5)

private lemma evalLe4_add_split {p : ℕ} (c : Fin 35 → ZMod p) (a b : Fin 3 → ZMod p) :
    evalLe4 c (a + b) =
      evalLe4 c a + b 0 * gradX4 c a + b 1 * gradY4 c a + b 2 * gradZ4 c a +
        evalLe2 (evalLe4_shift_deg2_vec c b) a := by
  rw [evalLe4_eq, evalLe4_eq, evalLe2_eq]
  dsimp only [evalLe4_shift_deg2_vec, quadShiftOp4, quadShiftOp3, gradX4, gradY4, gradZ4, vec6, vec10,
    Pi.add_apply]
  ring

theorem quadShift_proportional_of_vanish_sum {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {f : ι → Fin 3 → ZMod p} {B₁ B₂ : Finset ι} {q : Fin 10 → ZMod p}
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (hq_ne : q ≠ 0)
    (hq_van₁ : ∀ i ∈ B₁, evalLe2 q (f i) = 0)
    (hq_van₂ : ∀ j ∈ B₂, evalLe2 q (f j) = 0)
    {c : Fin 35 → ZMod p}
    (hvan : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0)
    (S : Fin 6 → ZMod p)
    (hortho : q 4 * S 0 + q 5 * S 1 + q 6 * S 2 + q 7 * S 3 + q 8 * S 4 + q 9 * S 5 = 0) :
    ∃ lam : ZMod p,
      (quadShiftOp4 c S 0 = lam * q 4 ∧
       quadShiftOp4 c S 1 = lam * q 5 ∧
       quadShiftOp4 c S 2 = lam * q 6 ∧
       quadShiftOp4 c S 3 = lam * q 7 ∧
       quadShiftOp4 c S 4 = lam * q 8 ∧
       quadShiftOp4 c S 5 = lam * q 9) ∧
      ((c 20 = 0 ∧ c 21 = 0 ∧ c 22 = 0 ∧ c 23 = 0 ∧ c 25 = 0 ∧
        c 26 = 0 ∧ c 27 = 0 ∧ c 29 = 0 ∧ c 30 = 0 ∧ c 32 = 0) →
        quadShiftOp3 c S 0 = lam * q 1) ∧
      ((∀ k : Fin 15, c ⟨k.val + 20, by omega⟩ = 0) →
        quadShiftOp3 c S 0 = lam * q 1 ∧
        quadShiftOp3 c S 1 = lam * q 2 ∧
        quadShiftOp3 c S 2 = lam * q 3) := by
  classical
  obtain ⟨w, hw0, hwz, hwy, hwx, hS0, hS1, hS2, hS3, hS4, hS5⟩ :=
    exists_weight_quad_moment hrk₂ hq_ne hq_van₂ S hortho
  let K : Fin 10 → ZMod p := fun k ↦ ∑ j ∈ B₂, w j * evalLe4_shift_deg2_vec c (f j) k
  have hK_van : ∀ i ∈ B₁, evalLe2 K (f i) = 0 := by
    intro i hi
    have hswap : evalLe2 K (f i) = ∑ j ∈ B₂, w j * evalLe2 (evalLe4_shift_deg2_vec c (f j)) (f i) := by
      simp only [evalLe2, K, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    have h0sum : (∑ j ∈ B₂, w j * evalLe4 c (f i + f j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hvan i hi j hj, mul_zero]
    have hexpand : (∑ j ∈ B₂, w j * evalLe4 c (f i + f j)) =
        (∑ j ∈ B₂, w j) * evalLe4 c (f i) +
        (∑ j ∈ B₂, w j * f j 0) * gradX4 c (f i) +
        (∑ j ∈ B₂, w j * f j 1) * gradY4 c (f i) +
        (∑ j ∈ B₂, w j * f j 2) * gradZ4 c (f i) +
        ∑ j ∈ B₂, w j * evalLe2 (evalLe4_shift_deg2_vec c (f j)) (f i) := by
      simp only [evalLe4_add_split, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand, hw0, hwx, hwy, hwz] at h0sum
    simpa using h0sum
  have hdim₁ := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B₁
  have hker₁_dim : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁)) = 1 := by
    omega
  have hq_ker : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
    rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hq_van₁ i hi
  have hker_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) = Submodule.span (ZMod p) {q} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker))
      (by rw [finrank_span_singleton hq_ne, hker₁_dim])).symm
  have hK_ker : K ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
    rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hK_van i hi
  rw [hker_eq, Submodule.mem_span_singleton] at hK_ker
  rcases hK_ker with ⟨lam, hlam⟩
  have hK_eq : ∀ k : Fin 10, K k = lam * q k := fun k ↦ by
    have hk := congrFun hlam k; simpa [Pi.smul_apply, smul_eq_mul] using hk.symm
  have hlin6 : ∀ (a0 a1 a2 a3 a4 a5 : ZMod p),
      (∑ j ∈ B₂, w j * (a0 * (f j 2) ^ 2 + a1 * (f j 1 * f j 2) + a2 * (f j 1) ^ 2 +
        a3 * (f j 0 * f j 2) + a4 * (f j 0 * f j 1) + a5 * (f j 0) ^ 2)) =
      a0 * S 0 + a1 * S 1 + a2 * S 2 + a3 * S 3 + a4 * S 4 + a5 * S 5 := by
    intro a0 a1 a2 a3 a4 a5
    have hsplit : (∑ j ∈ B₂, w j * (a0 * (f j 2) ^ 2 + a1 * (f j 1 * f j 2) + a2 * (f j 1) ^ 2 +
        a3 * (f j 0 * f j 2) + a4 * (f j 0 * f j 1) + a5 * (f j 0) ^ 2)) =
      a0 * (∑ j ∈ B₂, w j * (f j 2) ^ 2) + a1 * (∑ j ∈ B₂, w j * (f j 1 * f j 2)) +
      a2 * (∑ j ∈ B₂, w j * (f j 1) ^ 2) + a3 * (∑ j ∈ B₂, w j * (f j 0 * f j 2)) +
      a4 * (∑ j ∈ B₂, w j * (f j 0 * f j 1)) + a5 * (∑ j ∈ B₂, w j * (f j 0) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hS0, hS1, hS2, hS3, hS4, hS5]
  refine ⟨lam, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h := hK_eq 4
    have hl : K 4 = quadShiftOp4 c S 0 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (6 * c 20) (3 * c 21) (c 22) (3 * c 25) (c 26) (c 29)
    rw [← hl, h]
  · have h := hK_eq 5
    have hl : K 5 = quadShiftOp4 c S 1 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (3 * c 21) (4 * c 22) (3 * c 23) (2 * c 26) (2 * c 27) (c 30)
    rw [← hl, h]
  · have h := hK_eq 6
    have hl : K 6 = quadShiftOp4 c S 2 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (c 22) (3 * c 23) (6 * c 24) (c 27) (3 * c 28) (c 31)
    rw [← hl, h]
  · have h := hK_eq 7
    have hl : K 7 = quadShiftOp4 c S 3 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (3 * c 25) (2 * c 26) (c 27) (4 * c 29) (2 * c 30) (3 * c 32)
    rw [← hl, h]
  · have h := hK_eq 8
    have hl : K 8 = quadShiftOp4 c S 4 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (c 26) (2 * c 27) (3 * c 28) (2 * c 30) (4 * c 31) (3 * c 33)
    rw [← hl, h]
  · have h := hK_eq 9
    have hl : K 9 = quadShiftOp4 c S 5 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (c 29) (c 30) (c 31) (3 * c 32) (3 * c 33) (6 * c 34)
    rw [← hl, h]
  · rintro ⟨h20, h21, h22, h23, h25, h26, h27, h29, h30, h32⟩
    have h := hK_eq 1
    have hl : K 1 = quadShiftOp3 c S 0 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h20, h21, h22, h23, h25, h26, h27, h29,
        h30, h32, mul_assoc] using
        hlin6 (3 * c 10) (2 * c 11) (c 12) (2 * c 14) (c 15) (c 17)
    rw [← hl, h]
  · intro hall4
    have h20 : c 20 = 0 := hall4 ⟨0, by omega⟩
    have h21 : c 21 = 0 := hall4 ⟨1, by omega⟩
    have h22 : c 22 = 0 := hall4 ⟨2, by omega⟩
    have h23 : c 23 = 0 := hall4 ⟨3, by omega⟩
    have h24 : c 24 = 0 := hall4 ⟨4, by omega⟩
    have h25 : c 25 = 0 := hall4 ⟨5, by omega⟩
    have h26 : c 26 = 0 := hall4 ⟨6, by omega⟩
    have h27 : c 27 = 0 := hall4 ⟨7, by omega⟩
    have h28 : c 28 = 0 := hall4 ⟨8, by omega⟩
    have h29 : c 29 = 0 := hall4 ⟨9, by omega⟩
    have h30 : c 30 = 0 := hall4 ⟨10, by omega⟩
    have h31 : c 31 = 0 := hall4 ⟨11, by omega⟩
    have h32 : c 32 = 0 := hall4 ⟨12, by omega⟩
    have h33 : c 33 = 0 := hall4 ⟨13, by omega⟩
    have h34 : c 34 = 0 := hall4 ⟨14, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := hK_eq 1
      have hl : K 1 = quadShiftOp3 c S 0 := by
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h20, h21, h22, h23, h25, h26, h27, h29,
          h30, h32, mul_assoc] using
          hlin6 (3 * c 10) (2 * c 11) (c 12) (2 * c 14) (c 15) (c 17)
      rw [← hl, h]
    · have h := hK_eq 2
      have hl : K 2 = quadShiftOp3 c S 1 := by
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h21, h22, h23, h24, h26, h27, h28, h30,
          h31, h33, mul_assoc] using
          hlin6 (c 11) (2 * c 12) (3 * c 13) (c 15) (2 * c 16) (c 18)
      rw [← hl, h]
    · have h := hK_eq 3
      have hl : K 3 = quadShiftOp3 c S 2 := by
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h25, h26, h27, h28, h29, h30, h31, h32,
          h33, h34, mul_assoc] using
          hlin6 (c 14) (c 15) (c 16) (2 * c 17) (2 * c 18) (3 * c 19)
      rw [← hl, h]

end QuadricMoments

section Rank3AndRank2NonCyl

private lemma small_nat_ne_zero {p k : ℕ} (_hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem degLe2_vanish_sum_eq_zero {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [Fact p.Prime] {f : ι → Fin 3 → ZMod p} {B₁ B₂ : Finset ι} {q : Fin 10 → ZMod p}
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (hq0 : q 0 = 1) (hq5 : q 5 = 0) (hq7 : q 7 = 0) (hq8 : q 8 = 0)
    (hq_quad : q 4 ≠ 0 ∨ q 6 ≠ 0 ∨ q 9 ≠ 0)
    (hq_van₁ : ∀ i ∈ B₁, evalLe2 q (f i) = 0)
    (hq_van₂ : ∀ j ∈ B₂, evalLe2 q (f j) = 0)
    {c : Fin 35 → ZMod p}
    (hdeg2 : ∀ k : Fin 35, 10 ≤ k.val → c k = 0)
    (hvan : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0) :
    c 0 = 0 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 2) hp (by omega) (by omega)
  have hq_ne : q ≠ 0 := fun h ↦ by have := congrFun h 0; rw [hq0] at this; exact one_ne_zero this
  have hdim₁ := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B₁
  have hker₁_dim : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁)) = 1 := by omega
  have hq_ker : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
    rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hq_van₁ i hi
  have hker_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) = Submodule.span (ZMod p) {q} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker))
      (by rw [finrank_span_singleton hq_ne, hker₁_dim])).symm
  have hshift_j : ∀ j ∈ B₂, ∃ mu : ZMod p,
      c 0 + c 1 * f j 2 + c 2 * f j 1 + c 3 * f j 0 +
        c 4 * (f j 2) ^ 2 + c 5 * (f j 1 * f j 2) + c 6 * (f j 1) ^ 2 +
        c 7 * (f j 0 * f j 2) + c 8 * (f j 0 * f j 1) + c 9 * (f j 0) ^ 2 = mu * q 0 ∧
      c 1 + 2 * c 4 * f j 2 + c 5 * f j 1 + c 7 * f j 0 = mu * q 1 ∧
      c 2 + c 5 * f j 2 + 2 * c 6 * f j 1 + c 8 * f j 0 = mu * q 2 ∧
      c 3 + c 7 * f j 2 + c 8 * f j 1 + 2 * c 9 * f j 0 = mu * q 3 ∧
      c 4 = mu * q 4 ∧ c 5 = mu * q 5 ∧ c 6 = mu * q 6 ∧
      c 7 = mu * q 7 ∧ c 8 = mu * q 8 ∧ c 9 = mu * q 9 := by
    intro j hj
    let Pj : Fin 10 → ZMod p :=
      vec10
        (c 0 + c 1 * f j 2 + c 2 * f j 1 + c 3 * f j 0 +
          c 4 * (f j 2) ^ 2 + c 5 * (f j 1 * f j 2) + c 6 * (f j 1) ^ 2 +
          c 7 * (f j 0 * f j 2) + c 8 * (f j 0 * f j 1) + c 9 * (f j 0) ^ 2)
        (c 1 + 2 * c 4 * f j 2 + c 5 * f j 1 + c 7 * f j 0)
        (c 2 + c 5 * f j 2 + 2 * c 6 * f j 1 + c 8 * f j 0)
        (c 3 + c 7 * f j 2 + c 8 * f j 1 + 2 * c 9 * f j 0)
        (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
    have hPj_van : ∀ i ∈ B₁, evalLe2 Pj (f i) = 0 := by
      intro i hi
      have h0 := hvan i hi j hj
      have hEq : evalLe2 Pj (f i) = evalLe4 c (f i + f j) := by
        rw [evalLe2_eq, evalLe4_eq]
        have hcz : ∀ k : Fin 35, 10 ≤ k.val → c k = 0 := hdeg2
        dsimp only [Pj, vec10, Pi.add_apply]
        simp only [hcz 10 (by decide), hcz 11 (by decide), hcz 12 (by decide), hcz 13 (by decide),
          hcz 14 (by decide), hcz 15 (by decide), hcz 16 (by decide), hcz 17 (by decide),
          hcz 18 (by decide), hcz 19 (by decide), hcz 20 (by decide), hcz 21 (by decide),
          hcz 22 (by decide), hcz 23 (by decide), hcz 24 (by decide), hcz 25 (by decide),
          hcz 26 (by decide), hcz 27 (by decide), hcz 28 (by decide), hcz 29 (by decide),
          hcz 30 (by decide), hcz 31 (by decide), hcz 32 (by decide), hcz 33 (by decide),
          hcz 34 (by decide)]
        ring
      rw [hEq, h0]
    have hPj_ker : Pj ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hPj_van i hi
    rw [hker_eq, Submodule.mem_span_singleton] at hPj_ker
    rcases hPj_ker with ⟨mu, hmu⟩
    refine ⟨mu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrFun hmu 0; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 1; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 2; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 3; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 4; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 5; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 6; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 7; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 8; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 9; simpa [Pj, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
  have hB₂_ne : B₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 0 := by
      rw [hemp]; simp [vecRank]
    omega
  obtain ⟨j₀, hj₀⟩ := hB₂_ne
  obtain ⟨mu₀, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ := hshift_j j₀ hj₀
  have hall_mu : ∀ j ∈ B₂,
      c 0 + c 1 * f j 2 + c 2 * f j 1 + c 3 * f j 0 +
        c 4 * (f j 2) ^ 2 + c 5 * (f j 1 * f j 2) + c 6 * (f j 1) ^ 2 +
        c 7 * (f j 0 * f j 2) + c 8 * (f j 0 * f j 1) + c 9 * (f j 0) ^ 2 = mu₀ * q 0 ∧
      c 1 + 2 * c 4 * f j 2 + c 5 * f j 1 + c 7 * f j 0 = mu₀ * q 1 ∧
      c 2 + c 5 * f j 2 + 2 * c 6 * f j 1 + c 8 * f j 0 = mu₀ * q 2 ∧
      c 3 + c 7 * f j 2 + c 8 * f j 1 + 2 * c 9 * f j 0 = mu₀ * q 3 := by
    intro j hj
    obtain ⟨mu, h0, h1, h2', h3, h4, _, h6, _, _, h9⟩ := hshift_j j hj
    have hmu_eq : mu = mu₀ := by
      rcases hq_quad with hq4 | hq6 | hq9
      · exact mul_right_cancel₀ hq4 (h4.symm.trans hm4)
      · exact mul_right_cancel₀ hq6 (h6.symm.trans hm6)
      · exact mul_right_cancel₀ hq9 (h9.symm.trans hm9)
    rw [hmu_eq] at h0 h1 h2' h3
    exact ⟨h0, h1, h2', h3⟩
  have hmu0 : mu₀ = 0 := by
    by_contra hne
    have hdim₂ := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B₂
    have hker₂_dim : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂)) = 1 := by omega
    have hq_ker₂ : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) := by
      rw [LinearMap.mem_ker]; ext ⟨j, hj⟩; simpa [evalOn, evalLe2] using hq_van₂ j hj
    have hker₂_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) = Submodule.span (ZMod p) {q} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker₂))
        (by rw [finrank_span_singleton hq_ne, hker₂_dim])).symm
    have hc5 : c 5 = 0 := by rw [hm5, hq5, mul_zero]
    have hc7 : c 7 = 0 := by rw [hm7, hq7, mul_zero]
    have hc8 : c 8 = 0 := by rw [hm8, hq8, mul_zero]
    rcases hq_quad with hq4 | hq6 | hq9
    ·
      let L : Fin 10 → ZMod p := vec10 (c 1 - mu₀ * q 1) (2 * c 4) 0 0 0 0 0 0 0 0
      have hL_ker : L ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) := by
        rw [LinearMap.mem_ker]; ext ⟨j, hj⟩
        have h1 := (hall_mu j hj).2.1
        rw [hc5, hc7] at h1
        change evalLe2 L (f j) = 0
        rw [evalLe2_eq]; dsimp only [L, vec10]
        linear_combination h1
      rw [hker₂_eq, Submodule.mem_span_singleton] at hL_ker
      rcases hL_ker with ⟨t, ht⟩
      have ht4 := congrFun ht 4
      have ht1 := congrFun ht 1
      simp only [L, vec10, Pi.smul_apply, smul_eq_mul] at ht4 ht1
      have ht0 : t = 0 := (mul_eq_zero.mp ht4).resolve_right hq4
      rw [ht0, zero_mul] at ht1
      have hc4_ne : 2 * c 4 ≠ 0 := mul_ne_zero h2 (by rw [hm4]; exact mul_ne_zero hne hq4)
      exact hc4_ne ht1.symm
    · let L : Fin 10 → ZMod p := vec10 (c 2 - mu₀ * q 2) 0 (2 * c 6) 0 0 0 0 0 0 0
      have hL_ker : L ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) := by
        rw [LinearMap.mem_ker]; ext ⟨j, hj⟩
        have h2' := (hall_mu j hj).2.2.1
        rw [hc5, hc8] at h2'
        change evalLe2 L (f j) = 0
        rw [evalLe2_eq]; dsimp only [L, vec10]
        linear_combination h2'
      rw [hker₂_eq, Submodule.mem_span_singleton] at hL_ker
      rcases hL_ker with ⟨t, ht⟩
      have ht6 := congrFun ht 6
      have ht2 := congrFun ht 2
      simp only [L, vec10, Pi.smul_apply, smul_eq_mul] at ht6 ht2
      have ht0 : t = 0 := (mul_eq_zero.mp ht6).resolve_right hq6
      rw [ht0, zero_mul] at ht2
      have hc6_ne : 2 * c 6 ≠ 0 := mul_ne_zero h2 (by rw [hm6]; exact mul_ne_zero hne hq6)
      exact hc6_ne ht2.symm
    · let L : Fin 10 → ZMod p := vec10 (c 3 - mu₀ * q 3) 0 0 (2 * c 9) 0 0 0 0 0 0
      have hL_ker : L ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) := by
        rw [LinearMap.mem_ker]; ext ⟨j, hj⟩
        have h3 := (hall_mu j hj).2.2.2
        rw [hc7, hc8] at h3
        change evalLe2 L (f j) = 0
        rw [evalLe2_eq]; dsimp only [L, vec10]
        linear_combination h3
      rw [hker₂_eq, Submodule.mem_span_singleton] at hL_ker
      rcases hL_ker with ⟨t, ht⟩
      have ht9 := congrFun ht 9
      have ht3 := congrFun ht 3
      simp only [L, vec10, Pi.smul_apply, smul_eq_mul] at ht9 ht3
      have ht0 : t = 0 := (mul_eq_zero.mp ht9).resolve_right hq9
      rw [ht0, zero_mul] at ht3
      have hc9_ne : 2 * c 9 ≠ 0 := mul_ne_zero h2 (by rw [hm9]; exact mul_ne_zero hne hq9)
      exact hc9_ne ht3.symm
  rw [hmu0, zero_mul] at hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  simp only [hm4, hm5, hm6, hm7, hm8, hm9, mul_zero, zero_mul, add_zero] at hm0 hm1 hm2 hm3
  simp only [hm1, hm2, hm3, zero_mul, add_zero] at hm0
  simpa using hm0

theorem j5_vanish_const_rank3 {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [Fact p.Prime] {f : ι → Fin 3 → ZMod p} {B₁ B₂ : Finset ι} {q : Fin 10 → ZMod p}
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (hq0 : q 0 = 1) (hq5 : q 5 = 0) (hq7 : q 7 = 0) (hq8 : q 8 = 0)
    (hq4 : q 4 ≠ 0) (hq6 : q 6 ≠ 0) (hq9 : q 9 ≠ 0)
    (hq_van₁ : ∀ i ∈ B₁, evalLe2 q (f i) = 0)
    (hq_van₂ : ∀ j ∈ B₂, evalLe2 q (f j) = 0)
    {c : Fin 35 → ZMod p}
    (hvan : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0) :
    c 0 = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 2) hp (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 3) hp (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 4) hp (by omega) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hq_ne : q ≠ 0 := fun h ↦ by have := congrFun h 0; rw [hq0] at this; exact one_ne_zero this
  obtain ⟨l_yz, ⟨hyz0, hyz1, hyz2, hyz3, hyz4, hyz5⟩, _, hyz_3⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 1 0 0 0 0) (by dsimp [vec6]; simp [hq5])
  obtain ⟨l_xz, ⟨hxz0, hxz1, hxz2, hxz3, hxz4, hxz5⟩, _, hxz_3⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 0 0 1 0 0) (by dsimp [vec6]; simp [hq7])
  obtain ⟨l_xy, ⟨hxy0, hxy1, hxy2, hxy3, hxy4, hxy5⟩, _, hxy_3⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 0 0 0 1 0) (by dsimp [vec6]; simp [hq8])
  obtain ⟨l_zy, ⟨hzy0, hzy1, hzy2, hzy3, hzy4, hzy5⟩, _, hzy_3⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 (q 6) 0 (-q 4) 0 0 0) (by dsimp [vec6]; simp [hq5, hq7, hq8]; ring)
  obtain ⟨l_zx, ⟨hzx0, hzx1, hzx2, hzx3, hzx4, hzx5⟩, _, hzx_3⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 (q 9) 0 0 0 0 (-q 4)) (by dsimp [vec6]; simp [hq5, hq7, hq8]; ring)
  simp only [quadShiftOp4, vec6, hq5, hq7, hq8, mul_zero, mul_one, add_zero, zero_add]
    at hyz0 hyz1 hyz2 hyz3 hyz4 hyz5 hxz0 hxz1 hxz2 hxz3 hxz4 hxz5 hxy0 hxy1 hxy2 hxy3 hxy4 hxy5
       hzy0 hzy1 hzy2 hzy3 hzy4 hzy5 hzx0 hzx1 hzx2 hzx3 hzx4 hzx5
  have hc22 : c 22 = 0 := (mul_eq_zero.mp hyz1).resolve_left h4
  have hc26 : c 26 = 0 := (mul_eq_zero.mp hyz3).resolve_left h2
  have hc27 : c 27 = 0 := (mul_eq_zero.mp hyz4).resolve_left h2
  have hc29 : c 29 = 0 := (mul_eq_zero.mp hxz3).resolve_left h4
  have hc30 : c 30 = 0 := (mul_eq_zero.mp hxz4).resolve_left h2
  have hc31 : c 31 = 0 := (mul_eq_zero.mp hxy4).resolve_left h4
  rw [hc30] at hyz5; have hl_yz : l_yz = 0 := (mul_eq_zero.mp hyz5.symm).resolve_right hq9
  rw [hc27] at hxz2; have hl_xz : l_xz = 0 := (mul_eq_zero.mp hxz2.symm).resolve_right hq6
  rw [hc26] at hxy0; have hl_xy : l_xy = 0 := (mul_eq_zero.mp hxy0.symm).resolve_right hq4
  rw [hl_yz, zero_mul] at hyz0 hyz2
  rw [hl_xz, zero_mul] at hxz0 hxz5
  rw [hl_xy, zero_mul] at hxy2 hxy5
  have hc21 : c 21 = 0 := (mul_eq_zero.mp hyz0).resolve_left h3
  have hc23 : c 23 = 0 := (mul_eq_zero.mp hyz2).resolve_left h3
  have hc25 : c 25 = 0 := (mul_eq_zero.mp hxz0).resolve_left h3
  have hc32 : c 32 = 0 := (mul_eq_zero.mp hxz5).resolve_left h3
  have hc28 : c 28 = 0 := (mul_eq_zero.mp hxy2).resolve_left h3
  have hc33 : c 33 = 0 := (mul_eq_zero.mp hxy5).resolve_left h3
  rw [hc29, hc31, zero_mul, zero_mul, add_zero] at hzy5
  have hl_zy : l_zy = 0 := (mul_eq_zero.mp hzy5.symm).resolve_right hq9
  rw [hc22, hc31, zero_mul, zero_mul, add_zero] at hzx2
  have hl_zx : l_zx = 0 := (mul_eq_zero.mp hzx2.symm).resolve_right hq6
  simp only [hl_zy, zero_mul, hc22, add_zero, zero_add] at hzy0 hzy2
  simp only [hl_zx, zero_mul, hc29, zero_add] at hzx5
  have hc20 : c 20 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hzy0).resolve_right hq6)).resolve_left h6
  have hc24 : c 24 = 0 := by
    have hneg : 6 * c 24 * -q 4 = 0 := hzy2
    have hne : -q 4 ≠ 0 := neg_ne_zero.mpr hq4
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hneg).resolve_right hne)).resolve_left h6
  have hc34 : c 34 = 0 := by
    have hneg : 6 * c 34 * -q 4 = 0 := hzx5
    have hne : -q 4 ≠ 0 := neg_ne_zero.mpr hq4
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hneg).resolve_right hne)).resolve_left h6
  have hall4 : ∀ k : Fin 15, c ⟨k.val + 20, by omega⟩ = 0 := by
    intro k; fin_cases k <;> assumption
  obtain ⟨h3_yz0, h3_yz1, h3_yz2⟩ := hyz_3 hall4
  obtain ⟨h3_xz0, h3_xz1, h3_xz2⟩ := hxz_3 hall4
  obtain ⟨h3_xy0, h3_xy1, h3_xy2⟩ := hxy_3 hall4
  obtain ⟨h3_zy0, h3_zy1, h3_zy2⟩ := hzy_3 hall4
  obtain ⟨h3_zx0, h3_zx1, h3_zx2⟩ := hzx_3 hall4
  simp only [quadShiftOp3, vec6, hl_yz, hl_xz, hl_xy, hl_zy, hl_zx, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    at h3_yz0 h3_yz1 h3_yz2 h3_xz0 h3_xz1 h3_xz2 h3_xy0 h3_xy1 h3_xy2
       h3_zy0 h3_zy1 h3_zy2 h3_zx0 h3_zx1 h3_zx2
  have hc11 : c 11 = 0 := (mul_eq_zero.mp h3_yz0).resolve_left h2
  have hc12 : c 12 = 0 := (mul_eq_zero.mp h3_yz1).resolve_left h2
  have hc15 : c 15 = 0 := h3_yz2
  have hc14 : c 14 = 0 := (mul_eq_zero.mp h3_xz0).resolve_left h2
  have hc17 : c 17 = 0 := (mul_eq_zero.mp h3_xz2).resolve_left h2
  have hc16 : c 16 = 0 := (mul_eq_zero.mp h3_xy1).resolve_left h2
  have hc18 : c 18 = 0 := (mul_eq_zero.mp h3_xy2).resolve_left h2
  rw [hc12, zero_mul, add_zero] at h3_zy0
  rw [hc11, zero_mul, zero_add] at h3_zy1
  rw [hc14, zero_mul, zero_add] at h3_zx2
  have hc10 : c 10 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h3_zy0).resolve_right hq6)).resolve_left h3
  have hc13 : c 13 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h3_zy1).resolve_right (neg_ne_zero.mpr hq4))).resolve_left h3
  have hc19 : c 19 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h3_zx2).resolve_right (neg_ne_zero.mpr hq4))).resolve_left h3
  have hdeg2 : ∀ k : Fin 35, 10 ≤ k.val → c k = 0 := by
    intro k hk
    have : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by
      fin_cases k <;> simp at hk ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> assumption
  exact degLe2_vanish_sum_eq_zero hp hp5 hrk₁ hrk₂ hq0 hq5 hq7 hq8 (Or.inl hq4) hq_van₁ hq_van₂ hdeg2 hvan

theorem j5_vanish_const_rank1 {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [Fact p.Prime] {f : ι → Fin 3 → ZMod p} {B₁ B₂ : Finset ι} {q : Fin 10 → ZMod p}
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (hq0 : q 0 = 1) (hq1 : q 1 = 0) (hq2 : q 2 ≠ 0)
    (hq4 : q 4 = 0) (hq5 : q 5 = 0) (hq6 : q 6 = 0) (hq7 : q 7 = 0) (hq8 : q 8 = 0) (hq9 : q 9 ≠ 0)
    (hq_van₁ : ∀ i ∈ B₁, evalLe2 q (f i) = 0)
    (hq_van₂ : ∀ j ∈ B₂, evalLe2 q (f j) = 0)
    {c : Fin 35 → ZMod p}
    (hvan : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0) :
    c 0 = 0 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 2) hp (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 3) hp (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 4) hp (by omega) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hq_ne : q ≠ 0 := fun h ↦ by have := congrFun h 0; rw [hq0] at this; exact one_ne_zero this
  obtain ⟨l_zz, ⟨hzz0, hzz1, hzz2, hzz3, hzz4, hzz5⟩, _, _⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 1 0 0 0 0 0) (by dsimp [vec6]; simp [hq4])
  obtain ⟨l_yz, ⟨hyz0, hyz1, hyz2, hyz3, hyz4, hyz5⟩, _, _⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 1 0 0 0 0) (by dsimp [vec6]; simp [hq5])
  obtain ⟨l_yy, ⟨hyy0, hyy1, hyy2, hyy3, hyy4, hyy5⟩, _, _⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 0 1 0 0 0) (by dsimp [vec6]; simp [hq6])
  obtain ⟨l_xz, ⟨hxz0, hxz1, hxz2, hxz3, hxz4, hxz5⟩, _, _⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 0 0 1 0 0) (by dsimp [vec6]; simp [hq7])
  obtain ⟨l_xy, ⟨hxy0, hxy1, hxy2, hxy3, hxy4, hxy5⟩, _, _⟩ :=
    quadShift_proportional_of_vanish_sum hrk₁ hrk₂ hq_ne hq_van₁ hq_van₂ hvan
      (vec6 0 0 0 0 1 0) (by dsimp [vec6]; simp [hq8])
  simp only [quadShiftOp4, vec6, hq4, hq5, hq6, hq7, hq8, mul_zero, mul_one, add_zero, zero_add]
    at hzz0 hzz1 hzz2 hzz3 hzz4 hzz5 hyz0 hyz1 hyz2 hyz3 hyz4 hyz5 hyy0 hyy1 hyy2 hyy3 hyy4 hyy5
       hxz0 hxz1 hxz2 hxz3 hxz4 hxz5 hxy0 hxy1 hxy2 hxy3 hxy4 hxy5
  have hc20 : c 20 = 0 := (mul_eq_zero.mp hzz0).resolve_left h6
  have hc21 : c 21 = 0 := (mul_eq_zero.mp hzz1).resolve_left h3
  have hc22 : c 22 = 0 := hzz2
  have hc25 : c 25 = 0 := (mul_eq_zero.mp hzz3).resolve_left h3
  have hc26 : c 26 = 0 := hzz4
  have hc23 : c 23 = 0 := (mul_eq_zero.mp hyz2).resolve_left h3
  have hc27 : c 27 = 0 := (mul_eq_zero.mp hyz4).resolve_left h2
  have hc24 : c 24 = 0 := (mul_eq_zero.mp hyy2).resolve_left h6
  have hc28 : c 28 = 0 := (mul_eq_zero.mp hyy4).resolve_left h3
  have hc29 : c 29 = 0 := (mul_eq_zero.mp hxz3).resolve_left h4
  have hc30 : c 30 = 0 := (mul_eq_zero.mp hxz4).resolve_left h2
  have hc31 : c 31 = 0 := (mul_eq_zero.mp hxy4).resolve_left h4
  have hx3_id : ∀ j ∈ B₂,
      q 9 * (f j 0) ^ 3 = -(f j 0 + q 2 * (f j 0 * f j 1) + q 3 * (f j 0) ^ 2) := by
    intro j hj
    have hqj := hq_van₂ j hj
    rw [evalLe2_eq] at hqj
    simp only [hq0, hq1, hq4, hq5, hq6, hq7, hq8] at hqj
    linear_combination f j 0 * hqj
  have hx2y_id : ∀ j ∈ B₂,
      q 9 * ((f j 0) ^ 2 * f j 1) = -(f j 1 + q 2 * (f j 1) ^ 2 + q 3 * (f j 0 * f j 1)) := by
    intro j hj
    have hqj := hq_van₂ j hj
    rw [evalLe2_eq] at hqj
    simp only [hq0, hq1, hq4, hq5, hq6, hq7, hq8] at hqj
    linear_combination f j 1 * hqj
  have hdim₁ := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B₁
  have hker₁_dim : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁)) = 1 := by omega
  have hq_ker₁ : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
    rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hq_van₁ i hi
  have hker₁_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) = Submodule.span (ZMod p) {q} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker₁))
      (by rw [finrank_span_singleton hq_ne, hker₁_dim])).symm
  have hK_eval : ∀ (S : Fin 6 → ZMod p), S 5 = 0 →
      ∃ lam : ZMod p,
        3 * c 32 * S 3 + 3 * c 33 * S 4 = lam * q 9 ∧
        quadShiftOp3 c S 0 + c 32 * (-(q 2 * (q 9)⁻¹ * S 4)) = 0 ∧
        quadShiftOp3 c S 1 + c 33 * (-(q 2 * (q 9)⁻¹ * S 4)) = lam * q 2 ∧
        (c 32 = 0 →
          quadShiftOp3 c S 2 +
            3 * c 33 * (-(q 2 * (q 9)⁻¹ * S 2 + q 3 * (q 9)⁻¹ * S 4)) +
            4 * c 34 * (-(q 2 * (q 9)⁻¹ * S 4)) = lam * q 3) := by
    intro S hS5
    have hortho : q 4 * S 0 + q 5 * S 1 + q 6 * S 2 + q 7 * S 3 + q 8 * S 4 + q 9 * S 5 = 0 := by
      simp [hq4, hq5, hq6, hq7, hq8, hS5]
    obtain ⟨w, hw0, hwz, hwy, hwx, hS0, hS1, hS2, hS3, hS4, hS5'⟩ :=
      exists_weight_quad_moment hrk₂ hq_ne hq_van₂ S hortho
    rw [hS5] at hS5'
    let K : Fin 10 → ZMod p := fun k ↦ ∑ j ∈ B₂, w j * evalLe4_shift_deg2_vec c (f j) k
    have hK_van : ∀ i ∈ B₁, evalLe2 K (f i) = 0 := by
      intro i hi
      have hswap : evalLe2 K (f i) = ∑ j ∈ B₂, w j * evalLe2 (evalLe4_shift_deg2_vec c (f j)) (f i) := by
        simp only [evalLe2, K, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hswap]
      have h0sum : (∑ j ∈ B₂, w j * evalLe4 c (f i + f j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hvan i hi j hj, mul_zero]
      have hexpand : (∑ j ∈ B₂, w j * evalLe4 c (f i + f j)) =
          (∑ j ∈ B₂, w j) * evalLe4 c (f i) +
          (∑ j ∈ B₂, w j * f j 0) * gradX4 c (f i) +
          (∑ j ∈ B₂, w j * f j 1) * gradY4 c (f i) +
          (∑ j ∈ B₂, w j * f j 2) * gradZ4 c (f i) +
          ∑ j ∈ B₂, w j * evalLe2 (evalLe4_shift_deg2_vec c (f j)) (f i) := by
        simp only [evalLe4_add_split, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexpand, hw0, hwx, hwy, hwz] at h0sum
      simpa using h0sum
    have hK_ker : K ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hK_van i hi
    rw [hker₁_eq, Submodule.mem_span_singleton] at hK_ker
    rcases hK_ker with ⟨lam, hlam⟩
    have hK_eq : ∀ k : Fin 10, K k = lam * q k := fun k ↦ by
      have hk := congrFun hlam k; simpa [Pi.smul_apply, smul_eq_mul] using hk.symm
    have hsum_x3 : (∑ j ∈ B₂, w j * (f j 0) ^ 3) = -(q 2 * (q 9)⁻¹ * S 4) := by
      have hq9_mul : q 9 * (∑ j ∈ B₂, w j * (f j 0) ^ 3) = -(q 2 * S 4) := by
        calc q 9 * (∑ j ∈ B₂, w j * (f j 0) ^ 3)
            = ∑ j ∈ B₂, w j * (q 9 * (f j 0) ^ 3) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j ∈ B₂, w j * (-(f j 0 + q 2 * (f j 0 * f j 1) + q 3 * (f j 0) ^ 2)) := by
              refine Finset.sum_congr rfl fun j hj ↦ by rw [hx3_id j hj]
          _ = -(∑ j ∈ B₂, w j * f j 0) - q 2 * (∑ j ∈ B₂, w j * (f j 0 * f j 1)) -
                q 3 * (∑ j ∈ B₂, w j * (f j 0) ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = -(q 2 * S 4) := by rw [hwx, hS4, hS5']; ring
      have hmul : (q 9)⁻¹ * (q 9 * (∑ j ∈ B₂, w j * (f j 0) ^ 3)) =
          (q 9)⁻¹ * -(q 2 * S 4) := congrArg ((q 9)⁻¹ * ·) hq9_mul
      rw [← mul_assoc, inv_mul_cancel₀ hq9, one_mul] at hmul
      rw [hmul]; ring
    have hsum_x2y : (∑ j ∈ B₂, w j * ((f j 0) ^ 2 * f j 1)) = -(q 2 * (q 9)⁻¹ * S 2 + q 3 * (q 9)⁻¹ * S 4) := by
      have hq9_mul : q 9 * (∑ j ∈ B₂, w j * ((f j 0) ^ 2 * f j 1)) = -(q 2 * S 2 + q 3 * S 4) := by
        calc q 9 * (∑ j ∈ B₂, w j * ((f j 0) ^ 2 * f j 1))
            = ∑ j ∈ B₂, w j * (q 9 * ((f j 0) ^ 2 * f j 1)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j ∈ B₂, w j * (-(f j 1 + q 2 * (f j 1) ^ 2 + q 3 * (f j 0 * f j 1))) := by
              refine Finset.sum_congr rfl fun j hj ↦ by rw [hx2y_id j hj]
          _ = -(∑ j ∈ B₂, w j * f j 1) - q 2 * (∑ j ∈ B₂, w j * (f j 1) ^ 2) -
                q 3 * (∑ j ∈ B₂, w j * (f j 0 * f j 1)) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = -(q 2 * S 2 + q 3 * S 4) := by rw [hwy, hS2, hS4]; ring
      have hmul : (q 9)⁻¹ * (q 9 * (∑ j ∈ B₂, w j * ((f j 0) ^ 2 * f j 1))) =
          (q 9)⁻¹ * -(q 2 * S 2 + q 3 * S 4) := congrArg ((q 9)⁻¹ * ·) hq9_mul
      rw [← mul_assoc, inv_mul_cancel₀ hq9, one_mul] at hmul
      rw [hmul]; ring
    have hlin6 : ∀ (a0 a1 a2 a3 a4 a5 : ZMod p),
        (∑ j ∈ B₂, w j * (a0 * (f j 2) ^ 2 + a1 * (f j 1 * f j 2) + a2 * (f j 1) ^ 2 +
          a3 * (f j 0 * f j 2) + a4 * (f j 0 * f j 1) + a5 * (f j 0) ^ 2)) =
        a0 * S 0 + a1 * S 1 + a2 * S 2 + a3 * S 3 + a4 * S 4 + a5 * S 5 := by
      intro a0 a1 a2 a3 a4 a5
      have hsplit : (∑ j ∈ B₂, w j * (a0 * (f j 2) ^ 2 + a1 * (f j 1 * f j 2) + a2 * (f j 1) ^ 2 +
          a3 * (f j 0 * f j 2) + a4 * (f j 0 * f j 1) + a5 * (f j 0) ^ 2)) =
        a0 * (∑ j ∈ B₂, w j * (f j 2) ^ 2) + a1 * (∑ j ∈ B₂, w j * (f j 1 * f j 2)) +
        a2 * (∑ j ∈ B₂, w j * (f j 1) ^ 2) + a3 * (∑ j ∈ B₂, w j * (f j 0 * f j 2)) +
        a4 * (∑ j ∈ B₂, w j * (f j 0 * f j 1)) + a5 * (∑ j ∈ B₂, w j * (f j 0) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hS0, hS1, hS2, hS3, hS4, hS5', hS5]
    refine ⟨lam, ?_, ?_, ?_, ?_⟩
    · have h := hK_eq 9
      have hl : K 9 = 3 * c 32 * S 3 + 3 * c 33 * S 4 := by
        have := hlin6 (c 29) (c 30) (c 31) (3 * c 32) (3 * c 33) (6 * c 34)
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, hc29, hc30, hc31, hS5, mul_assoc] using this
      rw [← hl, h]
    · have h := hK_eq 1; rw [hq1, mul_zero] at h
      have hl : K 1 = quadShiftOp3 c S 0 + c 32 * (-(q 2 * (q 9)⁻¹ * S 4)) := by
        have hq3 := hlin6 (3 * c 10) (2 * c 11) (c 12) (2 * c 14) (c 15) (c 17)
        have hsp : K 1 = (∑ j ∈ B₂, w j * (3 * c 10 * (f j 2) ^ 2 + 2 * c 11 * (f j 1 * f j 2) +
            c 12 * (f j 1) ^ 2 + 2 * c 14 * (f j 0 * f j 2) + c 15 * (f j 0 * f j 1) +
            c 17 * (f j 0) ^ 2)) + c 32 * (∑ j ∈ B₂, w j * (f j 0) ^ 3) := by
          simp only [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, hc20, hc21, hc22, hc23, hc25, hc26,
            hc27, hc29, hc30, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsp, hq3, hsum_x3]; simp [quadShiftOp3]
      rw [← hl, h]
    · have h := hK_eq 2
      have hl : K 2 = quadShiftOp3 c S 1 + c 33 * (-(q 2 * (q 9)⁻¹ * S 4)) := by
        have hq3 := hlin6 (c 11) (2 * c 12) (3 * c 13) (c 15) (2 * c 16) (c 18)
        have hsp : K 2 = (∑ j ∈ B₂, w j * (c 11 * (f j 2) ^ 2 + 2 * c 12 * (f j 1 * f j 2) +
            3 * c 13 * (f j 1) ^ 2 + c 15 * (f j 0 * f j 2) + 2 * c 16 * (f j 0 * f j 1) +
            c 18 * (f j 0) ^ 2)) + c 33 * (∑ j ∈ B₂, w j * (f j 0) ^ 3) := by
          simp only [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, hc21, hc22, hc23, hc24, hc26, hc27,
            hc28, hc30, hc31, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsp, hq3, hsum_x3]; simp [quadShiftOp3]
      rw [← hl, h]
    · intro hc32
      have h := hK_eq 3
      have hl : K 3 = quadShiftOp3 c S 2 +
          3 * c 33 * (-(q 2 * (q 9)⁻¹ * S 2 + q 3 * (q 9)⁻¹ * S 4)) +
          4 * c 34 * (-(q 2 * (q 9)⁻¹ * S 4)) := by
        have hq3 := hlin6 (c 14) (c 15) (c 16) (2 * c 17) (2 * c 18) (3 * c 19)
        have hsp : K 3 = (∑ j ∈ B₂, w j * (c 14 * (f j 2) ^ 2 + c 15 * (f j 1 * f j 2) +
            c 16 * (f j 1) ^ 2 + 2 * c 17 * (f j 0 * f j 2) + 2 * c 18 * (f j 0 * f j 1) +
            3 * c 19 * (f j 0) ^ 2)) +
            3 * c 33 * (∑ j ∈ B₂, w j * ((f j 0) ^ 2 * f j 1)) +
            4 * c 34 * (∑ j ∈ B₂, w j * (f j 0) ^ 3) := by
          simp only [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, hc25, hc26, hc27, hc28, hc29, hc30,
            hc31, hc32, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsp, hq3, hsum_x2y, hsum_x3]; simp [quadShiftOp3]
      rw [← hl, h]
  obtain ⟨l0, hl0, hk0_1, hk0_2, _⟩ := hK_eval (vec6 1 0 0 0 0 0) rfl
  obtain ⟨l1, hl1, _, hk1_2, _⟩ := hK_eval (vec6 0 1 0 0 0 0) rfl
  obtain ⟨l2, hl2, _, hk2_2, hk2_3⟩ := hK_eval (vec6 0 0 1 0 0 0) rfl
  obtain ⟨l3, hl3, hk3_1, hk3_2, hk3_3⟩ := hK_eval (vec6 0 0 0 1 0 0) rfl
  obtain ⟨l4, hl4, hk4_1, hk4_2, hk4_3⟩ := hK_eval (vec6 0 0 0 0 1 0) rfl
  simp only [quadShiftOp3, vec6, mul_zero, mul_one, add_zero, zero_add, neg_zero]
    at hl0 hk0_1 hk0_2 hl1 hk1_2 hl2 hk2_2 hk2_3 hl3 hk3_1 hk3_2 hk3_3 hl4 hk4_1 hk4_2 hk4_3
  have hl0_0 : l0 = 0 := (mul_eq_zero.mp hl0.symm).resolve_right hq9
  have hl1_0 : l1 = 0 := (mul_eq_zero.mp hl1.symm).resolve_right hq9
  have hl2_0 : l2 = 0 := (mul_eq_zero.mp hl2.symm).resolve_right hq9
  rw [hl0_0, zero_mul] at hk0_2
  rw [hl1_0, zero_mul] at hk1_2
  rw [hl2_0, zero_mul] at hk2_2 hk2_3
  have hc10 : c 10 = 0 := (mul_eq_zero.mp hk0_1).resolve_left h3
  have hc11 : c 11 = 0 := hk0_2
  have hc12 : c 12 = 0 := (mul_eq_zero.mp hk1_2).resolve_left h2
  have hc13 : c 13 = 0 := (mul_eq_zero.mp hk2_2).resolve_left h3
  have hc14 : c 14 = 0 := (mul_eq_zero.mp hk3_1).resolve_left h2
  have hl3_val : l3 = 3 * c 32 * (q 9)⁻¹ := by
    have := congrArg (· * (q 9)⁻¹) hl3.symm
    simpa [mul_assoc, mul_inv_cancel₀ hq9] using this
  have h2c32 : 2 * c 32 * (q 2 * (q 9)⁻¹) = 0 := by
    rw [hl3_val] at hk3_2
    linear_combination hk4_1 - hk3_2
  have hq2q9 : q 2 * (q 9)⁻¹ ≠ 0 := mul_ne_zero hq2 (inv_ne_zero hq9)
  have hc32 : c 32 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h2c32).resolve_right hq2q9)).resolve_left h2
  have hc15 : c 15 = 0 := by rw [hc32] at hk4_1; linear_combination hk4_1
  have hl3_0 : l3 = 0 := by rw [hl3_val, hc32]; ring
  have hk2_3' := hk2_3 hc32
  have hk3_3' := hk3_3 hc32
  have hk4_3' := hk4_3 hc32
  have hl4_val : l4 = 3 * c 33 * (q 9)⁻¹ := by
    have := congrArg (· * (q 9)⁻¹) hl4.symm
    simpa [mul_assoc, mul_inv_cancel₀ hq9] using this
  have hc33_mul : 2 * c 33 * (q 2 * (q 9)⁻¹) = 0 := by
    rw [hl4_val] at hk4_2
    linear_combination hk4_2 - 2 * hk2_3'
  have hc33 : c 33 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hc33_mul).resolve_right hq2q9)).resolve_left h2
  have hc16 : c 16 = 0 := by rw [hc33] at hk2_3'; linear_combination hk2_3'
  have hl4_0 : l4 = 0 := by rw [hl4_val, hc33]; ring
  have hc17 : c 17 = 0 := by
    rw [hl3_0, zero_mul] at hk3_3'
    exact (mul_eq_zero.mp hk3_3').resolve_left h2
  have hc18_eq : c 18 = 2 * c 34 * q 2 * (q 9)⁻¹ := by
    rw [hc33, hl4_0] at hk4_3'
    have h2eq : 2 * (c 18 - 2 * c 34 * q 2 * (q 9)⁻¹) = 0 := by linear_combination hk4_3'
    have hsub := (mul_eq_zero.mp h2eq).resolve_left h2
    exact sub_eq_zero.mp hsub
  let α : ZMod p := c 34 * (q 9 ^ 2)⁻¹
  let d : ZMod p := c 19 - 2 * α * q 3 * q 9
  let r : Fin 10 → ZMod p :=
    vec10 (c 0 - α) (c 1) (c 2 - 2 * α * q 2) (c 3 - 2 * α * q 3)
      (c 4) (c 5) (c 6 - α * q 2 ^ 2) (c 7) (c 8 - 2 * α * q 2 * q 3) (c 9 - α * (q 3 ^ 2 + 2 * q 9))
  have hq9_sq : q 9 ^ 2 ≠ 0 := pow_ne_zero 2 hq9
  have hα_c34 : α * q 9 ^ 2 = c 34 := by simp only [α]; rw [mul_assoc, inv_mul_cancel₀ hq9_sq, mul_one]
  have hα_c18 : 2 * α * q 2 * q 9 = c 18 := by
    rw [hc18_eq]; simp only [α]
    have hinv : (q 9 ^ 2)⁻¹ * q 9 = (q 9)⁻¹ := by
      have : q 9 ^ 2 = q 9 * q 9 := sq (q 9)
      rw [this, mul_inv, mul_assoc, inv_mul_cancel₀ hq9, mul_one]
    calc 2 * (c 34 * (q 9 ^ 2)⁻¹) * q 2 * q 9
        = 2 * c 34 * q 2 * ((q 9 ^ 2)⁻¹ * q 9) := by ring
      _ = 2 * c 34 * q 2 * (q 9)⁻¹ := by rw [hinv]
  have hdecomp : ∀ u : Fin 3 → ZMod p,
      evalLe4 c u = α * (evalLe2 q u) ^ 2 + d * (u 0) ^ 3 + evalLe2 r u := by
    intro u
    rw [evalLe4_eq, evalLe2_eq, evalLe2_eq]
    dsimp only [r, vec10, d]
    simp only [hq0, hq1, hq4, hq5, hq6, hq7, hq8,
      hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17,
      hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33]
    linear_combination -((u 0) ^ 4) * hα_c34 - ((u 0) ^ 2 * u 1) * hα_c18
  let Rb : (Fin 3 → ZMod p) → Fin 10 → ZMod p := fun b ↦
    vec10
      (α + d * (b 0) ^ 3 + evalLe2 r b)
      (r 1 + 2 * r 4 * b 2 + r 5 * b 1 + r 7 * b 0)
      (r 2 + r 5 * b 2 + 2 * r 6 * b 1 + r 8 * b 0)
      (-4 * α * q 9 * b 0 + d * (3 * (b 0) ^ 2 - (q 9)⁻¹) + (r 3 + r 7 * b 2 + r 8 * b 1 + 2 * r 9 * b 0))
      (r 4) (r 5) (r 6) (r 7) (r 8 - d * q 2 * (q 9)⁻¹)
      (4 * α * q 9 ^ 2 * (b 0) ^ 2 + d * (3 * b 0 - q 3 * (q 9)⁻¹) + r 9)
  have hRb_mu : ∀ j ∈ B₂, ∃ mu : ZMod p,
      r 6 = 0 ∧ r 8 - d * q 2 * (q 9)⁻¹ = 0 ∧
      r 2 + r 5 * f j 2 + 2 * r 6 * f j 1 + r 8 * f j 0 = mu * q 2 ∧
      4 * α * q 9 ^ 2 * (f j 0) ^ 2 + d * (3 * f j 0 - q 3 * (q 9)⁻¹) + r 9 = mu * q 9 := by
    intro j hj
    have hRb_van : ∀ i ∈ B₁, evalLe2 (Rb (f j)) (f i) = 0 := by
      intro i hi
      have h0 := hvan i hi j hj
      rw [hdecomp] at h0
      have hqa := hq_van₁ i hi
      have hqb := hq_van₂ j hj
      have hq_add : evalLe2 q (f i + f j) = 2 * q 9 * f i 0 * f j 0 - 1 := by
        rw [evalLe2_eq] at hqa hqb ⊢
        simp only [Pi.add_apply, hq0, hq1, hq4, hq5, hq6, hq7, hq8] at hqa hqb ⊢
        linear_combination hqa + hqb
      have hax3 : (f i 0) ^ 3 = -((q 9)⁻¹ * (f i 0 + q 2 * (f i 0 * f i 1) + q 3 * (f i 0) ^ 2)) := by
        have hmul : q 9 * (f i 0) ^ 3 = -(f i 0 + q 2 * (f i 0 * f i 1) + q 3 * (f i 0) ^ 2) := by
          rw [evalLe2_eq] at hqa
          simp only [hq0, hq1, hq4, hq5, hq6, hq7, hq8] at hqa
          linear_combination f i 0 * hqa
        have := congrArg ((q 9)⁻¹ * ·) hmul
        simp only [← mul_assoc, inv_mul_cancel₀ hq9, one_mul] at this
        rw [this]; ring
      rw [hq_add] at h0
      simp only [Pi.add_apply] at h0
      have hEq : evalLe2 (Rb (f j)) (f i) =
          α * (2 * q 9 * f i 0 * f j 0 - 1) ^ 2 + d * (f i 0 + f j 0) ^ 3 + evalLe2 r (f i + f j) := by
        rw [evalLe2_eq, evalLe2_eq]
        dsimp only [Rb, vec10, Pi.add_apply]
        rw [evalLe2_eq]
        linear_combination -d * hax3
      rw [hEq, h0]
    have hRb_ker : Rb (f j) ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hRb_van i hi
    rw [hker₁_eq, Submodule.mem_span_singleton] at hRb_ker
    rcases hRb_ker with ⟨mu, hmu⟩
    refine ⟨mu, ?_, ?_, ?_, ?_⟩
    · have := congrFun hmu 6; simpa [Rb, vec10, hq6, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 8; simpa [Rb, vec10, hq8, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 2; simpa [Rb, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
    · have := congrFun hmu 9; simpa [Rb, vec10, Pi.smul_apply, smul_eq_mul] using this.symm
  have hB₂_ne : B₂.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 0 := by rw [hemp]; simp [vecRank]
    omega
  obtain ⟨j₀, hj₀⟩ := hB₂_ne
  obtain ⟨_, hr6, hr8_sub, _, _⟩ := hRb_mu j₀ hj₀
  have hr8 : r 8 = d * q 2 * (q 9)⁻¹ := sub_eq_zero.mp hr8_sub
  let W : Fin 10 → ZMod p :=
    vec10 (q 2 * (r 9 - d * q 3 * (q 9)⁻¹) - q 9 * r 2)
      (-(q 9 * r 5)) 0 (2 * d * q 2) 0 0 0 0 0 (4 * α * q 2 * q 9 ^ 2)
  have hdim₂ := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B₂
  have hker₂_dim : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂)) = 1 := by omega
  have hq_ker₂ : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) := by
    rw [LinearMap.mem_ker]; ext ⟨j, hj⟩; simpa [evalOn, evalLe2] using hq_van₂ j hj
  have hker₂_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) = Submodule.span (ZMod p) {q} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker₂))
      (by rw [finrank_span_singleton hq_ne, hker₂_dim])).symm
  have hW_ker : W ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₂) := by
    rw [LinearMap.mem_ker]; ext ⟨j, hj⟩
    obtain ⟨mu, _, _, h2m, h9m⟩ := hRb_mu j hj
    change evalLe2 W (f j) = 0
    rw [evalLe2_eq]; dsimp only [W, vec10]
    rw [hr6, hr8] at h2m
    have hq9_inv : q 9 * (q 9)⁻¹ = 1 := mul_inv_cancel₀ hq9
    linear_combination q 2 * h9m - q 9 * h2m + (d * q 2 * f j 0) * hq9_inv
  rw [hker₂_eq, Submodule.mem_span_singleton] at hW_ker
  rcases hW_ker with ⟨tau, htau⟩
  have ht2 := congrFun htau 2
  have ht3 := congrFun htau 3
  have ht9 := congrFun htau 9
  simp only [W, vec10, Pi.smul_apply, smul_eq_mul] at ht2 ht3 ht9
  have htau0 : tau = 0 := (mul_eq_zero.mp ht2).resolve_right hq2
  rw [htau0, zero_mul] at ht3 ht9
  have hd0 : d = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp ht3.symm).resolve_right hq2)).resolve_left h2
  have hα0 : α = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ht9.symm).resolve_right hq9_sq)).resolve_right hq2)).resolve_left h4
  have hc34 : c 34 = 0 := by rw [← hα_c34, hα0, zero_mul]
  have hc18 : c 18 = 0 := by rw [← hα_c18, hα0]; ring
  have hc19 : c 19 = 0 := by
    have : c 19 - 2 * α * q 3 * q 9 = 0 := hd0
    rw [hα0] at this; linear_combination this
  have hdeg2 : ∀ k : Fin 35, 10 ≤ k.val → c k = 0 := by
    intro k hk
    have : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by
      fin_cases k <;> simp at hk ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> assumption
  exact degLe2_vanish_sum_eq_zero hp hp5 hrk₁ hrk₂ hq0 hq5 hq7 hq8 (Or.inr (Or.inr hq9)) hq_van₁ hq_van₂ hdeg2 hvan

theorem quadShift_proportional_of_vanish_one_and_sum {ι : Type*} [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {f : ι → Fin 3 → ZMod p} {B₁ B₂ : Finset ι} {q : Fin 10 → ZMod p}
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (hq0 : q 0 = 1)
    (hq_van₁ : ∀ i ∈ B₁, evalLe2 q (f i) = 0)
    (hq_van₂ : ∀ j ∈ B₂, evalLe2 q (f j) = 0)
    {c : Fin 35 → ZMod p}
    (hvan₁ : ∀ i ∈ B₁, evalLe4 c (f i) = 0)
    (hvan₁₂ : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0)
    (S : Fin 6 → ZMod p) :
    ∃ lam : ZMod p,
      (quadShiftOp4 c S 0 = lam * q 4 ∧
       quadShiftOp4 c S 1 = lam * q 5 ∧
       quadShiftOp4 c S 2 = lam * q 6 ∧
       quadShiftOp4 c S 3 = lam * q 7 ∧
       quadShiftOp4 c S 4 = lam * q 8 ∧
       quadShiftOp4 c S 5 = lam * q 9) ∧
      ((∀ k : Fin 15, c ⟨k.val + 20, by omega⟩ = 0) →
        quadShiftOp3 c S 0 = lam * q 1 ∧
        quadShiftOp3 c S 1 = lam * q 2 ∧
        quadShiftOp3 c S 2 = lam * q 3) := by
  classical
  have hq_ne : q ≠ 0 := fun h ↦ by have := congrFun h 0; rw [hq0] at this; exact one_ne_zero this
  let v : Fin 10 → ZMod p :=
    vec10 (-(q 4 * S 0 + q 5 * S 1 + q 6 * S 2 + q 7 * S 3 + q 8 * S 4 + q 9 * S 5))
      0 0 0 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5)
  have hvo : (∑ k : Fin 10, q k * v k) = 0 := by
    rw [sum_fin10]; dsimp only [v, vec10]; rw [hq0]; ring
  obtain ⟨w, hw⟩ := exists_weight_of_rank9_ortho hrk₂ hq_ne hq_van₂ v hvo
  have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
  have h4 := hw 4; have h5 := hw 5; have h6 := hw 6; have h7 := hw 7; have h8 := hw 8; have h9 := hw 9
  simp only [monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, v, vec10]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hwz : (∑ j ∈ B₂, w j * f j 2) = 0 := by simpa using h1
  have hwy : (∑ j ∈ B₂, w j * f j 1) = 0 := by simpa using h2
  have hwx : (∑ j ∈ B₂, w j * f j 0) = 0 := by simpa using h3
  have hS0 : (∑ j ∈ B₂, w j * (f j 2) ^ 2) = S 0 := by simpa using h4
  have hS1 : (∑ j ∈ B₂, w j * (f j 1 * f j 2)) = S 1 := by simpa using h5
  have hS2 : (∑ j ∈ B₂, w j * (f j 1) ^ 2) = S 2 := by simpa using h6
  have hS3 : (∑ j ∈ B₂, w j * (f j 0 * f j 2)) = S 3 := by simpa using h7
  have hS4 : (∑ j ∈ B₂, w j * (f j 0 * f j 1)) = S 4 := by simpa using h8
  have hS5 : (∑ j ∈ B₂, w j * (f j 0) ^ 2) = S 5 := by simpa using h9
  let K : Fin 10 → ZMod p := fun k ↦ ∑ j ∈ B₂, w j * evalLe4_shift_deg2_vec c (f j) k
  have hK_van : ∀ i ∈ B₁, evalLe2 K (f i) = 0 := by
    intro i hi
    have hswap : evalLe2 K (f i) = ∑ j ∈ B₂, w j * evalLe2 (evalLe4_shift_deg2_vec c (f j)) (f i) := by
      simp only [evalLe2, K, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    have h0sum : (∑ j ∈ B₂, w j * evalLe4 c (f i + f j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hvan₁₂ i hi j hj, mul_zero]
    have hexpand : (∑ j ∈ B₂, w j * evalLe4 c (f i + f j)) =
        (∑ j ∈ B₂, w j) * evalLe4 c (f i) +
        (∑ j ∈ B₂, w j * f j 0) * gradX4 c (f i) +
        (∑ j ∈ B₂, w j * f j 1) * gradY4 c (f i) +
        (∑ j ∈ B₂, w j * f j 2) * gradZ4 c (f i) +
        ∑ j ∈ B₂, w j * evalLe2 (evalLe4_shift_deg2_vec c (f j)) (f i) := by
      simp only [evalLe4_add_split, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand, hvan₁ i hi, mul_zero, hwx, hwy, hwz] at h0sum
    simpa using h0sum
  have hdim₁ := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B₁
  have hker₁_dim : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁)) = 1 := by omega
  have hq_ker : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
    rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hq_van₁ i hi
  have hker_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) = Submodule.span (ZMod p) {q} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker))
      (by rw [finrank_span_singleton hq_ne, hker₁_dim])).symm
  have hK_ker : K ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B₁) := by
    rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; simpa [evalOn, evalLe2] using hK_van i hi
  rw [hker_eq, Submodule.mem_span_singleton] at hK_ker
  rcases hK_ker with ⟨lam, hlam⟩
  have hK_eq : ∀ k : Fin 10, K k = lam * q k := fun k ↦ by
    have hk := congrFun hlam k; simpa [Pi.smul_apply, smul_eq_mul] using hk.symm
  have hlin6 : ∀ (a0 a1 a2 a3 a4 a5 : ZMod p),
      (∑ j ∈ B₂, w j * (a0 * (f j 2) ^ 2 + a1 * (f j 1 * f j 2) + a2 * (f j 1) ^ 2 +
        a3 * (f j 0 * f j 2) + a4 * (f j 0 * f j 1) + a5 * (f j 0) ^ 2)) =
      a0 * S 0 + a1 * S 1 + a2 * S 2 + a3 * S 3 + a4 * S 4 + a5 * S 5 := by
    intro a0 a1 a2 a3 a4 a5
    have hsplit : (∑ j ∈ B₂, w j * (a0 * (f j 2) ^ 2 + a1 * (f j 1 * f j 2) + a2 * (f j 1) ^ 2 +
        a3 * (f j 0 * f j 2) + a4 * (f j 0 * f j 1) + a5 * (f j 0) ^ 2)) =
      a0 * (∑ j ∈ B₂, w j * (f j 2) ^ 2) + a1 * (∑ j ∈ B₂, w j * (f j 1 * f j 2)) +
      a2 * (∑ j ∈ B₂, w j * (f j 1) ^ 2) + a3 * (∑ j ∈ B₂, w j * (f j 0 * f j 2)) +
      a4 * (∑ j ∈ B₂, w j * (f j 0 * f j 1)) + a5 * (∑ j ∈ B₂, w j * (f j 0) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hS0, hS1, hS2, hS3, hS4, hS5]
  refine ⟨lam, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h := hK_eq 4
    have hl : K 4 = quadShiftOp4 c S 0 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (6 * c 20) (3 * c 21) (c 22) (3 * c 25) (c 26) (c 29)
    rw [← hl, h]
  · have h := hK_eq 5
    have hl : K 5 = quadShiftOp4 c S 1 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (3 * c 21) (4 * c 22) (3 * c 23) (2 * c 26) (2 * c 27) (c 30)
    rw [← hl, h]
  · have h := hK_eq 6
    have hl : K 6 = quadShiftOp4 c S 2 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (c 22) (3 * c 23) (6 * c 24) (c 27) (3 * c 28) (c 31)
    rw [← hl, h]
  · have h := hK_eq 7
    have hl : K 7 = quadShiftOp4 c S 3 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (3 * c 25) (2 * c 26) (c 27) (4 * c 29) (2 * c 30) (3 * c 32)
    rw [← hl, h]
  · have h := hK_eq 8
    have hl : K 8 = quadShiftOp4 c S 4 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (c 26) (2 * c 27) (3 * c 28) (2 * c 30) (4 * c 31) (3 * c 33)
    rw [← hl, h]
  · have h := hK_eq 9
    have hl : K 9 = quadShiftOp4 c S 5 := by
      simpa [K, evalLe4_shift_deg2_vec, quadShiftOp4, vec6, vec10, mul_assoc] using
        hlin6 (c 29) (c 30) (c 31) (3 * c 32) (3 * c 33) (6 * c 34)
    rw [← hl, h]
  · intro hall4
    have h20 : c 20 = 0 := hall4 ⟨0, by omega⟩
    have h21 : c 21 = 0 := hall4 ⟨1, by omega⟩
    have h22 : c 22 = 0 := hall4 ⟨2, by omega⟩
    have h23 : c 23 = 0 := hall4 ⟨3, by omega⟩
    have h24 : c 24 = 0 := hall4 ⟨4, by omega⟩
    have h25 : c 25 = 0 := hall4 ⟨5, by omega⟩
    have h26 : c 26 = 0 := hall4 ⟨6, by omega⟩
    have h27 : c 27 = 0 := hall4 ⟨7, by omega⟩
    have h28 : c 28 = 0 := hall4 ⟨8, by omega⟩
    have h29 : c 29 = 0 := hall4 ⟨9, by omega⟩
    have h30 : c 30 = 0 := hall4 ⟨10, by omega⟩
    have h31 : c 31 = 0 := hall4 ⟨11, by omega⟩
    have h32 : c 32 = 0 := hall4 ⟨12, by omega⟩
    have h33 : c 33 = 0 := hall4 ⟨13, by omega⟩
    have h34 : c 34 = 0 := hall4 ⟨14, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := hK_eq 1
      have hl : K 1 = quadShiftOp3 c S 0 := by
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h20, h21, h22, h23, h25, h26, h27, h29,
          h30, h32, mul_assoc] using
          hlin6 (3 * c 10) (2 * c 11) (c 12) (2 * c 14) (c 15) (c 17)
      rw [← hl, h]
    · have h := hK_eq 2
      have hl : K 2 = quadShiftOp3 c S 1 := by
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h21, h22, h23, h24, h26, h27, h28, h30,
          h31, h33, mul_assoc] using
          hlin6 (c 11) (2 * c 12) (3 * c 13) (c 15) (2 * c 16) (c 18)
      rw [← hl, h]
    · have h := hK_eq 3
      have hl : K 3 = quadShiftOp3 c S 2 := by
        simpa [K, evalLe4_shift_deg2_vec, quadShiftOp3, vec6, vec10, h25, h26, h27, h28, h29, h30, h31, h32,
          h33, h34, mul_assoc] using
          hlin6 (c 14) (c 15) (c 16) (2 * c 17) (2 * c 18) (3 * c 19)
      rw [← hl, h]

theorem j5_vanish_const_rank_ge_two {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [Fact p.Prime] {f : ι → Fin 3 → ZMod p} {B₁ B₂ : Finset ι} {q : Fin 10 → ZMod p}
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (hq0 : q 0 = 1) (hq5 : q 5 = 0) (hq7 : q 7 = 0) (hq8 : q 8 = 0)
    (hrk_ge2 : (q 4 ≠ 0 ∧ q 6 ≠ 0) ∨ (q 4 ≠ 0 ∧ q 9 ≠ 0) ∨ (q 6 ≠ 0 ∧ q 9 ≠ 0))
    (hq_van₁ : ∀ i ∈ B₁, evalLe2 q (f i) = 0)
    (hq_van₂ : ∀ j ∈ B₂, evalLe2 q (f j) = 0)
    {c : Fin 35 → ZMod p}
    (hvan₁ : ∀ i ∈ B₁, evalLe4 c (f i) = 0)
    (hvan₁₂ : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0) :
    c 0 = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 2) hp (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 3) hp (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := small_nat_ne_zero (k := 4) hp (by omega) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  obtain ⟨l0, ⟨h00, h01, h02, h03, h04, h05⟩, h3_0⟩ :=
    quadShift_proportional_of_vanish_one_and_sum hrk₁ hrk₂ hq0 hq_van₁ hq_van₂ hvan₁ hvan₁₂ (vec6 1 0 0 0 0 0)
  obtain ⟨l1, ⟨h10, h11, h12, h13, h14, h15⟩, h3_1⟩ :=
    quadShift_proportional_of_vanish_one_and_sum hrk₁ hrk₂ hq0 hq_van₁ hq_van₂ hvan₁ hvan₁₂ (vec6 0 1 0 0 0 0)
  obtain ⟨l2, ⟨h20, h21, h22, h23, h24, h25⟩, h3_2⟩ :=
    quadShift_proportional_of_vanish_one_and_sum hrk₁ hrk₂ hq0 hq_van₁ hq_van₂ hvan₁ hvan₁₂ (vec6 0 0 1 0 0 0)
  obtain ⟨l3, ⟨h30, h31, h32, h33, h34, h35⟩, h3_3⟩ :=
    quadShift_proportional_of_vanish_one_and_sum hrk₁ hrk₂ hq0 hq_van₁ hq_van₂ hvan₁ hvan₁₂ (vec6 0 0 0 1 0 0)
  obtain ⟨l4, ⟨h40, h41, h42, h43, h44, h45⟩, h3_4⟩ :=
    quadShift_proportional_of_vanish_one_and_sum hrk₁ hrk₂ hq0 hq_van₁ hq_van₂ hvan₁ hvan₁₂ (vec6 0 0 0 0 1 0)
  obtain ⟨l5, ⟨h50, h51, h52, h53, h54, h55⟩, h3_5⟩ :=
    quadShift_proportional_of_vanish_one_and_sum hrk₁ hrk₂ hq0 hq_van₁ hq_van₂ hvan₁ hvan₁₂ (vec6 0 0 0 0 0 1)
  simp only [quadShiftOp4, vec6, hq5, hq7, hq8, mul_zero, mul_one, add_zero, zero_add]
    at h00 h01 h02 h03 h04 h05 h10 h11 h12 h13 h14 h15 h20 h21 h22 h23 h24 h25
       h30 h31 h32 h33 h34 h35 h40 h41 h42 h43 h44 h45 h50 h51 h52 h53 h54 h55
  have hc21 : c 21 = 0 := (mul_eq_zero.mp h01).resolve_left h3
  have hc25 : c 25 = 0 := (mul_eq_zero.mp h03).resolve_left h3
  have hc22 : c 22 = 0 := (mul_eq_zero.mp h11).resolve_left h4
  have hc26 : c 26 = 0 := (mul_eq_zero.mp h13).resolve_left h2
  have hc27 : c 27 = 0 := (mul_eq_zero.mp h14).resolve_left h2
  have hc23 : c 23 = 0 := (mul_eq_zero.mp h21).resolve_left h3
  have hc28 : c 28 = 0 := (mul_eq_zero.mp h24).resolve_left h3
  have hc29 : c 29 = 0 := (mul_eq_zero.mp h33).resolve_left h4
  have hc30 : c 30 = 0 := (mul_eq_zero.mp h34).resolve_left h2
  have hc31 : c 31 = 0 := (mul_eq_zero.mp h44).resolve_left h4
  have hc32 : c 32 = 0 := (mul_eq_zero.mp h53).resolve_left h3
  have hc33 : c 33 = 0 := (mul_eq_zero.mp h54).resolve_left h3
  rw [hc22] at h02 h20; rw [hc29] at h05 h50; rw [hc31] at h25 h52
  rw [hc21] at h10; rw [hc23] at h12; rw [hc30] at h15
  rw [hc25] at h30; rw [hc27] at h32; rw [hc32] at h35
  rw [hc26] at h40; rw [hc28] at h42; rw [hc33] at h45
  have hkill_l : ∀ l : ZMod p, (l * q 4 = 0 ∨ l * q 6 = 0 ∨ l * q 9 = 0) →
      (q 4 ≠ 0 → l * q 4 = 0) → (q 6 ≠ 0 → l * q 6 = 0) → (q 9 ≠ 0 → l * q 9 = 0) → l = 0 := by
    intro l _ h4' h6' h9'
    rcases hrk_ge2 with ⟨hq4, _⟩ | ⟨hq4, _⟩ | ⟨hq6, _⟩
    · exact (mul_eq_zero.mp (h4' hq4)).resolve_right hq4
    · exact (mul_eq_zero.mp (h4' hq4)).resolve_right hq4
    · exact (mul_eq_zero.mp (h6' hq6)).resolve_right hq6
  have hl0 : l0 = 0 := by
    rcases hrk_ge2 with ⟨_, hq6⟩ | ⟨_, hq9⟩ | ⟨hq6, _⟩
    · exact (mul_eq_zero.mp h02.symm).resolve_right hq6
    · exact (mul_eq_zero.mp h05.symm).resolve_right hq9
    · exact (mul_eq_zero.mp h02.symm).resolve_right hq6
  have hl2 : l2 = 0 := by
    rcases hrk_ge2 with ⟨hq4, _⟩ | ⟨hq4, _⟩ | ⟨_, hq9⟩
    · exact (mul_eq_zero.mp h20.symm).resolve_right hq4
    · exact (mul_eq_zero.mp h20.symm).resolve_right hq4
    · exact (mul_eq_zero.mp h25.symm).resolve_right hq9
  have hl5 : l5 = 0 := by
    rcases hrk_ge2 with ⟨hq4, _⟩ | ⟨hq4, _⟩ | ⟨hq6, _⟩
    · exact (mul_eq_zero.mp h50.symm).resolve_right hq4
    · exact (mul_eq_zero.mp h50.symm).resolve_right hq4
    · exact (mul_eq_zero.mp h52.symm).resolve_right hq6
  have hl1 : l1 = 0 := by
    rcases hrk_ge2 with ⟨hq4, _⟩ | ⟨hq4, _⟩ | ⟨hq6, _⟩
    · exact (mul_eq_zero.mp (by linear_combination -h10)).resolve_right hq4
    · exact (mul_eq_zero.mp (by linear_combination -h10)).resolve_right hq4
    · exact (mul_eq_zero.mp (by linear_combination -h12)).resolve_right hq6
  have hl3 : l3 = 0 := by
    rcases hrk_ge2 with ⟨hq4, _⟩ | ⟨hq4, _⟩ | ⟨hq6, _⟩
    · exact (mul_eq_zero.mp (by linear_combination -h30)).resolve_right hq4
    · exact (mul_eq_zero.mp (by linear_combination -h30)).resolve_right hq4
    · exact (mul_eq_zero.mp h32.symm).resolve_right hq6
  have hl4 : l4 = 0 := by
    rcases hrk_ge2 with ⟨hq4, _⟩ | ⟨hq4, _⟩ | ⟨hq6, _⟩
    · exact (mul_eq_zero.mp h40.symm).resolve_right hq4
    · exact (mul_eq_zero.mp h40.symm).resolve_right hq4
    · exact (mul_eq_zero.mp (by linear_combination -h42)).resolve_right hq6
  rw [hl0, zero_mul] at h00; rw [hl2, zero_mul] at h22; rw [hl5, zero_mul] at h55
  have hc20 : c 20 = 0 := (mul_eq_zero.mp h00).resolve_left h6
  have hc24 : c 24 = 0 := (mul_eq_zero.mp h22).resolve_left h6
  have hc34 : c 34 = 0 := (mul_eq_zero.mp h55).resolve_left h6
  have hall4 : ∀ k : Fin 15, c ⟨k.val + 20, by omega⟩ = 0 := by
    intro k; fin_cases k <;> assumption
  obtain ⟨h3_00, h3_01, h3_02⟩ := h3_0 hall4
  obtain ⟨h3_10, h3_11, h3_12⟩ := h3_1 hall4
  obtain ⟨h3_20, h3_21, h3_22⟩ := h3_2 hall4
  obtain ⟨h3_30, h3_31, h3_32⟩ := h3_3 hall4
  obtain ⟨h3_40, h3_41, h3_42⟩ := h3_4 hall4
  obtain ⟨h3_50, h3_51, h3_52⟩ := h3_5 hall4
  simp only [quadShiftOp3, vec6, hl0, hl1, hl2, hl3, hl4, hl5, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    at h3_00 h3_01 h3_02 h3_10 h3_11 h3_12 h3_20 h3_21 h3_22 h3_30 h3_31 h3_32 h3_40 h3_41 h3_42 h3_50 h3_51 h3_52
  have hc10 : c 10 = 0 := (mul_eq_zero.mp h3_00).resolve_left h3
  have hc11 : c 11 = 0 := h3_01
  have hc14 : c 14 = 0 := h3_02
  have hc12 : c 12 = 0 := (mul_eq_zero.mp h3_11).resolve_left h2
  have hc15 : c 15 = 0 := h3_12
  have hc13 : c 13 = 0 := (mul_eq_zero.mp h3_21).resolve_left h3
  have hc16 : c 16 = 0 := h3_22
  have hc17 : c 17 = 0 := (mul_eq_zero.mp h3_32).resolve_left h2
  have hc18 : c 18 = 0 := (mul_eq_zero.mp h3_42).resolve_left h2
  have hc19 : c 19 = 0 := (mul_eq_zero.mp h3_52).resolve_left h3
  have hdeg2 : ∀ k : Fin 35, 10 ≤ k.val → c k = 0 := by
    intro k hk
    have : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by
      fin_cases k <;> simp at hk ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> assumption
  have hq_quad : q 4 ≠ 0 ∨ q 6 ≠ 0 ∨ q 9 ≠ 0 := by
    rcases hrk_ge2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  exact degLe2_vanish_sum_eq_zero hp hp5 hrk₁ hrk₂ hq0 hq5 hq7 hq8 hq_quad hq_van₁ hq_van₂ hdeg2 hvan₁₂

end Rank3AndRank2NonCyl

end

end DavenportC53
