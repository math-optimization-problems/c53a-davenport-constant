module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import DavenportC53.J5Core


@[expose] public section

namespace DavenportC53

open Finset BigOperators MvPolynomial

noncomputable section

section ZeroElimAndReducibility

theorem exists_i3_weights_of_zero_mem_span {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {f : ι → Fin 3 → ZMod p} {B : Finset ι}
    (hmem : monLe2Vec (0 : Fin 3 → ZMod p) ∈
      Submodule.span (ZMod p) ((fun i ↦ monLe2Vec (f i)) '' (B : Set ι))) :
    ∃ w : Finset ι → ZMod p,
      (∑ A ∈ B.image ({·}), w A) = 1 ∧
      ∀ α : Fin 3 → ℕ, 1 ≤ (∑ r : Fin 3, α r) → (∑ r : Fin 3, α r) < 3 →
        (∑ A ∈ B.image ({·}), w A * monomEval (∑ x ∈ A, f x) α) = 0 := by
  classical
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  rcases hmem with ⟨l, hl_supp, hl_eq⟩
  let w : Finset ι → ZMod p := fun A ↦
    if h : ∃ i ∈ B, ({i} : Finset ι) = A then l h.choose else 0
  have hw_sing : ∀ i ∈ B, w {i} = l i := by
    intro i hi
    dsimp only [w]
    have hex : ∃ j ∈ B, ({j} : Finset ι) = {i} := ⟨i, hi, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [Finset.singleton_injective hex.choose_spec.2]
  have hlin : ∑ i ∈ B, l i • monLe2Vec (f i) = monLe2Vec (0 : Fin 3 → ZMod p) := by
    rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi; exact hl_supp (Finset.mem_coe.mpr hi)
    · intro i _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
  have hcoord : ∀ k : Fin 10, ∑ i ∈ B, l i * monLe2Vec (f i) k = monLe2Vec (0 : Fin 3 → ZMod p) k := by
    intro k
    have hk := congrFun hlin k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
  refine ⟨w, ?_, ?_⟩
  · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    have h0 := hcoord 0
    have hme0 : ∀ x : Fin 3 → ZMod p, monLe2Vec x 0 = 1 := fun x ↦ by
      simp [monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three]
    simp only [hme0, mul_one] at h0
    rw [Finset.sum_congr rfl fun i hi ↦ hw_sing i hi]
    exact h0
  · intro α h1 hlt
    rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    obtain ⟨k, hk⟩ := exists_monLe2_of_lt3 hlt
    have hk_eq := hcoord k
    have hme_k : ∀ x : Fin 3 → ZMod p, monLe2Vec x k = monomEval x α := fun x ↦ by
      simp only [monLe2Vec, monomEval]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [hk r]
    have hme0 : monLe2Vec (0 : Fin 3 → ZMod p) k = 0 := by
      rw [hme_k]
      have hex : ∃ r : Fin 3, 1 ≤ α r := by
        rw [Fin.sum_univ_three] at h1
        by_contra hall; push Not at hall
        have := hall 0; have := hall 1; have := hall 2; omega
      obtain ⟨r₀, hr₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [zero_pow (by omega : α r₀ ≠ 0)])
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hw_sing i hi, Finset.sum_singleton, ← hme_k]]
    rw [hk_eq, hme0]

theorem card_le_of_union_two_planes {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {f : ι → Fin 3 → ZMod p} {A : Finset ι} (hAs : A.val.map f ≤ s)
    {c₁ c₂ : Fin 4 → ZMod p} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcov : ∀ i ∈ A, evalLe1 c₁ (f i) * evalLe1 c₂ (f i) = 0) :
    A.card ≤ 8 * p - 6 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let A₁ := A.filter (fun i ↦ evalLe1 c₁ (f i) = 0)
  let A₂ := A.filter (fun i ↦ evalLe1 c₂ (f i) = 0)
  have hsub : A ⊆ A₁ ∪ A₂ := by
    intro i hi
    rcases mul_eq_zero.mp (hcov i hi) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h2⟩)
  have hplane_cap : ∀ (c : Fin 4 → ZMod p) (hc : c ≠ 0),
      (A.filter (fun i ↦ evalLe1 c (f i) = 0)).card ≤ 4 * p - 3 := by
    intro c hc
    let P := A.filter (fun i ↦ evalLe1 c (f i) = 0)
    have hPs : P.val.map f ≤ s :=
      le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ A))) hAs
    have hdim := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i ↦ monLe1Vec (f i)) P
    have hcmem : c ∈ LinearMap.ker (evalOn (fun i ↦ monLe1Vec (f i)) P) := by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩
      simpa [evalOn, evalLe1] using (Finset.mem_filter.mp hi).2
    have hge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe1Vec (f i)) P)) := by
      have hsp : Submodule.span (ZMod p) {c} ≤ LinearMap.ker (evalOn (fun i ↦ monLe1Vec (f i)) P) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcmem)
      have hfr := Submodule.finrank_mono hsp
      rwa [finrank_span_singleton hc] at hfr
    exact (card_le_of_vecRank_monLe1_le hp hp3 hno hPs).2.2 (by omega)
  have h1 : A₁.card ≤ 4 * p - 3 := hplane_cap c₁ hc₁
  have h2 : A₂.card ≤ 4 * p - 3 := hplane_cap c₂ hc₂
  have hu : A.card ≤ A₁.card + A₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le A₁ A₂)
  omega

theorem exists_unique_quadric_of_rank9_zero_not_mem {ι : Type*} [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {f : ι → Fin 3 → ZMod p} {A : Finset ι}
    (hrk : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) A = 9)
    (h0 : monLe2Vec (0 : Fin 3 → ZMod p) ∉
      Submodule.span (ZMod p) ((fun i ↦ monLe2Vec (f i)) '' (A : Set ι))) :
    ∃ q : Fin 10 → ZMod p, q 0 = 1 ∧
      (∀ i ∈ A, evalLe2 q (f i) = 0) ∧
      LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) A) = Submodule.span (ZMod p) {q} := by
  classical
  have hdim := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) A
  have hker1 : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) A)) = 1 := by
    omega
  have : Nontrivial (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) A)) :=
    Module.nontrivial_of_finrank_pos (by rw [hker1]; norm_num)
  obtain ⟨⟨q₀, hq₀_ker⟩, hq₀_ne⟩ :=
    exists_ne (0 : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) A))
  have hq₀0 : q₀ ≠ 0 := fun h ↦ hq₀_ne (Subtype.ext h)
  have hq₀_const : q₀ 0 ≠ 0 := by
    intro h0_val
    let S : Submodule (ZMod p) (Fin 10 → ZMod p) :=
      Submodule.span (ZMod p) ((fun i ↦ monLe2Vec (f i)) '' (A : Set ι))
    let φ : (Fin 10 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v ↦ ∑ k : Fin 10, q₀ k * v k
        map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring }
    have hS_le : S ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h := congrFun (LinearMap.mem_ker.mp hq₀_ker) ⟨i, hi⟩
      simpa [φ, evalOn] using h
    have hφ_ne : φ ≠ 0 := by
      intro h0φ
      apply hq₀0; ext k
      have hk := LinearMap.congr_fun h0φ (Pi.single k 1)
      simpa [φ, Pi.single_apply] using hk
    have hrange : LinearMap.range φ = ⊤ := by
      have hle1 : Module.finrank (ZMod p) (LinearMap.range φ) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      have hge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.range φ) := by
        have hex : ∃ v : Fin 10 → ZMod p, φ v ≠ 0 := by
          by_contra hall; push Not at hall; exact hφ_ne (LinearMap.ext hall)
        obtain ⟨v, hv⟩ := hex
        have hsp : Submodule.span (ZMod p) {φ v} ≤ LinearMap.range φ :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨v, rfl⟩)
        have hfr := Submodule.finrank_mono hsp
        rwa [finrank_span_singleton hv] at hfr
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    have hSeq : S = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hS_le (by change vecRank _ A = _; omega)
    apply h0
    change monLe2Vec (0 : Fin 3 → ZMod p) ∈ S
    rw [hSeq, LinearMap.mem_ker]
    change ∑ k : Fin 10, q₀ k * monLe2Vec (0 : Fin 3 → ZMod p) k = 0
    rw [Finset.sum_eq_single (0 : Fin 10)]
    · have hme0 : monLe2Vec (0 : Fin 3 → ZMod p) 0 = 1 := by
        simp [monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three]
      rw [h0_val, zero_mul]
    · intro k _ hk0
      have hzk : monLe2Vec (0 : Fin 3 → ZMod p) k = 0 := by
        fin_cases k
        · exact (hk0 rfl).elim
        all_goals simp [monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three]
      rw [hzk, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  let q : Fin 10 → ZMod p := (q₀ 0)⁻¹ • q₀
  have hq0 : q 0 = 1 := by simp [q, inv_mul_cancel₀ hq₀_const]
  have hq_ker : q ∈ LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) A) :=
    Submodule.smul_mem _ _ hq₀_ker
  have hq_ne : q ≠ 0 := fun h ↦ by
    have := congrFun h 0; rw [hq0] at this; exact one_ne_zero this
  have hker_eq : LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) A) = Submodule.span (ZMod p) {q} := by
    apply (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker))
      (by rw [finrank_span_singleton hq_ne, hker1])).symm
  refine ⟨q, hq0, ?_, hker_eq⟩
  intro i hi
  have h := congrFun (LinearMap.mem_ker.mp hq_ker) ⟨i, hi⟩
  simpa [evalOn, evalLe2] using h

end ZeroElimAndReducibility

section MonomialDeg4

def tripleEq4 : Fin 15 → ℕ × ℕ × ℕ
  | ⟨0, _⟩  => (0, 0, 4)
  | ⟨1, _⟩  => (0, 1, 3)
  | ⟨2, _⟩  => (0, 2, 2)
  | ⟨3, _⟩  => (0, 3, 1)
  | ⟨4, _⟩  => (0, 4, 0)
  | ⟨5, _⟩  => (1, 0, 3)
  | ⟨6, _⟩  => (1, 1, 2)
  | ⟨7, _⟩  => (1, 2, 1)
  | ⟨8, _⟩  => (1, 3, 0)
  | ⟨9, _⟩  => (2, 0, 2)
  | ⟨10, _⟩ => (2, 1, 1)
  | ⟨11, _⟩ => (2, 2, 0)
  | ⟨12, _⟩ => (3, 0, 1)
  | ⟨13, _⟩ => (3, 1, 0)
  | ⟨14, _⟩ => (4, 0, 0)

def tripleLe4 (k : Fin 35) : ℕ × ℕ × ℕ :=
  if h : k.val < 20 then tripleLe3 ⟨k.val, h⟩ else tripleEq4 ⟨k.val - 20, by omega⟩

def monLe4 (k : Fin 35) : Fin 3 →₀ ℕ := tripleToMonom (tripleLe4 k)

def monLe4Vec {p : ℕ} (x : Fin 3 → ZMod p) : Fin 35 → ZMod p :=
  fun k ↦ monomEval x (monLe4 k)

def evalLe4 {p : ℕ} (c : Fin 35 → ZMod p) (x : Fin 3 → ZMod p) : ZMod p :=
  ∑ k : Fin 35, c k * monLe4Vec x k

lemma exists_monLe4_of_lt5 {α : Fin 3 → ℕ} (h : (∑ r : Fin 3, α r) < 5) :
    ∃ k : Fin 35, ∀ r : Fin 3, monLe4 k r = α r := by
  rw [Fin.sum_univ_three] at h
  have ha : α 0 ≤ 4 := by omega
  have hb : α 1 ≤ 4 := by omega
  have hc : α 2 ≤ 4 := by omega
  have hcases : ∀ a b c : ℕ, a + b + c < 5 → ∃ k : Fin 35, tripleLe4 k = (a, b, c) := by
    intro a b c hsum
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | omega
      | (refine ⟨0, rfl⟩) | (refine ⟨1, rfl⟩) | (refine ⟨2, rfl⟩) | (refine ⟨3, rfl⟩)
      | (refine ⟨4, rfl⟩) | (refine ⟨5, rfl⟩) | (refine ⟨6, rfl⟩) | (refine ⟨7, rfl⟩)
      | (refine ⟨8, rfl⟩) | (refine ⟨9, rfl⟩) | (refine ⟨10, rfl⟩) | (refine ⟨11, rfl⟩)
      | (refine ⟨12, rfl⟩) | (refine ⟨13, rfl⟩) | (refine ⟨14, rfl⟩) | (refine ⟨15, rfl⟩)
      | (refine ⟨16, rfl⟩) | (refine ⟨17, rfl⟩) | (refine ⟨18, rfl⟩) | (refine ⟨19, rfl⟩)
      | (refine ⟨20, rfl⟩) | (refine ⟨21, rfl⟩) | (refine ⟨22, rfl⟩) | (refine ⟨23, rfl⟩)
      | (refine ⟨24, rfl⟩) | (refine ⟨25, rfl⟩) | (refine ⟨26, rfl⟩) | (refine ⟨27, rfl⟩)
      | (refine ⟨28, rfl⟩) | (refine ⟨29, rfl⟩) | (refine ⟨30, rfl⟩) | (refine ⟨31, rfl⟩)
      | (refine ⟨32, rfl⟩) | (refine ⟨33, rfl⟩) | (refine ⟨34, rfl⟩)
  obtain ⟨k, hk⟩ := hcases (α 0) (α 1) (α 2) h
  refine ⟨k, fun r ↦ ?_⟩
  simp only [monLe4, tripleToMonom, hk]
  fin_cases r <;> simp

theorem exists_j5_weights_of_zero_mem_span4 {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {f : ι → Fin 3 → ZMod p} {sub : Finset (Finset ι)}
    (hmem : monLe4Vec (0 : Fin 3 → ZMod p) ∈
      Submodule.span (ZMod p) ((fun A ↦ monLe4Vec (∑ x ∈ A, f x)) '' (sub : Set (Finset ι)))) :
    ∃ w : Finset ι → ZMod p,
      (∑ A ∈ sub, w A) = 1 ∧
      ∀ α : Fin 3 → ℕ, 1 ≤ (∑ r : Fin 3, α r) → (∑ r : Fin 3, α r) < 5 →
        (∑ A ∈ sub, w A * monomEval (∑ x ∈ A, f x) α) = 0 := by
  classical
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  rcases hmem with ⟨l, hl_supp, hl_eq⟩
  have hlin : ∑ A ∈ sub, l A • monLe4Vec (∑ x ∈ A, f x) = monLe4Vec (0 : Fin 3 → ZMod p) := by
    rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro A hA; exact hl_supp (Finset.mem_coe.mpr hA)
    · intro A _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
  have hcoord : ∀ k : Fin 35,
      ∑ A ∈ sub, l A * monLe4Vec (∑ x ∈ A, f x) k = monLe4Vec (0 : Fin 3 → ZMod p) k := by
    intro k
    have hk := congrFun hlin k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
  refine ⟨fun A ↦ l A, ?_, ?_⟩
  · have h0 := hcoord 0
    have hme0 : ∀ x : Fin 3 → ZMod p, monLe4Vec x 0 = 1 := fun x ↦ by
      simp [monLe4Vec, monLe4, tripleLe4, tripleLe3, tripleLe2, tripleToMonom, monomEval,
        Fin.prod_univ_three]
    simpa only [hme0, mul_one] using h0
  · intro α h1 hlt
    obtain ⟨k, hk⟩ := exists_monLe4_of_lt5 hlt
    have hk_eq := hcoord k
    have hme_k : ∀ x : Fin 3 → ZMod p, monLe4Vec x k = monomEval x α := fun x ↦ by
      simp only [monLe4Vec, monomEval]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [hk r]
    have hme0 : monLe4Vec (0 : Fin 3 → ZMod p) k = 0 := by
      rw [hme_k]
      have hex : ∃ r : Fin 3, 1 ≤ α r := by
        rw [Fin.sum_univ_three] at h1
        by_contra hall; push Not at hall
        have := hall 0; have := hall 1; have := hall 2; omega
      obtain ⟨r₀, hr₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [zero_pow (by omega : α r₀ ≠ 0)])
    simpa only [← hme_k, hme0] using hk_eq

theorem zero_mem_span4_of_vanish_const {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {g : ι → Fin 3 → ZMod p} {S : Finset ι}
    (hvan : ∀ c : Fin 35 → ZMod p, (∀ i ∈ S, evalLe4 c (g i) = 0) → c 0 = 0) :
    monLe4Vec (0 : Fin 3 → ZMod p) ∈
      Submodule.span (ZMod p) ((fun i ↦ monLe4Vec (g i)) '' (S : Set ι)) := by
  classical
  by_contra hnot
  let V : Submodule (ZMod p) (Fin 35 → ZMod p) :=
    Submodule.span (ZMod p) ((fun i ↦ monLe4Vec (g i)) '' (S : Set ι))
  let vExt : Option S → Fin 35 → ZMod p :=
    fun o ↦ match o with | none => monLe4Vec (0 : Fin 3 → ZMod p) | some i => monLe4Vec (g i.1)
  let vBase : Option S → Fin 35 → ZMod p :=
    fun o ↦ match o with | none => 0 | some i => monLe4Vec (g i.1)
  have hle : LinearMap.ker (evalOn vExt Finset.univ) ≤ LinearMap.ker (evalOn (fun i ↦ monLe4Vec (g i)) S) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    ext ⟨i, hi⟩
    have h := congrFun hc ⟨some ⟨i, hi⟩, Finset.mem_univ _⟩
    simpa [evalOn, vExt] using h
  have hge : LinearMap.ker (evalOn (fun i ↦ monLe4Vec (g i)) S) ≤ LinearMap.ker (evalOn vExt Finset.univ) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    ext ⟨o, _⟩
    cases o with
    | none =>
      have hc0 : c 0 = 0 := hvan c fun i hi ↦ by
        have h := congrFun hc ⟨i, hi⟩
        simpa [evalOn, evalLe4] using h
      change ∑ k : Fin 35, c k * monLe4Vec (0 : Fin 3 → ZMod p) k = 0
      rw [Finset.sum_eq_single (0 : Fin 35)]
      · rw [hc0, zero_mul]
      · intro k _ hk0
        have hzk : monLe4Vec (0 : Fin 3 → ZMod p) k = 0 := by
          fin_cases k
          · exact (hk0 rfl).elim
          all_goals simp [monLe4Vec, monLe4, tripleLe4, tripleLe3, tripleLe2, tripleEq3, tripleEq4,
            tripleToMonom, monomEval, Fin.prod_univ_three]
        rw [hzk, mul_zero]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    | some i =>
      have h := congrFun hc i
      simpa [evalOn, vExt] using h
  have hker_eq := le_antisymm hle hge
  have h1 := vecRank_add_finrank_vanish (p := p) (N := 35) (fun i ↦ monLe4Vec (g i)) S
  have h2 := vecRank_add_finrank_vanish (p := p) (N := 35) vExt Finset.univ
  have hrk_eq : vecRank (K := ZMod p) vExt Finset.univ = vecRank (K := ZMod p) (fun i ↦ monLe4Vec (g i)) S := by
    rw [hker_eq] at h2; omega
  have himg : vExt '' ((Finset.univ : Finset (Option S)) : Set (Option S)) =
      insert (monLe4Vec (0 : Fin 3 → ZMod p)) ((fun i ↦ monLe4Vec (g i)) '' (S : Set ι)) := by
    ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_insert_iff]
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i.1, i.2, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, hi⟩, rfl⟩
  have hV_le : V ≤ Submodule.span (ZMod p) (vExt '' ((Finset.univ : Finset (Option S)) : Set (Option S))) := by
    rw [himg]; exact Submodule.span_mono (Set.subset_insert _ _)
  have hV_eq := Submodule.eq_of_le_of_finrank_eq hV_le hrk_eq.symm
  apply hnot
  change monLe4Vec (0 : Fin 3 → ZMod p) ∈ V
  rw [hV_eq, himg]
  exact Submodule.subset_span (Set.mem_insert _ _)

end MonomialDeg4

section QuadricDiag

theorem exists_diag_linearEquiv_quad3 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (a_xx a_yy a_zz a_xy a_xz a_yz : ZMod p) :
    ∃ (T : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p)) (c₀ c₁ c₂ : ZMod p),
      ∀ u : Fin 3 → ZMod p,
        let v := T u
        a_xx * v 0 ^ 2 + a_yy * v 1 ^ 2 + a_zz * v 2 ^ 2 +
          a_xy * v 0 * v 1 + a_xz * v 0 * v 2 + a_yz * v 1 * v 2 =
        c₀ * u 0 ^ 2 + c₁ * u 1 ^ 2 + c₂ * u 2 ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have diag2 : ∀ (b_yy b_zz b_yz : ZMod p),
      ∃ (S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)) (d₁ d₂ : ZMod p),
        ∀ w : Fin 2 → ZMod p,
          b_yy * (S w 0) ^ 2 + b_zz * (S w 1) ^ 2 + b_yz * (S w 0) * (S w 1) =
            d₁ * w 0 ^ 2 + d₂ * w 1 ^ 2 := by
    intro b_yy b_zz b_yz
    by_cases hy : b_yy ≠ 0
    · let α := b_yz * (2 * b_yy)⁻¹
      have h2y : 2 * b_yy ≠ 0 := mul_ne_zero h2 hy
      let S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
        { toFun := fun w i ↦ if i = 0 then w 0 - α * w 1 else w 1
          invFun := fun w i ↦ if i = 0 then w 0 + α * w 1 else w 1
          map_add' := fun u v ↦ by ext i; (fin_cases i <;> simp); ring
          map_smul' := fun r u ↦ by ext i; (fin_cases i <;> simp); ring
          left_inv := fun u ↦ by ext i; fin_cases i <;> simp
          right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
      refine ⟨S, b_yy, b_zz - b_yy * α ^ 2, fun w ↦ ?_⟩
      have hS0 : S w 0 = w 0 - α * w 1 := by simp [S]
      have hS1 : S w 1 = w 1 := by simp [S]
      rw [hS0, hS1]
      have hmul : 2 * b_yy * α = b_yz := by
        dsimp only [α]; rw [mul_comm b_yz, ← mul_assoc, mul_inv_cancel₀ h2y, one_mul]
      calc b_yy * (w 0 - α * w 1) ^ 2 + b_zz * w 1 ^ 2 + b_yz * (w 0 - α * w 1) * w 1
          = b_yy * w 0 ^ 2 + (b_yz - 2 * b_yy * α) * w 0 * w 1 +
              (b_zz + b_yy * α ^ 2 - b_yz * α) * w 1 ^ 2 := by ring
        _ = b_yy * w 0 ^ 2 + (b_zz - b_yy * α ^ 2) * w 1 ^ 2 := by rw [← hmul]; ring
    · push Not at hy
      by_cases hz : b_zz ≠ 0
      · let α := b_yz * (2 * b_zz)⁻¹
        have h2z : 2 * b_zz ≠ 0 := mul_ne_zero h2 hz
        let S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun w i ↦ if i = 0 then w 0 else w 1 - α * w 0
            invFun := fun w i ↦ if i = 0 then w 0 else w 1 + α * w 0
            map_add' := fun u v ↦ by ext i; (fin_cases i <;> simp); ring
            map_smul' := fun r u ↦ by ext i; (fin_cases i <;> simp); ring
            left_inv := fun u ↦ by ext i; fin_cases i <;> simp
            right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
        refine ⟨S, -(b_zz * α ^ 2), b_zz, fun w ↦ ?_⟩
        have hS0 : S w 0 = w 0 := by simp [S]
        have hS1 : S w 1 = w 1 - α * w 0 := by simp [S]
        rw [hS0, hS1, hy, zero_mul, zero_add]
        have hmul : 2 * b_zz * α = b_yz := by
          dsimp only [α]; rw [mul_comm b_yz, ← mul_assoc, mul_inv_cancel₀ h2z, one_mul]
        calc b_zz * (w 1 - α * w 0) ^ 2 + b_yz * w 0 * (w 1 - α * w 0)
            = (b_zz * α ^ 2 - b_yz * α) * w 0 ^ 2 + b_zz * w 1 ^ 2 +
                (b_yz - 2 * b_zz * α) * w 0 * w 1 := by ring
          _ = -(b_zz * α ^ 2) * w 0 ^ 2 + b_zz * w 1 ^ 2 := by rw [← hmul]; ring
      · push Not at hz
        let S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun w i ↦ if i = 0 then w 0 + w 1 else w 0 - w 1
            invFun := fun w i ↦ if i = 0 then (2 : ZMod p)⁻¹ * (w 0 + w 1) else (2 : ZMod p)⁻¹ * (w 0 - w 1)
            map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring
            left_inv := fun u ↦ by
              ext i; fin_cases i
              · dsimp only; simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
                calc (2 : ZMod p)⁻¹ * (u 0 + u 1 + (u 0 - u 1))
                    = (2 : ZMod p)⁻¹ * 2 * u 0 := by ring
                  _ = u 0 := by rw [inv_mul_cancel₀ h2, one_mul]
              · dsimp only; simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
                calc (2 : ZMod p)⁻¹ * (u 0 + u 1 - (u 0 - u 1))
                    = (2 : ZMod p)⁻¹ * 2 * u 1 := by ring
                  _ = u 1 := by rw [inv_mul_cancel₀ h2, one_mul]
            right_inv := fun u ↦ by
              ext i; fin_cases i
              · dsimp only; simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
                calc (2 : ZMod p)⁻¹ * (u 0 + u 1) + (2 : ZMod p)⁻¹ * (u 0 - u 1)
                    = (2 : ZMod p)⁻¹ * 2 * u 0 := by ring
                  _ = u 0 := by rw [inv_mul_cancel₀ h2, one_mul]
              · dsimp only; simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
                calc (2 : ZMod p)⁻¹ * (u 0 + u 1) - (2 : ZMod p)⁻¹ * (u 0 - u 1)
                    = (2 : ZMod p)⁻¹ * 2 * u 1 := by ring
                  _ = u 1 := by rw [inv_mul_cancel₀ h2, one_mul] }
        refine ⟨S, b_yz, -b_yz, fun w ↦ ?_⟩
        have hS0 : S w 0 = w 0 + w 1 := by simp [S]
        have hS1 : S w 1 = w 0 - w 1 := by simp [S]
        rw [hS0, hS1, hy, hz]; ring
  have diag3_of_xx_ne : ∀ (b_xx b_yy b_zz b_xy b_xz b_yz : ZMod p), b_xx ≠ 0 →
      ∃ (T : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p)) (c₀ c₁ c₂ : ZMod p),
        ∀ u : Fin 3 → ZMod p,
          let v := T u
          b_xx * v 0 ^ 2 + b_yy * v 1 ^ 2 + b_zz * v 2 ^ 2 +
            b_xy * v 0 * v 1 + b_xz * v 0 * v 2 + b_yz * v 1 * v 2 =
          c₀ * u 0 ^ 2 + c₁ * u 1 ^ 2 + c₂ * u 2 ^ 2 := by
    intro b_xx b_yy b_zz b_xy b_xz b_yz hxx
    have h2x : 2 * b_xx ≠ 0 := mul_ne_zero h2 hxx
    let α := b_xy * (2 * b_xx)⁻¹
    let β := b_xz * (2 * b_xx)⁻¹
    let T1 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
      { toFun := fun u i ↦ if i = 0 then u 0 - α * u 1 - β * u 2 else u i
        invFun := fun u i ↦ if i = 0 then u 0 + α * u 1 + β * u 2 else u i
        map_add' := fun u v ↦ by ext i; (fin_cases i <;> simp); ring
        map_smul' := fun r u ↦ by ext i; (fin_cases i <;> simp); ring
        left_inv := fun u ↦ by ext i; (fin_cases i <;> simp); ring
        right_inv := fun u ↦ by ext i; (fin_cases i <;> simp); ring }
    obtain ⟨S, d₁, d₂, hS⟩ := diag2 (b_yy - b_xx * α ^ 2) (b_zz - b_xx * β ^ 2) (b_yz - 2 * b_xx * α * β)
    let T2 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
      { toFun := fun u i ↦
          if i = 0 then u 0
          else if i = 1 then S (fun j ↦ if j = 0 then u 1 else u 2) 0
          else S (fun j ↦ if j = 0 then u 1 else u 2) 1
        invFun := fun u i ↦
          if i = 0 then u 0
          else if i = 1 then S.symm (fun j ↦ if j = 0 then u 1 else u 2) 0
          else S.symm (fun j ↦ if j = 0 then u 1 else u 2) 1
        map_add' := fun u v ↦ by
          have hpair : (fun j : Fin 2 ↦ if j = 0 then (u + v) 1 else (u + v) 2) =
              (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) + (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) := by
            ext j; fin_cases j <;> simp
          ext i; fin_cases i
          · simp
          · change S (fun j : Fin 2 ↦ if j = 0 then (u + v) 1 else (u + v) 2) 0 =
              S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 0 +
              S (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) 0
            rw [hpair, map_add, Pi.add_apply]
          · change S (fun j : Fin 2 ↦ if j = 0 then (u + v) 1 else (u + v) 2) 1 =
              S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 1 +
              S (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) 1
            rw [hpair, map_add, Pi.add_apply]
        map_smul' := fun r u ↦ by
          have hpair : (fun j : Fin 2 ↦ if j = 0 then (r • u) 1 else (r • u) 2) =
              r • (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) := by
            ext j; fin_cases j <;> simp
          ext i; fin_cases i
          · simp
          · change S (fun j : Fin 2 ↦ if j = 0 then (r • u) 1 else (r • u) 2) 0 =
              r • S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 0
            rw [hpair, map_smul, Pi.smul_apply]
          · change S (fun j : Fin 2 ↦ if j = 0 then (r • u) 1 else (r • u) 2) 1 =
              r • S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 1
            rw [hpair, map_smul, Pi.smul_apply]
        left_inv := fun u ↦ by
          ext i; fin_cases i
          · simp
          · have : (fun j : Fin 2 ↦ if j = 0 then S (fun j ↦ if j = 0 then u 1 else u 2) 0
                else S (fun j ↦ if j = 0 then u 1 else u 2) 1) = S (fun j ↦ if j = 0 then u 1 else u 2) := by
              ext j; fin_cases j <;> simp
            simp [this]
          · have : (fun j : Fin 2 ↦ if j = 0 then S (fun j ↦ if j = 0 then u 1 else u 2) 0
                else S (fun j ↦ if j = 0 then u 1 else u 2) 1) = S (fun j ↦ if j = 0 then u 1 else u 2) := by
              ext j; fin_cases j <;> simp
            simp [this]
        right_inv := fun u ↦ by
          ext i; fin_cases i
          · simp
          · have : (fun j : Fin 2 ↦ if j = 0 then S.symm (fun j ↦ if j = 0 then u 1 else u 2) 0
                else S.symm (fun j ↦ if j = 0 then u 1 else u 2) 1) = S.symm (fun j ↦ if j = 0 then u 1 else u 2) := by
              ext j; fin_cases j <;> simp
            simp [this]
          · have : (fun j : Fin 2 ↦ if j = 0 then S.symm (fun j ↦ if j = 0 then u 1 else u 2) 0
                else S.symm (fun j ↦ if j = 0 then u 1 else u 2) 1) = S.symm (fun j ↦ if j = 0 then u 1 else u 2) := by
              ext j; fin_cases j <;> simp
            simp [this] }
    refine ⟨T2.trans T1, b_xx, d₁, d₂, fun u ↦ ?_⟩
    have hα : 2 * b_xx * α = b_xy := by
      dsimp only [α]; rw [mul_comm b_xy, ← mul_assoc, mul_inv_cancel₀ h2x, one_mul]
    have hβ : 2 * b_xx * β = b_xz := by
      dsimp only [β]; rw [mul_comm b_xz, ← mul_assoc, mul_inv_cancel₀ h2x, one_mul]
    set w : Fin 2 → ZMod p := fun j ↦ if j = 0 then u 1 else u 2
    have hv0 : (T2.trans T1) u 0 = u 0 - α * S w 0 - β * S w 1 := by
      simp [T1, T2, w]
    have hv1 : (T2.trans T1) u 1 = S w 0 := by simp [T1, T2, w]
    have hv2 : (T2.trans T1) u 2 = S w 1 := by simp [T1, T2, w]
    dsimp only
    rw [hv0, hv1, hv2]
    have hstep1 :
        b_xx * (u 0 - α * S w 0 - β * S w 1) ^ 2 + b_yy * S w 0 ^ 2 + b_zz * S w 1 ^ 2 +
          b_xy * (u 0 - α * S w 0 - β * S w 1) * S w 0 +
          b_xz * (u 0 - α * S w 0 - β * S w 1) * S w 1 + b_yz * S w 0 * S w 1 =
        b_xx * u 0 ^ 2 +
          ((b_yy - b_xx * α ^ 2) * S w 0 ^ 2 + (b_zz - b_xx * β ^ 2) * S w 1 ^ 2 +
            (b_yz - 2 * b_xx * α * β) * S w 0 * S w 1) := by
      calc b_xx * (u 0 - α * S w 0 - β * S w 1) ^ 2 + b_yy * S w 0 ^ 2 + b_zz * S w 1 ^ 2 +
            b_xy * (u 0 - α * S w 0 - β * S w 1) * S w 0 +
            b_xz * (u 0 - α * S w 0 - β * S w 1) * S w 1 + b_yz * S w 0 * S w 1
          = b_xx * u 0 ^ 2 + (b_xy - 2 * b_xx * α) * u 0 * S w 0 +
              (b_xz - 2 * b_xx * β) * u 0 * S w 1 +
              (b_yy + b_xx * α ^ 2 - b_xy * α) * S w 0 ^ 2 +
              (b_zz + b_xx * β ^ 2 - b_xz * β) * S w 1 ^ 2 +
              (b_yz + 2 * b_xx * α * β - b_xy * β - b_xz * α) * S w 0 * S w 1 := by ring
        _ = b_xx * u 0 ^ 2 +
              ((b_yy - b_xx * α ^ 2) * S w 0 ^ 2 + (b_zz - b_xx * β ^ 2) * S w 1 ^ 2 +
                (b_yz - 2 * b_xx * α * β) * S w 0 * S w 1) := by rw [← hα, ← hβ]; ring
    rw [hstep1, hS w]
    have hw0 : w 0 = u 1 := by simp [w]
    have hw1 : w 1 = u 2 := by simp [w]
    rw [hw0, hw1]; ring
  by_cases hxx : a_xx ≠ 0
  · exact diag3_of_xx_ne a_xx a_yy a_zz a_xy a_xz a_yz hxx
  · push Not at hxx
    by_cases hyy : a_yy ≠ 0
    ·
      let P01 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
        LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (Equiv.swap (0 : Fin 3) 1)
      obtain ⟨T, c₀, c₁, c₂, hT⟩ := diag3_of_xx_ne a_yy 0 a_zz a_xy a_yz a_xz hyy
      refine ⟨T.trans P01, c₀, c₁, c₂, fun u ↦ ?_⟩
      dsimp only
      have h0 : (T.trans P01) u 0 = T u 1 := by simp [P01, LinearEquiv.funCongrLeft]
      have h1 : (T.trans P01) u 1 = T u 0 := by simp [P01, LinearEquiv.funCongrLeft]
      have h2' : (T.trans P01) u 2 = T u 2 := by
        change T u (Equiv.swap (0 : Fin 3) 1 2) = T u 2
        have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        rw [hsw]
      rw [h0, h1, h2', hxx]
      have hTu := hT u
      dsimp only at hTu
      calc 0 * T u 1 ^ 2 + a_yy * T u 0 ^ 2 + a_zz * T u 2 ^ 2 +
              a_xy * T u 1 * T u 0 + a_xz * T u 1 * T u 2 + a_yz * T u 0 * T u 2
          = a_yy * T u 0 ^ 2 + 0 * T u 1 ^ 2 + a_zz * T u 2 ^ 2 +
              a_xy * T u 0 * T u 1 + a_yz * T u 0 * T u 2 + a_xz * T u 1 * T u 2 := by ring
        _ = c₀ * u 0 ^ 2 + c₁ * u 1 ^ 2 + c₂ * u 2 ^ 2 := hTu
    · push Not at hyy
      by_cases hzz : a_zz ≠ 0
      · let P02 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
          LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (Equiv.swap (0 : Fin 3) 2)
        obtain ⟨T, c₀, c₁, c₂, hT⟩ := diag3_of_xx_ne a_zz 0 0 a_yz a_xz a_xy hzz
        refine ⟨T.trans P02, c₀, c₁, c₂, fun u ↦ ?_⟩
        dsimp only
        have h0 : (T.trans P02) u 0 = T u 2 := by simp [P02, LinearEquiv.funCongrLeft]
        have h1 : (T.trans P02) u 1 = T u 1 := by
          change T u (Equiv.swap (0 : Fin 3) 2 1) = T u 1
          have hsw : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          rw [hsw]
        have h2' : (T.trans P02) u 2 = T u 0 := by simp [P02, LinearEquiv.funCongrLeft]
        rw [h0, h1, h2', hxx, hyy]
        have hTu := hT u
        dsimp only at hTu
        calc 0 * T u 2 ^ 2 + 0 * T u 1 ^ 2 + a_zz * T u 0 ^ 2 +
                a_xy * T u 2 * T u 1 + a_xz * T u 2 * T u 0 + a_yz * T u 1 * T u 0
            = a_zz * T u 0 ^ 2 + 0 * T u 1 ^ 2 + 0 * T u 2 ^ 2 +
                a_yz * T u 0 * T u 1 + a_xz * T u 0 * T u 2 + a_xy * T u 1 * T u 2 := by ring
          _ = c₀ * u 0 ^ 2 + c₁ * u 1 ^ 2 + c₂ * u 2 ^ 2 := hTu
      · push Not at hzz
        by_cases hxy : a_xy ≠ 0
        ·
          let Sh : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
            { toFun := fun u i ↦ if i = 1 then u 0 + u 1 else u i
              invFun := fun u i ↦ if i = 1 then u 1 - u 0 else u i
              map_add' := fun u v ↦ by ext i; (fin_cases i <;> simp); ring
              map_smul' := fun r u ↦ by ext i; (fin_cases i <;> simp); ring
              left_inv := fun u ↦ by ext i; fin_cases i <;> simp
              right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
          obtain ⟨T, c₀, c₁, c₂, hT⟩ := diag3_of_xx_ne a_xy 0 0 a_xy (a_xz + a_yz) a_yz hxy
          refine ⟨T.trans Sh, c₀, c₁, c₂, fun u ↦ ?_⟩
          dsimp only
          have h0 : (T.trans Sh) u 0 = T u 0 := by simp [Sh]
          have h1 : (T.trans Sh) u 1 = T u 0 + T u 1 := by simp [Sh]
          have h2' : (T.trans Sh) u 2 = T u 2 := by simp [Sh]
          rw [h0, h1, h2', hxx, hyy, hzz]
          have hTu := hT u; dsimp only at hTu
          calc 0 * T u 0 ^ 2 + 0 * (T u 0 + T u 1) ^ 2 + 0 * T u 2 ^ 2 +
                  a_xy * T u 0 * (T u 0 + T u 1) + a_xz * T u 0 * T u 2 + a_yz * (T u 0 + T u 1) * T u 2
              = a_xy * T u 0 ^ 2 + 0 * T u 1 ^ 2 + 0 * T u 2 ^ 2 +
                  a_xy * T u 0 * T u 1 + (a_xz + a_yz) * T u 0 * T u 2 + a_yz * T u 1 * T u 2 := by ring
            _ = c₀ * u 0 ^ 2 + c₁ * u 1 ^ 2 + c₂ * u 2 ^ 2 := hTu
        · push Not at hxy
          by_cases hxz : a_xz ≠ 0
          · let Sh : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
              { toFun := fun u i ↦ if i = 2 then u 0 + u 2 else u i
                invFun := fun u i ↦ if i = 2 then u 2 - u 0 else u i
                map_add' := fun u v ↦ by ext i; (fin_cases i <;> simp); ring
                map_smul' := fun r u ↦ by ext i; (fin_cases i <;> simp); ring
                left_inv := fun u ↦ by ext i; fin_cases i <;> simp
                right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
            obtain ⟨T, c₀, c₁, c₂, hT⟩ := diag3_of_xx_ne a_xz 0 0 a_yz a_xz a_yz hxz
            refine ⟨T.trans Sh, c₀, c₁, c₂, fun u ↦ ?_⟩
            dsimp only
            have h0 : (T.trans Sh) u 0 = T u 0 := by simp [Sh]
            have h1 : (T.trans Sh) u 1 = T u 1 := by simp [Sh]
            have h2' : (T.trans Sh) u 2 = T u 0 + T u 2 := by simp [Sh]
            rw [h0, h1, h2', hxx, hyy, hzz, hxy]
            have hTu := hT u; dsimp only at hTu
            calc 0 * T u 0 ^ 2 + 0 * T u 1 ^ 2 + 0 * (T u 0 + T u 2) ^ 2 +
                    0 * T u 0 * T u 1 + a_xz * T u 0 * (T u 0 + T u 2) + a_yz * T u 1 * (T u 0 + T u 2)
                = a_xz * T u 0 ^ 2 + 0 * T u 1 ^ 2 + 0 * T u 2 ^ 2 +
                    a_yz * T u 0 * T u 1 + a_xz * T u 0 * T u 2 + a_yz * T u 1 * T u 2 := by ring
              _ = c₀ * u 0 ^ 2 + c₁ * u 1 ^ 2 + c₂ * u 2 ^ 2 := hTu
          · push Not at hxz
            obtain ⟨S, d₁, d₂, hS⟩ := diag2 0 0 a_yz
            let T2 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
              { toFun := fun u i ↦
                  if i = 0 then u 0
                  else if i = 1 then S (fun j ↦ if j = 0 then u 1 else u 2) 0
                  else S (fun j ↦ if j = 0 then u 1 else u 2) 1
                invFun := fun u i ↦
                  if i = 0 then u 0
                  else if i = 1 then S.symm (fun j ↦ if j = 0 then u 1 else u 2) 0
                  else S.symm (fun j ↦ if j = 0 then u 1 else u 2) 1
                map_add' := fun u v ↦ by
                  have hpair : (fun j : Fin 2 ↦ if j = 0 then (u + v) 1 else (u + v) 2) =
                      (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) + (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) := by
                    ext j; fin_cases j <;> simp
                  ext i; fin_cases i
                  · simp
                  · change S (fun j : Fin 2 ↦ if j = 0 then (u + v) 1 else (u + v) 2) 0 =
                      S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 0 +
                      S (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) 0
                    rw [hpair, map_add, Pi.add_apply]
                  · change S (fun j : Fin 2 ↦ if j = 0 then (u + v) 1 else (u + v) 2) 1 =
                      S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 1 +
                      S (fun j : Fin 2 ↦ if j = 0 then v 1 else v 2) 1
                    rw [hpair, map_add, Pi.add_apply]
                map_smul' := fun r u ↦ by
                  have hpair : (fun j : Fin 2 ↦ if j = 0 then (r • u) 1 else (r • u) 2) =
                      r • (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) := by
                    ext j; fin_cases j <;> simp
                  ext i; fin_cases i
                  · simp
                  · change S (fun j : Fin 2 ↦ if j = 0 then (r • u) 1 else (r • u) 2) 0 =
                      r • S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 0
                    rw [hpair, map_smul, Pi.smul_apply]
                  · change S (fun j : Fin 2 ↦ if j = 0 then (r • u) 1 else (r • u) 2) 1 =
                      r • S (fun j : Fin 2 ↦ if j = 0 then u 1 else u 2) 1
                    rw [hpair, map_smul, Pi.smul_apply]
                left_inv := fun u ↦ by
                  ext i; fin_cases i
                  · simp
                  · have : (fun j : Fin 2 ↦ if j = 0 then S (fun j ↦ if j = 0 then u 1 else u 2) 0
                        else S (fun j ↦ if j = 0 then u 1 else u 2) 1) = S (fun j ↦ if j = 0 then u 1 else u 2) := by
                      ext j; fin_cases j <;> simp
                    simp [this]
                  · have : (fun j : Fin 2 ↦ if j = 0 then S (fun j ↦ if j = 0 then u 1 else u 2) 0
                        else S (fun j ↦ if j = 0 then u 1 else u 2) 1) = S (fun j ↦ if j = 0 then u 1 else u 2) := by
                      ext j; fin_cases j <;> simp
                    simp [this]
                right_inv := fun u ↦ by
                  ext i; fin_cases i
                  · simp
                  · have : (fun j : Fin 2 ↦ if j = 0 then S.symm (fun j ↦ if j = 0 then u 1 else u 2) 0
                        else S.symm (fun j ↦ if j = 0 then u 1 else u 2) 1) = S.symm (fun j ↦ if j = 0 then u 1 else u 2) := by
                      ext j; fin_cases j <;> simp
                    simp [this]
                  · have : (fun j : Fin 2 ↦ if j = 0 then S.symm (fun j ↦ if j = 0 then u 1 else u 2) 0
                        else S.symm (fun j ↦ if j = 0 then u 1 else u 2) 1) = S.symm (fun j ↦ if j = 0 then u 1 else u 2) := by
                      ext j; fin_cases j <;> simp
                    simp [this] }
            refine ⟨T2, 0, d₁, d₂, fun u ↦ ?_⟩
            set w : Fin 2 → ZMod p := fun j ↦ if j = 0 then u 1 else u 2
            dsimp only
            have hv1 : T2 u 1 = S w 0 := by simp [T2, w]
            have hv2 : T2 u 2 = S w 1 := by simp [T2, w]
            rw [hv1, hv2, hxx, hyy, hzz, hxy, hxz]
            have hw := hS w
            simp only [zero_mul, zero_add] at hw ⊢
            rw [hw]
            have hw0 : w 0 = u 1 := by simp [w]
            have hw1 : w 1 = u 2 := by simp [w]
            rw [hw0, hw1]

end QuadricDiag

end

end DavenportC53
