module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import DavenportC53.J5Rank9Quadric


@[expose] public section

namespace DavenportC53

open Finset BigOperators MvPolynomial

noncomputable section

section LinearPullback

variable {p : ℕ}

private def vec10' {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : Fin 10 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7 | ⟨8, _⟩ => a8 | ⟨9, _⟩ => a9

private lemma sum_fin10' {R : Type*} [AddCommMonoid R] (g : Fin 10 → R) :
    (∑ k : Fin 10, g k) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  have huniv : (Finset.univ : Finset (Fin 10)) =
      (List.finRange 10).toFinset := by decide
  rw [huniv, List.sum_toFinset _ (List.nodup_finRange 10)]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_assoc]
  rfl

private lemma evalLe2_eq' (q : Fin 10 → ZMod p) (u : Fin 3 → ZMod p) :
    evalLe2 q u =
      q 0 + q 1 * u 2 + q 2 * u 1 + q 3 * u 0 +
      q 4 * (u 2) ^ 2 + q 5 * (u 1 * u 2) + q 6 * (u 1) ^ 2 +
      q 7 * (u 0 * u 2) + q 8 * (u 0 * u 1) + q 9 * (u 0) ^ 2 := by
  unfold evalLe2
  rw [sum_fin10']
  simp only [monLe2Vec, monLe2, tripleLe2, tripleToMonom, expVec3, monomEval, Fin.prod_univ_three,
    Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_add, add_zero, pow_zero, pow_one, one_mul, mul_one]

private lemma evalLe4_zero' (c : Fin 35 → ZMod p) : evalLe4 c 0 = c 0 := by
  unfold evalLe4
  rw [Finset.sum_eq_single (0 : Fin 35)]
  · simp [monLe4Vec, monLe4, tripleLe4, tripleLe3, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three]
  · intro k _ hk0
    have hzk : monLe4Vec (0 : Fin 3 → ZMod p) k = 0 := by
      have hpos : 0 < (tripleLe4 k).1 ∨ 0 < (tripleLe4 k).2.1 ∨ 0 < (tripleLe4 k).2.2 := by
        have hdec : ∀ a : Fin 35, a ≠ 0 → 0 < (tripleLe4 a).1 ∨ 0 < (tripleLe4 a).2.1 ∨ 0 < (tripleLe4 a).2.2 := by
          decide
        exact hdec k hk0
      simp only [monLe4Vec, monLe4, tripleToMonom, expVec3, monomEval, Fin.prod_univ_three,
        Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_add, add_zero, Pi.zero_apply]
      rcases hpos with h | h | h
      · rw [zero_pow (Nat.ne_of_gt h)]; simp
      · rw [zero_pow (Nat.ne_of_gt h)]; simp
      · rw [zero_pow (Nat.ne_of_gt h)]; simp
    rw [hzk, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma totalDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (ZMod p)) (N : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ N) :
    (∑ i ∈ s, f i).totalDegree ≤ N := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (ZMod p)) (N : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ N i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, N i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (Nat.add_le_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

def linSubstAlgHom (T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p)) :
    MvPolynomial (Fin 3) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 3) (ZMod p) :=
  MvPolynomial.aeval fun r ↦ ∑ s : Fin 3, MvPolynomial.C (T (Pi.single s 1) r) * MvPolynomial.X s

lemma eval_linSubstAlgHom (T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p))
    (P : MvPolynomial (Fin 3) (ZMod p)) (u : Fin 3 → ZMod p) :
    MvPolynomial.eval u (linSubstAlgHom T P) = MvPolynomial.eval (T u) P := by
  have heq : (MvPolynomial.aeval u).comp (linSubstAlgHom T) = MvPolynomial.aeval (T u) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, linSubstAlgHom, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C]
    have hu : u = ∑ s : Fin 3, u s • Pi.single s (1 : ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hP := AlgHom.congr_fun heq P
  have haev : ∀ (v : Fin 3 → ZMod p) (Q : MvPolynomial (Fin 3) (ZMod p)),
      MvPolynomial.aeval v Q = MvPolynomial.eval v Q := fun _ _ ↦ rfl
  simpa [AlgHom.comp_apply, haev] using hP

lemma linSubstAlgHom_comp (T₁ T₂ : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p)) :
    (linSubstAlgHom T₂).comp (linSubstAlgHom T₁) = linSubstAlgHom (T₁.comp T₂) := by
  apply MvPolynomial.algHom_ext
  intro r
  simp only [AlgHom.comp_apply, linSubstAlgHom, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    map_sum, map_mul, MvPolynomial.algebraMap_eq]
  change ∑ s : Fin 3, MvPolynomial.C (T₁ (Pi.single s 1) r) *
      (∑ t : Fin 3, MvPolynomial.C (T₂ (Pi.single t 1) s) * MvPolynomial.X t) =
    ∑ t : Fin 3, MvPolynomial.C (T₁ (T₂ (Pi.single t 1)) r) * MvPolynomial.X t
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcoeff : T₁ (T₂ (Pi.single t 1)) r =
      ∑ s : Fin 3, T₁ (Pi.single s 1) r * T₂ (Pi.single t 1) s := by
    have hv : T₂ (Pi.single t 1) = ∑ s : Fin 3, (T₂ (Pi.single t 1) s) • Pi.single s (1 : ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hcoeff, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, mul_assoc]

lemma linSubstAlgHom_id :
    linSubstAlgHom (LinearMap.id : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p)) =
      AlgHom.id (ZMod p) (MvPolynomial (Fin 3) (ZMod p)) := by
  apply MvPolynomial.algHom_ext
  intro r
  simp [linSubstAlgHom, Pi.single_apply]

lemma totalDegree_linSubstAlgHom_le (T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p))
    (P : MvPolynomial (Fin 3) (ZMod p)) :
    (linSubstAlgHom T P).totalDegree ≤ P.totalDegree := by
  rw [linSubstAlgHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine totalDegree_sum_le P.support _ P.totalDegree fun d hd ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (totalDegree_prod_le Finset.univ _ (fun r ↦ d r) fun r _ ↦ ?_) ?_
  · refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hlin : (∑ s : Fin 3, MvPolynomial.C (T (Pi.single s 1) r) * MvPolynomial.X s).totalDegree ≤ 1 := by
      refine totalDegree_sum_le Finset.univ _ 1 fun s _ ↦ ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
      exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
    exact le_trans (Nat.mul_le_mul_left (d r) hlin) (by omega)
  · have hsum : ∑ r : Fin 3, d r = d.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [hsum]
    exact MvPolynomial.le_totalDegree hd

lemma evalLe2_eq_mvpoly (c : Fin 10 → ZMod p) (u : Fin 3 → ZMod p) :
    evalLe2 c u = MvPolynomial.eval u
      (∑ k : Fin 10, MvPolynomial.C (c k) * MvPolynomial.monomial (monLe2 k) 1) := by
  simp only [evalLe2, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
    monLe2Vec, monomEval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

lemma evalLe4_eq_mvpoly (c : Fin 35 → ZMod p) (u : Fin 3 → ZMod p) :
    evalLe4 c u = MvPolynomial.eval u
      (∑ k : Fin 35, MvPolynomial.C (c k) * MvPolynomial.monomial (monLe4 k) 1) := by
  simp only [evalLe4, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
    monLe4Vec, monomEval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private lemma monLe2_injective : Function.Injective monLe2 := by
  intro i j h
  have h0 : monLe2 i 0 = monLe2 j 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : monLe2 i 1 = monLe2 j 1 := congrFun (congrArg DFunLike.coe h) 1
  have h2 : monLe2 i 2 = monLe2 j 2 := congrFun (congrArg DFunLike.coe h) 2
  have htr : tripleLe2 i = tripleLe2 j := by
    simp only [monLe2, tripleToMonom, expVec3, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hdec : ∀ a b : Fin 10, tripleLe2 a = tripleLe2 b → a = b := by decide
  exact hdec i j htr

private lemma monLe4_injective : Function.Injective monLe4 := by
  intro i j h
  have h0 : monLe4 i 0 = monLe4 j 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : monLe4 i 1 = monLe4 j 1 := congrFun (congrArg DFunLike.coe h) 1
  have h2 : monLe4 i 2 = monLe4 j 2 := congrFun (congrArg DFunLike.coe h) 2
  have htr : tripleLe4 i = tripleLe4 j := by
    simp only [monLe4, tripleToMonom, expVec3, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hdec : ∀ a b : Fin 35, tripleLe4 a = tripleLe4 b → a = b := by decide
  exact hdec i j htr

private lemma monLe2_sum_le2 (k : Fin 10) : (monLe2 k).sum (fun _ e ↦ e) ≤ 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [monLe2, tripleToMonom, expVec3, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
  have hdec : ∀ a : Fin 10, (tripleLe2 a).1 + (tripleLe2 a).2.1 + (tripleLe2 a).2.2 ≤ 2 := by decide
  exact hdec k

private lemma monLe4_sum_le4 (k : Fin 35) : (monLe4 k).sum (fun _ e ↦ e) ≤ 4 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [monLe4, tripleToMonom, expVec3, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
  have hdec : ∀ a : Fin 35, (tripleLe4 a).1 + (tripleLe4 a).2.1 + (tripleLe4 a).2.2 ≤ 4 := by decide
  exact hdec k

def pullLe2 (T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p)) :
    (Fin 10 → ZMod p) →ₗ[ZMod p] (Fin 10 → ZMod p) where
  toFun c k :=
    (linSubstAlgHom T (∑ j : Fin 10, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe2 j) 1)).coeff (monLe2 k)
  map_add' c₁ c₂ := by
    ext k; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext k
    have hsm : (∑ j : Fin 10, MvPolynomial.C ((a • c) j) * MvPolynomial.monomial (monLe2 j) 1) =
        a • (∑ j : Fin 10, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe2 j) 1) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul, mul_assoc]
    change (linSubstAlgHom T (∑ j : Fin 10, MvPolynomial.C ((a • c) j) * MvPolynomial.monomial (monLe2 j) 1)).coeff (monLe2 k) =
      a * (linSubstAlgHom T (∑ j : Fin 10, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe2 j) 1)).coeff (monLe2 k)
    rw [hsm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]

lemma mvpoly_eq_sum_monLe2 {P : MvPolynomial (Fin 3) (ZMod p)} (hdeg : P.totalDegree ≤ 2) :
    P = ∑ k : Fin 10, MvPolynomial.C (P.coeff (monLe2 k)) * MvPolynomial.monomial (monLe2 k) 1 := by
  classical
  symm
  calc ∑ k : Fin 10, MvPolynomial.C (P.coeff (monLe2 k)) * MvPolynomial.monomial (monLe2 k) 1
      = ∑ k : Fin 10, MvPolynomial.monomial (monLe2 k) (P.coeff (monLe2 k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
    _ = ∑ d ∈ Finset.univ.image monLe2, MvPolynomial.monomial d (P.coeff d) := by
        rw [Finset.sum_image (f := fun d ↦ MvPolynomial.monomial d (P.coeff d))
          (fun _ _ _ _ h ↦ monLe2_injective h)]
    _ = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro d hd
          have hle := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
          obtain ⟨k, hk⟩ := exists_monLe2_of_lt3 (α := fun r ↦ d r) (by omega)
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Finsupp.ext hk⟩
        · intro d _ hnot
          rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
    _ = P := P.as_sum.symm

lemma mvpoly_eq_sum_monLe4 {P : MvPolynomial (Fin 3) (ZMod p)} (hdeg : P.totalDegree ≤ 4) :
    P = ∑ k : Fin 35, MvPolynomial.C (P.coeff (monLe4 k)) * MvPolynomial.monomial (monLe4 k) 1 := by
  classical
  symm
  calc ∑ k : Fin 35, MvPolynomial.C (P.coeff (monLe4 k)) * MvPolynomial.monomial (monLe4 k) 1
      = ∑ k : Fin 35, MvPolynomial.monomial (monLe4 k) (P.coeff (monLe4 k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
    _ = ∑ d ∈ Finset.univ.image monLe4, MvPolynomial.monomial d (P.coeff d) := by
        rw [Finset.sum_image (f := fun d ↦ MvPolynomial.monomial d (P.coeff d))
          (fun _ _ _ _ h ↦ monLe4_injective h)]
    _ = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro d hd
          have hle := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
          obtain ⟨k, hk⟩ := exists_monLe4_of_lt5 (α := fun r ↦ d r) (by omega)
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Finsupp.ext hk⟩
        · intro d _ hnot
          rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
    _ = P := P.as_sum.symm

lemma evalLe2_pullLe2 (T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p))
    (c : Fin 10 → ZMod p) (u : Fin 3 → ZMod p) :
    evalLe2 (pullLe2 T c) u = evalLe2 c (T u) := by
  set P := ∑ j : Fin 10, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe2 j) 1
  have hPdeg : P.totalDegree ≤ 2 := by
    refine totalDegree_sum_le Finset.univ _ 2 fun j _ ↦ ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
    exact le_trans (MvPolynomial.totalDegree_monomial_le (monLe2 j) (c j)) (monLe2_sum_le2 j)
  have hQdeg : (linSubstAlgHom T P).totalDegree ≤ 2 := le_trans (totalDegree_linSubstAlgHom_le T P) hPdeg
  have hQeq : ∑ k : Fin 10, MvPolynomial.C (pullLe2 T c k) * MvPolynomial.monomial (monLe2 k) 1 =
      linSubstAlgHom T P := by
    have hpk : ∀ k : Fin 10, pullLe2 T c k = (linSubstAlgHom T P).coeff (monLe2 k) := fun _ ↦ rfl
    simp_rw [hpk]
    exact (mvpoly_eq_sum_monLe2 hQdeg).symm
  rw [evalLe2_eq_mvpoly (pullLe2 T c) u, evalLe2_eq_mvpoly c (T u), ← eval_linSubstAlgHom T P u, hQeq]

lemma pullLe2_comp (T₁ T₂ : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p)) (c : Fin 10 → ZMod p) :
    pullLe2 T₂ (pullLe2 T₁ c) = pullLe2 (T₁.comp T₂) c := by
  ext k
  set P := ∑ j : Fin 10, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe2 j) 1
  have hPdeg : P.totalDegree ≤ 2 := by
    refine totalDegree_sum_le Finset.univ _ 2 fun j _ ↦ ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
    exact le_trans (MvPolynomial.totalDegree_monomial_le (monLe2 j) (c j)) (monLe2_sum_le2 j)
  have hQdeg : (linSubstAlgHom T₁ P).totalDegree ≤ 2 := le_trans (totalDegree_linSubstAlgHom_le T₁ P) hPdeg
  change (linSubstAlgHom T₂ (∑ j : Fin 10, MvPolynomial.C ((linSubstAlgHom T₁ P).coeff (monLe2 j)) *
      MvPolynomial.monomial (monLe2 j) 1)).coeff (monLe2 k) =
    (linSubstAlgHom (T₁.comp T₂) P).coeff (monLe2 k)
  rw [← mvpoly_eq_sum_monLe2 hQdeg]
  have hc := AlgHom.congr_fun (linSubstAlgHom_comp T₁ T₂) P
  simpa [AlgHom.comp_apply] using congrArg (fun Q ↦ Q.coeff (monLe2 k)) hc

lemma pullLe2_id (c : Fin 10 → ZMod p) :
    pullLe2 (LinearMap.id : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p)) c = c := by
  ext k
  change (linSubstAlgHom LinearMap.id
      (∑ j : Fin 10, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe2 j) 1)).coeff (monLe2 k) = c k
  rw [linSubstAlgHom_id, AlgHom.id_apply, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single k]
  · simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  · intro j _ hjk
    simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
      (show monLe2 j ≠ monLe2 k from fun h ↦ hjk (monLe2_injective h))]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma exists_evalLe4_comp_linear (T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p))
    (c : Fin 35 → ZMod p) :
    ∃ c' : Fin 35 → ZMod p, (∀ u : Fin 3 → ZMod p, evalLe4 c' u = evalLe4 c (T u)) ∧ c' 0 = c 0 := by
  set P := ∑ j : Fin 35, MvPolynomial.C (c j) * MvPolynomial.monomial (monLe4 j) 1
  have hPdeg : P.totalDegree ≤ 4 := by
    refine totalDegree_sum_le Finset.univ _ 4 fun j _ ↦ ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
    exact le_trans (MvPolynomial.totalDegree_monomial_le (monLe4 j) (c j)) (monLe4_sum_le4 j)
  have hQdeg : (linSubstAlgHom T P).totalDegree ≤ 4 := le_trans (totalDegree_linSubstAlgHom_le T P) hPdeg
  let c' : Fin 35 → ZMod p := fun k ↦ (linSubstAlgHom T P).coeff (monLe4 k)
  have hev : ∀ u : Fin 3 → ZMod p, evalLe4 c' u = evalLe4 c (T u) := by
    intro u
    rw [evalLe4_eq_mvpoly c' u, evalLe4_eq_mvpoly c (T u), ← eval_linSubstAlgHom T P u]
    congr 1
    exact (mvpoly_eq_sum_monLe4 hQdeg).symm
  refine ⟨c', hev, ?_⟩
  have h0 := hev 0
  rw [map_zero, evalLe4_zero', evalLe4_zero'] at h0
  exact h0

lemma vecRank_monLe2_comp_linearEquiv {ι : Type*} [DecidableEq ι] [Fact p.Prime]
    (T : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p))
    (f : ι → Fin 3 → ZMod p) (B : Finset ι) :
    vecRank (K := ZMod p) (fun i ↦ monLe2Vec (T.symm (f i))) B =
      vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B := by
  have hdim1 := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (f i)) B
  have hdim2 := vecRank_add_finrank_vanish (p := p) (N := 10) (fun i ↦ monLe2Vec (T.symm (f i))) B
  let e : (Fin 10 → ZMod p) ≃ₗ[ZMod p] (Fin 10 → ZMod p) :=
    { toLinearMap := pullLe2 T.toLinearMap
      invFun := pullLe2 T.symm.toLinearMap
      left_inv := fun c ↦ by
        change pullLe2 T.symm.toLinearMap (pullLe2 T.toLinearMap c) = c
        rw [pullLe2_comp]
        have hcomp : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by ext u; simp
        rw [hcomp, pullLe2_id]
      right_inv := fun c ↦ by
        change pullLe2 T.toLinearMap (pullLe2 T.symm.toLinearMap c) = c
        rw [pullLe2_comp]
        have hcomp : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by ext u; simp
        rw [hcomp, pullLe2_id] }
  have hmap : Submodule.map e.toLinearMap (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B)) =
      LinearMap.ker (evalOn (fun i ↦ monLe2Vec (T.symm (f i))) B) := by
    ext q'
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨q, hq, rfl⟩
      ext ⟨i, hi⟩
      have hqi := congrFun hq ⟨i, hi⟩
      change evalLe2 (pullLe2 T.toLinearMap q) (T.symm (f i)) = 0
      rw [evalLe2_pullLe2]
      simpa [evalOn, evalLe2] using hqi
    · intro hq'
      refine ⟨e.symm q', ?_, e.apply_symm_apply q'⟩
      ext ⟨i, hi⟩
      have hqi' := congrFun hq' ⟨i, hi⟩
      change evalLe2 (pullLe2 T.symm.toLinearMap q') (f i) = 0
      rw [evalLe2_pullLe2]
      simpa [evalOn, evalLe2] using hqi'
  have hfr : Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (T.symm (f i))) B)) =
      Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i ↦ monLe2Vec (f i)) B)) := by
    rw [← hmap]
    exact LinearEquiv.finrank_map_eq e _
  omega

lemma eq_of_evalLe2_eq (hp : p.Prime) (hp3 : 3 ≤ p) {q₁ q₂ : Fin 10 → ZMod p}
    (h : ∀ u : Fin 3 → ZMod p, evalLe2 q₁ u = evalLe2 q₂ u) : q₁ = q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h0 := h (fun _ ↦ 0)
  have hx1 := h (fun i ↦ if i = 0 then 1 else 0)
  have hxm := h (fun i ↦ if i = 0 then -1 else 0)
  have hy1 := h (fun i ↦ if i = 1 then 1 else 0)
  have hym := h (fun i ↦ if i = 1 then -1 else 0)
  have hz1 := h (fun i ↦ if i = 2 then 1 else 0)
  have hzm := h (fun i ↦ if i = 2 then -1 else 0)
  have hxy := h (fun i ↦ if i = 2 then 0 else 1)
  have hxz := h (fun i ↦ if i = 1 then 0 else 1)
  have hyz := h (fun i ↦ if i = 0 then 0 else 1)
  simp only [evalLe2_eq', ↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 hx1 hxm hy1 hym hz1 hzm hxy hxz hyz
  have hc0 : q₁ 0 = q₂ 0 := by linear_combination h0
  have h2q3 : 2 * (q₁ 3 - q₂ 3) = 0 := by linear_combination hx1 - hxm
  have hc3 : q₁ 3 = q₂ 3 := sub_eq_zero.mp ((mul_eq_zero.mp h2q3).resolve_left h2)
  have hc9 : q₁ 9 = q₂ 9 := by linear_combination hx1 - hc0 - hc3
  have h2q2 : 2 * (q₁ 2 - q₂ 2) = 0 := by linear_combination hy1 - hym
  have hc2 : q₁ 2 = q₂ 2 := sub_eq_zero.mp ((mul_eq_zero.mp h2q2).resolve_left h2)
  have hc6 : q₁ 6 = q₂ 6 := by linear_combination hy1 - hc0 - hc2
  have h2q1 : 2 * (q₁ 1 - q₂ 1) = 0 := by linear_combination hz1 - hzm
  have hc1 : q₁ 1 = q₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp h2q1).resolve_left h2)
  have hc4 : q₁ 4 = q₂ 4 := by linear_combination hz1 - hc0 - hc1
  have hc8 : q₁ 8 = q₂ 8 := by linear_combination hxy - hc0 - hc3 - hc2 - hc9 - hc6
  have hc7 : q₁ 7 = q₂ 7 := by linear_combination hxz - hc0 - hc3 - hc1 - hc9 - hc4
  have hc5 : q₁ 5 = q₂ 5 := by linear_combination hyz - hc0 - hc2 - hc1 - hc6 - hc4
  ext k; fin_cases k <;> assumption

private lemma exists_two_roots_quad [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0) :
    ∃ r₁ r₂ : ZMod p, ∀ x : ZMod p, 1 + b * x + a * x ^ 2 = 0 → (x - r₁) * (x - r₂) = 0 := by
  by_cases hex : ∃ r₁ : ZMod p, 1 + b * r₁ + a * r₁ ^ 2 = 0
  · obtain ⟨r₁, hr₁⟩ := hex
    refine ⟨r₁, -(r₁ + b * a⁻¹), fun x hx ↦ ?_⟩
    have hfac : a * ((x - r₁) * (x - -(r₁ + b * a⁻¹))) = 0 := by
      have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
      calc a * ((x - r₁) * (x - -(r₁ + b * a⁻¹)))
          = (1 + b * x + a * x ^ 2) - (1 + b * r₁ + a * r₁ ^ 2) + (a * a⁻¹ - 1) * b * (x - r₁) := by ring
        _ = 0 := by rw [hx, hr₁, ha_inv]; ring
    exact (mul_eq_zero.mp hfac).resolve_left ha
  · push Not at hex
    exact ⟨0, 0, fun x hx ↦ (hex x hx).elim⟩

end LinearPullback

section CoordFreeRank9

theorem j5_vanish_const_of_rank9 {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) [Fact p.Prime]
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {f : ι → Fin 3 → ZMod p} {A B₁ B₂ : Finset ι}
    (hAs : A.val.map f ≤ s) (hA_card : 8 * p - 5 ≤ A.card)
    (hB₁A : B₁ ⊆ A) (hB₂A : B₂ ⊆ A)
    (hrkA : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) A = 9)
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (h0 : monLe2Vec (0 : Fin 3 → ZMod p) ∉
      Submodule.span (ZMod p) ((fun i ↦ monLe2Vec (f i)) '' (A : Set ι)))
    {c : Fin 35 → ZMod p}
    (hvan₁ : ∀ i ∈ B₁, evalLe4 c (f i) = 0)
    (hvan₁₂ : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c (f i + f j) = 0) :
    c 0 = 0 := by
  classical
  obtain ⟨q, hq0, hq_vanA, _⟩ := exists_unique_quadric_of_rank9_zero_not_mem hrkA h0
  obtain ⟨T, c₀, c₁, c₂, hT⟩ :=
    exists_diag_linearEquiv_quad3 hp (by omega) (q 9) (q 6) (q 4) (q 8) (q 7) (q 5)
  let q' : Fin 10 → ZMod p := pullLe2 T.toLinearMap q
  let f' : ι → Fin 3 → ZMod p := fun i ↦ T.symm (f i)
  have hrk₁' : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f' i)) B₁ = 9 := by
    rw [vecRank_monLe2_comp_linearEquiv T f B₁, hrk₁]
  have hrk₂' : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f' i)) B₂ = 9 := by
    rw [vecRank_monLe2_comp_linearEquiv T f B₂, hrk₂]
  have hq'_vanA : ∀ i ∈ A, evalLe2 q' (f' i) = 0 := fun i hi ↦ by
    change evalLe2 (pullLe2 T.toLinearMap q) (T.symm (f i)) = 0
    rw [evalLe2_pullLe2]; simpa using hq_vanA i hi
  obtain ⟨c', hc'_eval, hc'0⟩ := exists_evalLe4_comp_linear T.toLinearMap c
  have hvan₁' : ∀ i ∈ B₁, evalLe4 c' (f' i) = 0 := fun i hi ↦ by
    rw [hc'_eval]; simpa [f'] using hvan₁ i hi
  have hvan₁₂' : ∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 c' (f' i + f' j) = 0 := fun i hi j hj ↦ by
    rw [hc'_eval]
    have hadd : T (f' i + f' j) = f i + f j := by simp [f']
    change evalLe4 c (T (f' i + f' j)) = 0
    rw [hadd]; exact hvan₁₂ i hi j hj
  let e0 : Fin 3 → ZMod p := Pi.single 0 1
  let e1 : Fin 3 → ZMod p := Pi.single 1 1
  let e2 : Fin 3 → ZMod p := Pi.single 2 1
  let linCoeff : (Fin 3 → ZMod p) → ZMod p :=
    fun v ↦ q 1 * v 2 + q 2 * v 1 + q 3 * v 0
  let q_diag : Fin 10 → ZMod p :=
    vec10' 1 (linCoeff (T e2)) (linCoeff (T e1)) (linCoeff (T e0)) c₂ 0 c₁ 0 0 c₀
  have hq'_eq : q' = q_diag := by
    apply eq_of_evalLe2_eq hp (by omega)
    intro u
    rw [evalLe2_pullLe2]
    have hTu : T u = u 0 • T e0 + u 1 • T e1 + u 2 • T e2 := by
      have hu : u = u 0 • e0 + u 1 • e1 + u 2 • e2 := by
        ext j; fin_cases j <;> simp [e0, e1, e2]
      conv_lhs => rw [hu]
      simp [map_add, map_smul]
    have hlin : q 1 * T u 2 + q 2 * T u 1 + q 3 * T u 0 =
        linCoeff (T e2) * u 2 + linCoeff (T e1) * u 1 + linCoeff (T e0) * u 0 := by
      have h0' : T u 0 = u 0 * T e0 0 + u 1 * T e1 0 + u 2 * T e2 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hTu 0
      have h1' : T u 1 = u 0 * T e0 1 + u 1 * T e1 1 + u 2 * T e2 1 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hTu 1
      have h2' : T u 2 = u 0 * T e0 2 + u 1 * T e1 2 + u 2 * T e2 2 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hTu 2
      simp only [linCoeff, h0', h1', h2']; ring
    have hquad := hT u
    dsimp only at hquad
    simp only [evalLe2_eq', q_diag, vec10', hq0]
    linear_combination hlin + hquad
  have hq'0 : q' 0 = 1 := by rw [hq'_eq]; rfl
  have hq'4 : q' 4 = c₂ := by rw [hq'_eq]; rfl
  have hq'5 : q' 5 = 0 := by rw [hq'_eq]; rfl
  have hq'6 : q' 6 = c₁ := by rw [hq'_eq]; rfl
  have hq'7 : q' 7 = 0 := by rw [hq'_eq]; rfl
  have hq'8 : q' 8 = 0 := by rw [hq'_eq]; rfl
  have hq'9 : q' 9 = c₀ := by rw [hq'_eq]; rfl
  have pull_lin_U : ∀ (U : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p))
      (a0 a1 a2 a3 : ZMod p), a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 →
      ∃ l : Fin 4 → ZMod p, l ≠ 0 ∧
        ∀ u : Fin 3 → ZMod p, evalLe1 l u = a0 + a1 * U.symm u 2 + a2 * U.symm u 1 + a3 * U.symm u 0 := by
    intro U a0 a1 a2 a3 hne
    let g0 : (Fin 3 → ZMod p) → ZMod p := fun v ↦ a1 * v 2 + a2 * v 1 + a3 * v 0
    let l : Fin 4 → ZMod p := fun k ↦
      match k with
      | ⟨0, _⟩ => a0
      | ⟨1, _⟩ => g0 (U.symm e0)
      | ⟨2, _⟩ => g0 (U.symm e1)
      | ⟨3, _⟩ => g0 (U.symm e2)
    have hev : ∀ u : Fin 3 → ZMod p, evalLe1 l u = a0 + a1 * U.symm u 2 + a2 * U.symm u 1 + a3 * U.symm u 0 := by
      intro u
      have hu : u = u 0 • e0 + u 1 • e1 + u 2 • e2 := by
        ext j; fin_cases j <;> simp [e0, e1, e2]
      have hUu : U.symm u = u 0 • U.symm e0 + u 1 • U.symm e1 + u 2 • U.symm e2 := by
        conv_lhs => rw [hu]; simp [map_add, map_smul]
      have h0' : U.symm u 0 = u 0 * U.symm e0 0 + u 1 * U.symm e1 0 + u 2 * U.symm e2 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hUu 0
      have h1' : U.symm u 1 = u 0 * U.symm e0 1 + u 1 * U.symm e1 1 + u 2 * U.symm e2 1 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hUu 1
      have h2' : U.symm u 2 = u 0 * U.symm e0 2 + u 1 * U.symm e1 2 + u 2 * U.symm e2 2 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hUu 2
      rw [evalLe1_eq_const_add_dot3]
      simp only [dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hl0 : l 0 = a0 := rfl
      have hl1 : l 1 = g0 (U.symm e0) := rfl
      have hl2 : l 2 = g0 (U.symm e1) := rfl
      have hl3 : l 3 = g0 (U.symm e2) := rfl
      rw [hl0, hl1, hl2, hl3]
      dsimp only [g0]
      rw [h0', h1', h2']; ring
    have hl_ne : l ≠ 0 := by
      intro hl0
      have hall : ∀ u : Fin 3 → ZMod p, a0 + a1 * u 2 + a2 * u 1 + a3 * u 0 = 0 := by
        intro u
        have h := hev (U u)
        rw [hl0] at h
        have hz : evalLe1 (0 : Fin 4 → ZMod p) (U u) = 0 := by simp [evalLe1]
        rw [hz, U.symm_apply_apply] at h
        exact h.symm
      have h00 := hall 0
      have h10 := hall e2
      have h20 := hall e1
      have h30 := hall e0
      simp [e0, e1, e2] at h00 h10 h20 h30
      rcases hne with h | h | h | h
      · exact h h00
      · exact h (by linear_combination h10 - h00)
      · exact h (by linear_combination h20 - h00)
      · exact h (by linear_combination h30 - h00)
    exact ⟨l, hl_ne, hev⟩
  have solve_rank1 : ∀ (U : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p))
      (qr : Fin 10 → ZMod p) (cr : Fin 35 → ZMod p),
      qr 0 = 1 → qr 4 = 0 → qr 5 = 0 → qr 6 = 0 → qr 7 = 0 → qr 8 = 0 → qr 9 ≠ 0 →
      (∀ i ∈ A, evalLe2 qr (U.symm (f i)) = 0) →
      (∀ i ∈ B₁, evalLe4 cr (U.symm (f i)) = 0) →
      (∀ i ∈ B₁, ∀ j ∈ B₂, evalLe4 cr (U.symm (f i) + U.symm (f j)) = 0) →
      cr 0 = 0 := by
    intro U qr cr hqr0 hqr4 hqr5 hqr6 hqr7 hqr8 hqr9 hqr_vanA _ hcr12
    have hrk1U : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (U.symm (f i))) B₁ = 9 := by
      rw [vecRank_monLe2_comp_linearEquiv U f B₁, hrk₁]
    have hrk2U : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (U.symm (f i))) B₂ = 9 := by
      rw [vecRank_monLe2_comp_linearEquiv U f B₂, hrk₂]
    by_cases h12 : qr 1 = 0 ∧ qr 2 = 0
    · obtain ⟨r₁, r₂, hroots⟩ := exists_two_roots_quad (qr 9) (qr 3) hqr9
      obtain ⟨l₁, hl₁, hev₁⟩ := pull_lin_U U (-r₁) 0 0 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
      obtain ⟨l₂, hl₂, hev₂⟩ := pull_lin_U U (-r₂) 0 0 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
      have hcap := card_le_of_union_two_planes hp (by omega) hno hAs hl₁ hl₂ fun i hi ↦ by
        rw [hev₁, hev₂]
        have hr := hroots (U.symm (f i) 0) (by
          have hv := hqr_vanA i hi
          simp only [evalLe2_eq', hqr0, h12.1, h12.2, hqr4, hqr5, hqr6, hqr7, hqr8] at hv
          linear_combination hv)
        linear_combination hr
      omega
    · by_cases hqr1 : qr 1 = 0
      · have hqr2 : qr 2 ≠ 0 := fun h2 ↦ h12 ⟨hqr1, h2⟩
        exact j5_vanish_const_rank1 hp hp5 hrk1U hrk2U hqr0 hqr1 hqr2 hqr4 hqr5 hqr6 hqr7 hqr8 hqr9
          (fun i hi ↦ hqr_vanA i (hB₁A hi)) (fun j hj ↦ hqr_vanA j (hB₂A hj)) hcr12
      · let α : ZMod p := (qr 1)⁻¹ * qr 2
        let Sh : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
          { toFun := fun u k ↦
              if k = 0 then u 0 else if k = 1 then u 2 else u 1 - α * u 2
            invFun := fun v k ↦
              if k = 0 then v 0 else if k = 1 then v 2 + α * v 1 else v 1
            map_add' := fun u v ↦ by ext k; (fin_cases k <;> simp); ring
            map_smul' := fun r u ↦ by ext k; (fin_cases k <;> simp); ring
            left_inv := fun u ↦ by ext k; fin_cases k <;> simp
            right_inv := fun v ↦ by ext k; fin_cases k <;> simp }
        let U' := Sh.trans U
        let qr' : Fin 10 → ZMod p := vec10' 1 0 (qr 1) (qr 3) 0 0 0 0 0 (qr 9)
        have hqr'_ev : ∀ u : Fin 3 → ZMod p, evalLe2 qr' u = evalLe2 qr (Sh u) := by
          intro u
          have hS0 : Sh u 0 = u 0 := by simp [Sh]
          have hS1 : Sh u 1 = u 2 := by simp [Sh]
          have hS2 : Sh u 2 = u 1 - α * u 2 := by simp [Sh]
          have hmul : qr 1 * α = qr 2 := by
            dsimp only [α]; rw [← mul_assoc, mul_inv_cancel₀ hqr1, one_mul]
          simp only [evalLe2_eq', qr', vec10', hqr0, hqr4, hqr5, hqr6, hqr7, hqr8, hS0, hS1, hS2]
          linear_combination u 2 * hmul
        obtain ⟨cr', hcr'_ev, hcr'0⟩ := exists_evalLe4_comp_linear Sh.toLinearMap cr
        have hU'_symm : ∀ v : Fin 3 → ZMod p, U'.symm v = Sh.symm (U.symm v) := fun _ ↦ rfl
        have hrk1' : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (U'.symm (f i))) B₁ = 9 := by
          rw [vecRank_monLe2_comp_linearEquiv U' f B₁, hrk₁]
        have hrk2' : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (U'.symm (f i))) B₂ = 9 := by
          rw [vecRank_monLe2_comp_linearEquiv U' f B₂, hrk₂]
        have h0' := j5_vanish_const_rank1 hp hp5 hrk1' hrk2'
          (q := qr') rfl rfl hqr1 rfl rfl rfl rfl rfl hqr9
          (fun i hi ↦ by rw [hqr'_ev, hU'_symm, Sh.apply_symm_apply]; exact hqr_vanA i (hB₁A hi))
          (fun j hj ↦ by rw [hqr'_ev, hU'_symm, Sh.apply_symm_apply]; exact hqr_vanA j (hB₂A hj))
          (fun i hi j hj ↦ by
            rw [hcr'_ev]
            have hadd : Sh (U'.symm (f i) + U'.symm (f j)) = U.symm (f i) + U.symm (f j) := by
              rw [map_add, hU'_symm, hU'_symm, Sh.apply_symm_apply, Sh.apply_symm_apply]
            change evalLe4 cr (Sh (U'.symm (f i) + U'.symm (f j))) = 0
            rw [hadd]; exact hcr12 i hi j hj)
        exact hcr'0 ▸ h0'
  rw [← hc'0]
  by_cases hge2 : (q' 4 ≠ 0 ∧ q' 6 ≠ 0) ∨ (q' 4 ≠ 0 ∧ q' 9 ≠ 0) ∨ (q' 6 ≠ 0 ∧ q' 9 ≠ 0)
  · exact j5_vanish_const_rank_ge_two hp hp5 hrk₁' hrk₂' hq'0 hq'5 hq'7 hq'8 hge2
      (fun i hi ↦ hq'_vanA i (hB₁A hi)) (fun j hj ↦ hq'_vanA j (hB₂A hj)) hvan₁' hvan₁₂'
  · by_cases h9 : q' 9 ≠ 0
    · have h4 : q' 4 = 0 := by by_contra h; exact hge2 (Or.inr (Or.inl ⟨h, h9⟩))
      have h6 : q' 6 = 0 := by by_contra h; exact hge2 (Or.inr (Or.inr ⟨h, h9⟩))
      exact solve_rank1 T q' c' hq'0 h4 hq'5 h6 hq'7 hq'8 h9 hq'_vanA hvan₁' hvan₁₂'
    · push Not at h9
      by_cases h6 : q' 6 ≠ 0
      · have h4 : q' 4 = 0 := by by_contra h; exact hge2 (Or.inl ⟨h, h6⟩)
        let P01 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
          LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (Equiv.swap (0 : Fin 3) 1)
        let U := P01.trans T
        let qr : Fin 10 → ZMod p := vec10' 1 (q' 1) (q' 3) (q' 2) 0 0 0 0 0 (q' 6)
        have hqr_ev : ∀ u : Fin 3 → ZMod p, evalLe2 qr u = evalLe2 q' (P01 u) := by
          intro u
          have h0' : P01 u 0 = u 1 := by simp [P01, LinearEquiv.funCongrLeft]
          have h1' : P01 u 1 = u 0 := by simp [P01, LinearEquiv.funCongrLeft]
          have h2' : P01 u 2 = u 2 := by
            change u (Equiv.swap (0 : Fin 3) 1 2) = u 2
            have : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
            rw [this]
          simp only [evalLe2_eq', qr, vec10', hq'0, h4, hq'5, hq'7, hq'8, h9, h0', h1', h2']; ring
        obtain ⟨cr, hcr_ev, hcr0⟩ := exists_evalLe4_comp_linear P01.toLinearMap c'
        have h0r := solve_rank1 U qr cr rfl rfl rfl rfl rfl rfl h6
          (fun i hi ↦ by
            rw [hqr_ev]; change evalLe2 q' (P01 (P01.symm (T.symm (f i)))) = 0
            rw [P01.apply_symm_apply]; exact hq'_vanA i hi)
          (fun i hi ↦ by
            rw [hcr_ev]; change evalLe4 c' (P01 (P01.symm (T.symm (f i)))) = 0
            rw [P01.apply_symm_apply]; exact hvan₁' i hi)
          (fun i hi j hj ↦ by
            rw [hcr_ev]
            have hadd : P01 (U.symm (f i) + U.symm (f j)) = f' i + f' j := by
              rw [map_add]; change P01 (P01.symm (f' i)) + P01 (P01.symm (f' j)) = f' i + f' j
              rw [P01.apply_symm_apply, P01.apply_symm_apply]
            change evalLe4 c' (P01 (U.symm (f i) + U.symm (f j))) = 0
            rw [hadd]; exact hvan₁₂' i hi j hj)
        exact hcr0 ▸ h0r
      · push Not at h6
        by_cases h4 : q' 4 ≠ 0
        · let P02 : (Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
            LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (Equiv.swap (0 : Fin 3) 2)
          let U := P02.trans T
          let qr : Fin 10 → ZMod p := vec10' 1 (q' 3) (q' 2) (q' 1) 0 0 0 0 0 (q' 4)
          have hqr_ev : ∀ u : Fin 3 → ZMod p, evalLe2 qr u = evalLe2 q' (P02 u) := by
            intro u
            have h0' : P02 u 0 = u 2 := by simp [P02, LinearEquiv.funCongrLeft]
            have h1' : P02 u 1 = u 1 := by
              change u (Equiv.swap (0 : Fin 3) 2 1) = u 1
              have : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
              rw [this]
            have h2' : P02 u 2 = u 0 := by simp [P02, LinearEquiv.funCongrLeft]
            simp only [evalLe2_eq', qr, vec10', hq'0, h6, hq'5, hq'7, hq'8, h9, h0', h1', h2']; ring
          obtain ⟨cr, hcr_ev, hcr0⟩ := exists_evalLe4_comp_linear P02.toLinearMap c'
          have h0r := solve_rank1 U qr cr rfl rfl rfl rfl rfl rfl h4
            (fun i hi ↦ by
              rw [hqr_ev]; change evalLe2 q' (P02 (P02.symm (T.symm (f i)))) = 0
              rw [P02.apply_symm_apply]; exact hq'_vanA i hi)
            (fun i hi ↦ by
              rw [hcr_ev]; change evalLe4 c' (P02 (P02.symm (T.symm (f i)))) = 0
              rw [P02.apply_symm_apply]; exact hvan₁' i hi)
            (fun i hi j hj ↦ by
              rw [hcr_ev]
              have hadd : P02 (U.symm (f i) + U.symm (f j)) = f' i + f' j := by
                rw [map_add]; change P02 (P02.symm (f' i)) + P02 (P02.symm (f' j)) = f' i + f' j
                rw [P02.apply_symm_apply, P02.apply_symm_apply]
              change evalLe4 c' (P02 (U.symm (f i) + U.symm (f j))) = 0
              rw [hadd]; exact hvan₁₂' i hi j hj)
          exact hcr0 ▸ h0r
        · push Not at h4
          obtain ⟨l, hl_ne, hl_ev⟩ := pull_lin_U T 1 (q' 1) (q' 2) (q' 3) (Or.inl one_ne_zero)
          have hcap := card_le_of_union_two_planes hp (by omega) hno hAs hl_ne hl_ne fun i hi ↦ by
            rw [hl_ev]
            have hv := hq'_vanA i hi
            simp only [evalLe2_eq', hq'0, h4, hq'5, h6, hq'7, hq'8, h9] at hv
            have hlin0 : 1 + q' 1 * f' i 2 + q' 2 * f' i 1 + q' 3 * f' i 0 = 0 := by linear_combination hv
            change (1 + q' 1 * f' i 2 + q' 2 * f' i 1 + q' 3 * f' i 0) *
              (1 + q' 1 * f' i 2 + q' 2 * f' i 1 + q' 3 * f' i 0) = 0
            rw [hlin0, mul_zero]
          omega

theorem exists_j5_block_of_rank9 {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) [Fact p.Prime]
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {f : ι → Fin 3 → ZMod p} {A B₁ B₂ : Finset ι}
    (hAs : A.val.map f ≤ s) (hA_card : 8 * p - 5 ≤ A.card)
    (hB₁A : B₁ ⊆ A) (hB₂A : B₂ ⊆ A) (hdisj : Disjoint B₁ B₂)
    (hrkA : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) A = 9)
    (hrk₁ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₁ = 9)
    (hrk₂ : vecRank (K := ZMod p) (fun i ↦ monLe2Vec (f i)) B₂ = 9)
    (h0 : monLe2Vec (0 : Fin 3 → ZMod p) ∉
      Submodule.span (ZMod p) ((fun i ↦ monLe2Vec (f i)) '' (A : Set ι))) :
    let sub : Finset (Finset ι) :=
      B₁.image ({·}) ∪ (B₁ ×ˢ B₂).image (fun ij ↦ {ij.1, ij.2})
    (∀ T ∈ sub, T ⊆ B₁ ∪ B₂ ∧ 1 ≤ T.card ∧ T.card ≤ 2) ∧
    ∃ w : Finset ι → ZMod p,
      (∑ T ∈ sub, w T) = 1 ∧
      ∀ α : Fin 3 → ℕ, 1 ≤ (∑ r : Fin 3, α r) → (∑ r : Fin 3, α r) < 5 →
        (∑ T ∈ sub, w T * monomEval (∑ x ∈ T, f x) α) = 0 := by
  classical
  intro sub
  refine ⟨?_, ?_⟩
  · intro T hT
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hT
    rcases hT with ⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hi), by simp, by simp⟩
    · rw [Finset.mem_product] at hij
      have hne : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hij.1 (h ▸ hij.2)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_union_left _ hij.1
        · exact Finset.mem_union_right _ hij.2
      · rw [Finset.card_pair hne]; omega
      · rw [Finset.card_pair hne]
  · apply exists_j5_weights_of_zero_mem_span4
    apply zero_mem_span4_of_vanish_const (g := fun T : Finset ι ↦ ∑ x ∈ T, f x) (S := sub)
    intro c hc
    refine j5_vanish_const_of_rank9 hp hp5 hno hAs hA_card hB₁A hB₂A hrkA hrk₁ hrk₂ h0 ?_ ?_
    · intro i hi
      have hmem : ({i} : Finset ι) ∈ sub :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      simpa using hc {i} hmem
    · intro i hi j hj
      have hne : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
      have hmem : ({i, j} : Finset ι) ∈ sub :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)
      have hsum : ∑ x ∈ ({i, j} : Finset ι), f x = f i + f j := Finset.sum_pair hne
      simpa [hsum] using hc {i, j} hmem

end CoordFreeRank9

end

end DavenportC53
