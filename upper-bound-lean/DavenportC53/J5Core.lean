module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson
public import DavenportC53.ReiherSq
public import DavenportC53.MatroidUnion

@[expose] public section


namespace DavenportC53

open Finset BigOperators MvPolynomial

noncomputable section

section ZeroSumMultiset

def HasZeroSumLe {G : Type*} [AddCommGroup G] (L : ℕ) (s : Multiset G) : Prop :=
  ∃ t : Multiset G, t ≤ s ∧ t ≠ 0 ∧ t.card ≤ L ∧ t.sum = 0

lemma multiset_le_finset_map_exists {α β : Type*} [DecidableEq α]
    (f : α → β) {A : Finset α} {t : Multiset β} (ht : t ≤ A.val.map f) :
    ∃ I : Finset α, I ⊆ A ∧ I.val.map f = t := by
  classical
  induction A using Finset.induction generalizing t with
  | empty =>
    simp only [Finset.empty_val, Multiset.map_zero, Multiset.le_zero] at ht
    subst ht
    exact ⟨∅, Finset.Subset.rfl, by simp⟩
  | @insert a s ha ih =>
    have hval : (insert a s).val.map f = f a ::ₘ s.val.map f := by
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
    rw [hval] at ht
    by_cases hmem : f a ∈ t
    · have hle' : t.erase (f a) ≤ s.val.map f := by
        rw [Multiset.le_iff_count] at ht ⊢
        intro b
        have hb := ht b
        by_cases hba : b = f a
        · subst hba
          rw [Multiset.count_cons_self] at hb
          rw [Multiset.count_erase_self]
          omega
        · rw [Multiset.count_cons_of_ne hba] at hb
          rw [Multiset.count_erase_of_ne hba]
          exact hb
      obtain ⟨I, hIs, hImap⟩ := ih hle'
      have haI : a ∉ I := fun h => ha (hIs h)
      refine ⟨insert a I, Finset.insert_subset_insert a hIs, ?_⟩
      rw [Finset.insert_val_of_notMem haI, Multiset.map_cons, hImap, Multiset.cons_erase hmem]
    · have hle' : t ≤ s.val.map f := by
        rw [Multiset.le_iff_count] at ht ⊢
        intro b
        have hb := ht b
        by_cases hba : b = f a
        · subst hba
          rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
        · rwa [Multiset.count_cons_of_ne hba] at hb
      obtain ⟨I, hIs, hImap⟩ := ih hle'
      exact ⟨I, hIs.trans (Finset.subset_insert a s), hImap⟩

lemma not_hasZeroSumLe_of_not_hasBoundedZeroSum {N L M : ℕ} {G : Type*} [AddCommGroup G]
    {S : Fin N → G} (hno : ¬ HasBoundedZeroSum L S) (hML : M ≤ L) :
    ¬ HasZeroSumLe M ((Finset.univ : Finset (Fin N)).val.map S) := by
  rintro ⟨t, ht_le, ht_ne, ht_card, ht_sum⟩
  obtain ⟨I, _, hImap⟩ := multiset_le_finset_map_exists S ht_le
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp; simp at hImap; exact ht_ne hImap.symm
  have hIcard : I.card ≤ L := by
    have hc : I.card = t.card := by
      have := congrArg Multiset.card hImap; simpa using this
    omega
  have hIsum : ∑ x ∈ I, S x = 0 := by
    have hs : (I.val.map S).sum = ∑ x ∈ I, S x := rfl
    rw [← hs, hImap, ht_sum]
  exact hno ⟨I, hIne, hIcard, hIsum⟩

lemma count_le_p_sub_one_of_no_short {p : ℕ} (hp : p.Prime)
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s) (x : Fin 3 → ZMod p) :
    s.count x ≤ p - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  by_contra hgt
  have hge : p ≤ s.count x := by omega
  have hrep_le : Multiset.replicate p x ≤ s :=
    Multiset.le_iff_count.mpr fun y => by
      by_cases hy : y = x
      · subst hy; simpa using hge
      · simp [Multiset.count_replicate, Ne.symm hy]
  have hne : Multiset.replicate p x ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp at this; omega
  have hsum : (Multiset.replicate p x).sum = 0 := by
    rw [Multiset.sum_replicate]
    ext r; simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  exact hno ⟨Multiset.replicate p x, hrep_le, hne, by simp, hsum⟩

end ZeroSumMultiset

section MonomAndVecMatroid

def expVec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] lemma expVec3_apply_zero (a b c : ℕ) : expVec3 a b c 0 = a := by simp [expVec3]
@[simp] lemma expVec3_apply_one (a b c : ℕ) : expVec3 a b c 1 = b := by simp [expVec3]
@[simp] lemma expVec3_apply_two (a b c : ℕ) : expVec3 a b c 2 = c := by simp [expVec3]

def monomEval {p d : ℕ} (x : Fin d → ZMod p) (α : Fin d → ℕ) : ZMod p :=
  ∏ r : Fin d, (x r) ^ (α r)

def dot3 {p : ℕ} (v x : Fin 3 → ZMod p) : ZMod p :=
  ∑ r : Fin 3, v r * x r

def tripleLe2 : Fin 10 → ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (0, 0, 1)
  | ⟨2, _⟩ => (0, 1, 0)
  | ⟨3, _⟩ => (1, 0, 0)
  | ⟨4, _⟩ => (0, 0, 2)
  | ⟨5, _⟩ => (0, 1, 1)
  | ⟨6, _⟩ => (0, 2, 0)
  | ⟨7, _⟩ => (1, 0, 1)
  | ⟨8, _⟩ => (1, 1, 0)
  | ⟨9, _⟩ => (2, 0, 0)

def tripleEq3 : Fin 10 → ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (0, 0, 3)
  | ⟨1, _⟩ => (0, 1, 2)
  | ⟨2, _⟩ => (0, 2, 1)
  | ⟨3, _⟩ => (0, 3, 0)
  | ⟨4, _⟩ => (1, 0, 2)
  | ⟨5, _⟩ => (1, 1, 1)
  | ⟨6, _⟩ => (1, 2, 0)
  | ⟨7, _⟩ => (2, 0, 1)
  | ⟨8, _⟩ => (2, 1, 0)
  | ⟨9, _⟩ => (3, 0, 0)

def tripleLe3 (k : Fin 20) : ℕ × ℕ × ℕ :=
  if h : k.val < 10 then tripleLe2 ⟨k.val, h⟩ else tripleEq3 ⟨k.val - 10, by omega⟩

def tripleToMonom (t : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  expVec3 t.1 t.2.1 t.2.2

def monLe2 (k : Fin 10) : Fin 3 →₀ ℕ := tripleToMonom (tripleLe2 k)

def monLe2Vec {p : ℕ} (x : Fin 3 → ZMod p) : Fin 10 → ZMod p :=
  fun k => monomEval x (monLe2 k)

def evalLe2 {p : ℕ} (q : Fin 10 → ZMod p) (x : Fin 3 → ZMod p) : ZMod p :=
  ∑ k : Fin 10, q k * monLe2Vec x k

def monLe1Vec {p : ℕ} (x : Fin 3 → ZMod p) : Fin 4 → ZMod p :=
  ![1, x 0, x 1, x 2]

def evalLe1 {p : ℕ} (c : Fin 4 → ZMod p) (x : Fin 3 → ZMod p) : ZMod p :=
  ∑ k : Fin 4, c k * monLe1Vec x k

lemma evalLe1_eq_const_add_dot3 {p : ℕ} (c : Fin 4 → ZMod p) (x : Fin 3 → ZMod p) :
    evalLe1 c x = c 0 + dot3 ![c 1, c 2, c 3] x := by
  simp only [evalLe1, monLe1Vec, dot3, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  ring

private lemma monLe1Vec_succ {p : ℕ} (x : Fin 3 → ZMod p) (r : Fin 3) :
    monLe1Vec x r.succ = x r := by
  fin_cases r <;> rfl

lemma exists_monLe2_of_lt3 {α : Fin 3 → ℕ} (hα : (∑ r : Fin 3, α r) < 3) :
    ∃ k : Fin 10, ∀ r : Fin 3, monLe2 k r = α r := by
  rw [Fin.sum_univ_three] at hα
  have hdec : ∀ a b c : ℕ, a + b + c < 3 → ∃ k : Fin 10, tripleLe2 k = (a, b, c) := by
    intro a b c h
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    have hc : c ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | omega | (exact ⟨0, rfl⟩) | (exact ⟨1, rfl⟩) | (exact ⟨2, rfl⟩) |
        (exact ⟨3, rfl⟩) | (exact ⟨4, rfl⟩) | (exact ⟨5, rfl⟩) | (exact ⟨6, rfl⟩) |
        (exact ⟨7, rfl⟩) | (exact ⟨8, rfl⟩) | (exact ⟨9, rfl⟩)
  obtain ⟨k, hk⟩ := hdec (α 0) (α 1) (α 2) hα
  refine ⟨k, fun r => ?_⟩
  fin_cases r <;> simp [monLe2, tripleToMonom, hk]

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def vecRank (v : ι → V) (S : Finset ι) : ℕ :=
  Module.finrank K (Submodule.span K (v '' (S : Set ι)))

def VecIndep (v : ι → V) (I : Finset ι) : Prop :=
  LinearIndependent K (fun x : I => v x.1)

lemma vecIndep_empty (v : ι → V) : VecIndep (K := K) v ∅ :=
  linearIndependent_empty_type

lemma vecIndep_subset {v : ι → V} {I J : Finset ι} (hJ : VecIndep (K := K) v J) (hIJ : I ⊆ J) :
    VecIndep (K := K) v I :=
  hJ.comp (fun x : I => (⟨x.1, hIJ x.2⟩ : J)) fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)

lemma vecRank_mono (v : ι → V) {S T : Finset ι} (hST : S ⊆ T) :
    vecRank (K := K) v S ≤ vecRank (K := K) v T := by
  have : Module.Finite K (Submodule.span K (v '' (T : Set ι))) :=
    Module.Finite.span_of_finite K ((T.finite_toSet).image v)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST)))

lemma vecRank_eq_card_of_vecIndep {v : ι → V} {I : Finset ι} (hI : VecIndep (K := K) v I) :
    vecRank (K := K) v I = I.card := by
  have hrange : Set.range (fun x : I => v x.1) = v '' (I : Set ι) := by ext y; simp
  rw [vecRank, ← hrange, finrank_span_eq_card hI, Fintype.card_coe]

lemma mem_span_finset_iff [DecidableEq ι] {v : ι → V} {I : Finset ι} {w : V} :
    w ∈ Submodule.span K (v '' (I : Set ι)) ↔ ∃ c : ι → K, ∑ x ∈ I, c x • v x = w := by
  constructor
  · intro hw
    rw [Finsupp.mem_span_image_iff_linearCombination] at hw
    rcases hw with ⟨l, hl, hlw⟩
    refine ⟨fun x => l x, ?_⟩
    rw [← hlw, Finsupp.linearCombination_apply]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx; exact Finset.mem_coe.mp (hl hx)
    · intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma vecIndep_iff [DecidableEq ι] {v : ι → V} {I : Finset ι} :
    VecIndep (K := K) v I ↔ ∀ c : ι → K, (∑ x ∈ I, c x • v x = 0) → ∀ x ∈ I, c x = 0 := by
  constructor
  · intro hI c hsum x hx
    have hsum' : ∑ y ∈ (Finset.univ : Finset I), c y.1 • v y.1 = 0 := by
      rw [← hsum]
      exact Finset.sum_coe_sort I (fun y => c y • v y)
    exact linearIndependent_iff'.mp hI Finset.univ (fun y => c y.1) hsum' ⟨x, hx⟩ (Finset.mem_univ _)
  · intro h
    rw [VecIndep, linearIndependent_iff']
    intro s g hsum i hi
    let c : ι → K := fun x => if hx : x ∈ I then (if (⟨x, hx⟩ : I) ∈ s then g ⟨x, hx⟩ else 0) else 0
    have hcsum : ∑ x ∈ I, c x • v x = 0 := by
      rw [← hsum, ← Finset.sum_coe_sort I (fun x => c x • v x)]
      have h1 : ∀ y : I, c y.1 • v y.1 = if y ∈ s then g y • v y.1 else 0 := fun y => by
        simp only [c, y.2, ↓reduceDIte]
        split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hci := h c hcsum i.1 i.2
    simpa [c, i.2, hi] using hci

lemma vecIndep_insert_iff [DecidableEq ι] {v : ι → V} {I : Finset ι} (hI : VecIndep (K := K) v I)
    {x : ι} (hx : x ∉ I) :
    VecIndep (K := K) v (insert x I) ↔ v x ∉ Submodule.span K (v '' (I : Set ι)) := by
  constructor
  · intro hins hmem
    rcases (mem_span_finset_iff (K := K)).mp hmem with ⟨c, hc⟩
    let d : ι → K := fun y => if y = x then 1 else -c y
    have hd : ∑ y ∈ insert x I, d y • v y = 0 := by
      rw [Finset.sum_insert hx]
      have hrest : ∑ y ∈ I, d y • v y = -(∑ y ∈ I, c y • v y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        simp [d, hyx]
      rw [hrest, hc]; simp [d]
    have hx0 := (vecIndep_iff (K := K)).mp hins d hd x (Finset.mem_insert_self x I)
    simp [d] at hx0
  · intro hnot
    rw [vecIndep_iff]
    intro c hc y hy
    rw [Finset.sum_insert hx] at hc
    have hcx : c x = 0 := by
      by_contra hne
      apply hnot
      rw [mem_span_finset_iff]
      refine ⟨fun z => -(c x)⁻¹ * c z, ?_⟩
      have h1 : c x • v x = -(∑ z ∈ I, c z • v z) := eq_neg_of_add_eq_zero_left hc
      have h2 : v x = (c x)⁻¹ • (-(∑ z ∈ I, c z • v z)) := by
        rw [← h1, inv_smul_smul₀ hne]
      rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => by rw [smul_smul]; simp [neg_mul]
    rw [hcx, zero_smul, zero_add] at hc
    rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact hcx
    · exact (vecIndep_iff (K := K)).mp hI c hc y hyI

def evalOn {p N : ℕ} {ι : Type*} (v : ι → Fin N → ZMod p) (U : Finset ι) :
    (Fin N → ZMod p) →ₗ[ZMod p] (U → ZMod p) where
  toFun c x := ∑ k : Fin N, c k * v x.1 k
  map_add' c₁ c₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma dualRestrict_surj {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) : Function.Surjective (Submodule.dualRestrict S) := by
  intro ψ
  obtain ⟨Q, hSQ⟩ := Submodule.exists_isCompl S
  refine ⟨ψ.comp (Submodule.projectionOnto S Q hSQ), ?_⟩
  apply LinearMap.ext; intro x
  change ψ (Submodule.projectionOnto S Q hSQ x.1) = ψ x
  rw [Submodule.projectionOnto_apply_left hSQ x]

private def dotLin (p N : ℕ) :
    (Fin N → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Fin N → ZMod p) where
  toFun c :=
    { toFun := fun z => ∑ k : Fin N, c k * z k
      map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a z => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  map_add' c₁ c₂ := LinearMap.ext fun z => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := LinearMap.ext fun z => by
    change (∑ k : Fin N, (a * c k) * z k) = a * (∑ k : Fin N, c k * z k)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

private lemma dotLin_surj (p N : ℕ) : Function.Surjective (dotLin p N) := by
  intro ψ
  refine ⟨fun k => ψ (Pi.single k 1), ?_⟩
  apply LinearMap.ext; intro z
  have hz : z = ∑ k : Fin N, z k • Pi.single k (1 : ZMod p) := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  change (∑ k : Fin N, ψ (Pi.single k 1) * z k) = ψ z
  conv_rhs => rw [hz, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma vecRank_add_finrank_vanish {p : ℕ} [Fact p.Prime] {ι : Type*} {N : ℕ}
    (v : ι → (Fin N → ZMod p)) (U : Finset ι) :
    vecRank (K := ZMod p) v U + Module.finrank (ZMod p) (LinearMap.ker (evalOn v U)) = N := by
  classical
  let S := Submodule.span (ZMod p) (v '' (U : Set ι))
  let φ : (Fin N → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) S :=
    (Submodule.dualRestrict S).comp (dotLin p N)
  have hker_eq : LinearMap.ker φ = LinearMap.ker (evalOn v U) := by
    ext c
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply]
    constructor
    · intro h0
      ext x
      have hx : v x.1 ∈ S := Submodule.subset_span ⟨x.1, x.2, rfl⟩
      have := congrArg (fun f : Module.Dual (ZMod p) S => f ⟨v x.1, hx⟩) h0
      simpa [dotLin, evalOn] using this
    · intro h0
      apply LinearMap.ext; intro ⟨z, hz⟩
      rcases (mem_span_finset_iff (K := ZMod p)).mp hz with ⟨a, rfl⟩
      have h1 : (∑ k : Fin N, c k * (∑ x ∈ U, a x • v x) k) =
          ∑ x ∈ U, a x * (∑ k : Fin N, c k * v x k) := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
      change (∑ k : Fin N, c k * (∑ x ∈ U, a x • v x) k) = 0
      rw [h1]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : (∑ k : Fin N, c k * v x k) = 0 := congrFun h0 ⟨x, hx⟩
      rw [hx0, mul_zero]
  have hφ_surj : Function.Surjective φ := (dualRestrict_surj S).comp (dotLin_surj p N)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun, hker_eq] at hrn
  exact hrn

lemma exists_vecIndep_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq ι] (v : ι → V) (A : Finset ι) :
    ∃ B : Finset ι, B ⊆ A ∧ VecIndep (K := K) v B ∧ B.card = vecRank (K := K) v A := by
  classical
  set r := vecRank (K := K) v A
  have hext : ∀ (S : Finset ι), S ⊆ A → VecIndep (K := K) v S →
      ∃ B : Finset ι, B ⊆ A ∧ VecIndep (K := K) v B ∧ B.card = r := by
    intro S hSA hSind
    have hcard_le : S.card ≤ r := by
      rw [← vecRank_eq_card_of_vecIndep hSind]; exact vecRank_mono v hSA
    generalize hd : r - S.card = diff
    induction diff generalizing S with
    | zero => exact ⟨S, hSA, hSind, by omega⟩
    | succ d ih =>
      have hlt : vecRank (K := K) v S < r := by rw [vecRank_eq_card_of_vecIndep hSind]; omega
      have hex_add : ∃ x ∈ A, v x ∉ Submodule.span K (v '' (S : Set ι)) := by
        by_contra hall; push Not at hall
        have hle : Submodule.span K (v '' (A : Set ι)) ≤ Submodule.span K (v '' (S : Set ι)) := by
          rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact hall x hx
        have hfr : vecRank (K := K) v A ≤ vecRank (K := K) v S := Submodule.finrank_mono hle
        omega
      obtain ⟨x, hxA, hx_not⟩ := hex_add
      have hxS : x ∉ S := fun h => hx_not (Submodule.subset_span ⟨x, h, rfl⟩)
      have hind' : VecIndep (K := K) v (insert x S) := (vecIndep_insert_iff hSind hxS).mpr hx_not
      have hsub' : insert x S ⊆ A := Finset.insert_subset_iff.mpr ⟨hxA, hSA⟩
      have hcard' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
      have hle' : (insert x S).card ≤ r := by
        rw [← vecRank_eq_card_of_vecIndep hind']; exact vecRank_mono v hsub'
      exact ih (insert x S) hsub' hind' hle' (by omega)
  exact hext ∅ (Finset.empty_subset A) (vecIndep_empty v)

lemma vecRank_monLe1_le_monLe2 {ι : Type*} {p : ℕ} [Fact p.Prime]
    (f : ι → Fin 3 → ZMod p) (A : Finset ι) :
    vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤
      vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A := by
  let proj : (Fin 10 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p) :=
    { toFun := fun v => ![v 0, v 3, v 2, v 1]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun c u => by ext k; fin_cases k <;> simp }
  have hproj_eq : ∀ x : Fin 3 → ZMod p, proj (monLe2Vec x) = monLe1Vec x := by
    intro x; ext k
    fin_cases k <;> simp [proj, monLe1Vec, monLe2Vec, monLe2, tripleLe2, tripleToMonom,
      monomEval, Fin.prod_univ_three]
  have himg : Submodule.span (ZMod p) ((fun i => monLe1Vec (f i)) '' (A : Set ι)) =
      Submodule.map proj (Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (A : Set ι))) := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1; ext v; simp [Function.comp, hproj_eq]
  unfold vecRank
  rw [himg]
  exact Submodule.finrank_map_le proj _

lemma exists_mul_evalLe1 {p : ℕ} (c₁ c₂ : Fin 4 → ZMod p) :
    ∃ q : Fin 10 → ZMod p, ∀ x : Fin 3 → ZMod p,
      evalLe2 q x = evalLe1 c₁ x * evalLe1 c₂ x := by
  let q : Fin 10 → ZMod p :=
    ![c₁ 0 * c₂ 0,
      c₁ 0 * c₂ 3 + c₁ 3 * c₂ 0,
      c₁ 0 * c₂ 2 + c₁ 2 * c₂ 0,
      c₁ 0 * c₂ 1 + c₁ 1 * c₂ 0,
      c₁ 3 * c₂ 3,
      c₁ 2 * c₂ 3 + c₁ 3 * c₂ 2,
      c₁ 2 * c₂ 2,
      c₁ 1 * c₂ 3 + c₁ 3 * c₂ 1,
      c₁ 1 * c₂ 2 + c₁ 2 * c₂ 1,
      c₁ 1 * c₂ 1]
  refine ⟨q, fun x => ?_⟩
  have h10 : evalLe2 q x =
      q 0 * 1 + q 1 * x 2 + q 2 * x 1 + q 3 * x 0 + q 4 * x 2 ^ 2 + q 5 * (x 1 * x 2) +
      q 6 * x 1 ^ 2 + q 7 * (x 0 * x 2) + q 8 * (x 0 * x 1) + q 9 * x 0 ^ 2 := by
    simp [evalLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval,
      Fin.sum_univ_succ, Fin.prod_univ_three]
    ring
  rw [h10]
  simp [q, evalLe1, monLe1Vec, Fin.sum_univ_four]
  ring

end MonomAndVecMatroid

section EGZAndRankCaps

theorem hasExactZeroSum_egz_prime (p : ℕ) [Fact p.Prime] (S : Fin (2 * p - 1) → ZMod p) :
    ∃ I : Finset (Fin (2 * p - 1)), I.card = p ∧ ∑ i ∈ I, S i = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let T : Fin (2 * p - 1) → (Fin 2 → ZMod p) := fun i => ![S i, 1]
  have hcong := olson_congruence_general p 1 p 2 (2 * p - 1) (pow_one p).symm (by omega) T
  have hfilt : ∀ I : Finset (Fin (2 * p - 1)),
      (∑ x ∈ I, T x = 0) ↔ (∑ x ∈ I, S x = 0 ∧ p ∣ I.card) := by
    intro I
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Finset.sum_apply, Pi.zero_apply, T, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.sum_const, nsmul_eq_mul, mul_one] at h0 h1
      exact ⟨h0, (ZMod.natCast_eq_zero_iff I.card p).mp h1⟩
    · rintro ⟨h0, h1⟩
      ext k; fin_cases k
      · simpa [T] using h0
      · rw [Finset.sum_apply, Pi.zero_apply]
        change ∑ _x ∈ I, (1 : ZMod p) = 0
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact (ZMod.natCast_eq_zero_iff I.card p).mpr h1
  by_contra hno
  push Not at hno
  have honly : (Finset.univ.filter fun I : Finset (Fin (2 * p - 1)) => ∑ x ∈ I, T x = 0) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hfilt]
    constructor
    · rintro ⟨hsum, hdvd⟩
      have hle : I.card ≤ 2 * p - 1 := by simpa using Finset.card_le_univ I
      rcases hdvd with ⟨q, hq⟩
      have hq_cases : q = 0 ∨ q = 1 := by
        by_contra h; have h2 : 2 ≤ q := by omega
        have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p h2
        omega
      rcases hq_cases with rfl | rfl
      · exact Finset.card_eq_zero.mp (by omega)
      · exact absurd hsum (hno I (by omega))
    · rintro rfl; simp
  rw [honly, Finset.sum_singleton, Finset.card_empty, pow_zero] at hcong
  exact one_ne_zero hcong

theorem card_le_of_subset_affine_line {p : ℕ} (hp : p.Prime)
    {s t : Multiset (Fin 3 → ZMod p)} (hts : t ≤ s) (hno : ¬ HasZeroSumLe p s)
    (a d : Fin 3 → ZMod p) (_hd : d ≠ 0)
    (hline : ∀ x ∈ t, ∃ c : ZMod p, x = a + c • d) :
    t.card ≤ 2 * p - 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hgt
  have hge : 2 * p - 1 ≤ t.card := by omega
  obtain ⟨L, hL⟩ := Quotient.exists_rep t
  have hLlen : 2 * p - 1 ≤ L.length := by rw [← hL] at hge; simpa using hge
  let f : Fin (2 * p - 1) → Fin 3 → ZMod p := fun i => L.get ⟨i.val, by omega⟩
  have hf_mem : ∀ i, f i ∈ t := fun i => by
    rw [← hL]; exact Multiset.mem_coe.mpr (List.get_mem L _)
  have hf_le : (Finset.univ : Finset (Fin (2 * p - 1))).val.map f ≤ t := by
    rw [← hL]
    have htake : (L.take (2 * p - 1) : Multiset (Fin 3 → ZMod p)) ≤ (L : Multiset (Fin 3 → ZMod p)) :=
      Multiset.coe_le.mpr (List.take_sublist (2 * p - 1) L).subperm
    have heq : (Finset.univ : Finset (Fin (2 * p - 1))).val.map f = (L.take (2 * p - 1) : Multiset _) := by
      have h1 : (Finset.univ : Finset (Fin (2 * p - 1))).val = (List.finRange (2 * p - 1) : Multiset _) := rfl
      rw [h1, Multiset.map_coe]
      congr 1
      apply List.ext_get (by simp; omega)
      intro n hn1 hn2
      simp [f, List.getElem_take]
    rw [heq]; exact htake
  choose coeff hcoeff using fun i => hline (f i) (hf_mem i)
  obtain ⟨I, hIcard, hIsum⟩ := hasExactZeroSum_egz_prime p coeff
  have hsub_le : I.val.map f ≤ s :=
    (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))).trans (hf_le.trans hts)
  have hne : I.val.map f ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp [hIcard] at this; omega
  have hsum : (I.val.map f).sum = 0 := by
    change ∑ i ∈ I, f i = 0
    calc ∑ i ∈ I, f i = ∑ i ∈ I, (a + coeff i • d) := Finset.sum_congr rfl fun i _ => hcoeff i
      _ = (∑ _i ∈ I, a) + ∑ i ∈ I, coeff i • d := Finset.sum_add_distrib
      _ = I.card • a + (∑ i ∈ I, coeff i) • d := by rw [Finset.sum_const, Finset.sum_smul]
      _ = p • a + (0 : ZMod p) • d := by rw [hIcard, hIsum]
      _ = 0 := by
        rw [zero_smul, add_zero]
        ext r; simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  exact hno ⟨I.val.map f, hsub_le, hne, by simp [hIcard], hsum⟩

theorem card_filter_affine_plane_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {v : Fin 3 → ZMod p} (hv : v ≠ 0) (c : ZMod p) :
    (s.filter fun x => dot3 v x = c).card ≤ 4 * p - 3 := by
  have : Fact p.Prime := ⟨hp⟩
  set t := s.filter fun x => dot3 v x = c
  by_contra hgt
  have hge : 4 * p - 2 ≤ t.card := by omega
  obtain ⟨L, hL⟩ := Quotient.exists_rep t
  have hLlen : 4 * p - 3 ≤ L.length := by rw [← hL] at hge; simp at hge; omega
  let f : Fin (4 * p - 3) → Fin 3 → ZMod p := fun i => L.get ⟨i.val, by omega⟩
  have hf_mem : ∀ i, f i ∈ t := fun i => by rw [← hL]; exact Multiset.mem_coe.mpr (List.get_mem L _)
  have hf_plane : ∀ i, ∑ j : Fin 3, v j * f i j = c := fun i => (Multiset.mem_filter.mp (hf_mem i)).2
  obtain ⟨I, hIcard, hIsum⟩ := hasExactZeroSum_of_affine_plane p f v hv c hf_plane le_rfl
  have hf_le : (Finset.univ : Finset (Fin (4 * p - 3))).val.map f ≤ t := by
    rw [← hL]
    have htake : (L.take (4 * p - 3) : Multiset (Fin 3 → ZMod p)) ≤ (L : Multiset (Fin 3 → ZMod p)) :=
      Multiset.coe_le.mpr (List.take_sublist (4 * p - 3) L).subperm
    have heq : (Finset.univ : Finset (Fin (4 * p - 3))).val.map f = (L.take (4 * p - 3) : Multiset _) := by
      have h1 : (Finset.univ : Finset (Fin (4 * p - 3))).val = (List.finRange (4 * p - 3) : Multiset _) := rfl
      rw [h1, Multiset.map_coe]
      congr 1
      apply List.ext_get (by simp; omega)
      intro n hn1 hn2
      simp [f, List.getElem_take]
    rw [heq]; exact htake
  have hsub_le : I.val.map f ≤ s :=
    (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))).trans
      (hf_le.trans (Multiset.filter_le _ _))
  have hne : I.val.map f ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp [hIcard] at this; omega
  exact hno ⟨I.val.map f, hsub_le, hne, by simp [hIcard], hIsum⟩

theorem card_le_of_vecRank_monLe1_le {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {f : ι → Fin 3 → ZMod p} {A : Finset ι} (hAs : A.val.map f ≤ s) :
    letI : Fact p.Prime := ⟨hp⟩
    (vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 1 → A.card ≤ p - 1) ∧
    (vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 2 → A.card ≤ 2 * p - 2) ∧
    (vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 3 → A.card ≤ 4 * p - 3) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h1 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 1 → A.card ≤ p - 1 := by
    intro hrk
    by_cases hA0 : A = ∅
    · subst hA0; simp
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      have hall : ∀ i ∈ A, f i = f i₀ := by
        intro i hi
        by_contra hne
        have hind : LinearIndependent (ZMod p) ![monLe1Vec (f i₀), monLe1Vec (f i)] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h0 := congrFun hc 0
          simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, monLe1Vec, mul_one] at h0
          have hc1 : c 1 = -c 0 := by linear_combination h0
          have hex : ∃ r : Fin 3, f i₀ r ≠ f i r := by
            by_contra hall'; push Not at hall'; exact hne (funext fun r => (hall' r).symm)
          obtain ⟨r, hr⟩ := hex
          have hkr := congrFun hc r.succ
          simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hkr
          have hmul : c 0 * (f i₀ r - f i r) = 0 := by
            have hkr' : c 0 * f i₀ r + c 1 * f i r = 0 := by simpa [monLe1Vec_succ] using hkr
            rw [hc1] at hkr'; linear_combination hkr'
          have hc0 : c 0 = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr)
          intro j; fin_cases j <;> simp [hc0, hc1]
        have h2 : 2 ≤ vecRank (K := ZMod p) (fun j => monLe1Vec (f j)) A := by
          have hsp : Submodule.span (ZMod p) (Set.range ![monLe1Vec (f i₀), monLe1Vec (f i)]) ≤
              Submodule.span (ZMod p) ((fun j => monLe1Vec (f j)) '' (A : Set ι)) := by
            rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j
            · exact Submodule.subset_span ⟨i₀, hi₀, rfl⟩
            · exact Submodule.subset_span ⟨i, hi, rfl⟩
          have hfr := Submodule.finrank_mono hsp
          rw [finrank_span_eq_card hind, Fintype.card_fin] at hfr; exact hfr
        omega
      have hcnt : A.card ≤ s.count (f i₀) := by
        have hrep : A.val.map f = Multiset.replicate A.card (f i₀) := by
          apply Multiset.eq_replicate.mpr
          refine ⟨by simp, fun y hy => ?_⟩
          rcases Multiset.mem_map.mp hy with ⟨i, hi, rfl⟩; exact hall i hi
        have hle := Multiset.le_iff_count.mp (hrep ▸ hAs) (f i₀)
        simpa using hle
      exact le_trans hcnt (count_le_p_sub_one_of_no_short hp hno (f i₀))
  have h2 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 2 → A.card ≤ 2 * p - 2 := by
    intro hrk
    by_cases hle1 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 1
    · have := h1 hle1; omega
    · have hex2 : ∃ i₀ ∈ A, ∃ i₁ ∈ A, f i₀ ≠ f i₁ := by
        by_contra hall; push Not at hall
        have hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 1 := by
          by_cases hA0 : A = ∅
          · subst hA0
            rw [show vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) ∅ = 0 by
              simp [vecRank, Finset.coe_empty, Set.image_empty]]
            exact Nat.zero_le 1
          · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
            have hsp : Submodule.span (ZMod p) ((fun i => monLe1Vec (f i)) '' (A : Set ι)) ≤
                Submodule.span (ZMod p) {monLe1Vec (f i₀)} := by
              rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
              dsimp only; rw [hall i hi i₀ hi₀]; exact Submodule.subset_span (Set.mem_singleton _)
            have hle1' : Module.finrank (ZMod p) (Submodule.span (ZMod p) {monLe1Vec (f i₀)}) ≤ 1 := by
              have hne0 : monLe1Vec (f i₀) ≠ 0 := fun h => by
                have := congrFun h 0; simp [monLe1Vec] at this
              rw [finrank_span_singleton hne0]
            exact le_trans (Submodule.finrank_mono hsp) hle1'
        exact hle1 hr1
      obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := hex2
      have hind : LinearIndependent (ZMod p) ![monLe1Vec (f i₀), monLe1Vec (f i₁)] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h0 := congrFun hc 0
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, monLe1Vec, mul_one] at h0
        have hc1 : c 1 = -c 0 := by linear_combination h0
        have hex : ∃ r : Fin 3, f i₀ r ≠ f i₁ r := by
          by_contra hall'; push Not at hall'; exact hne (funext hall')
        obtain ⟨r, hr⟩ := hex
        have hkr := congrFun hc r.succ
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hkr
        have hmul : c 0 * (f i₀ r - f i₁ r) = 0 := by
          have hkr' : c 0 * f i₀ r + c 1 * f i₁ r = 0 := by simpa [monLe1Vec_succ] using hkr
          rw [hc1] at hkr'; linear_combination hkr'
        have hc0 : c 0 = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr)
        intro j; fin_cases j <;> simp [hc0, hc1]
      have hspan_eq : Submodule.span (ZMod p) (Set.range ![monLe1Vec (f i₀), monLe1Vec (f i₁)]) =
          Submodule.span (ZMod p) ((fun i => monLe1Vec (f i)) '' (A : Set ι)) := by
        apply Submodule.eq_of_le_of_finrank_le
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j
          · exact Submodule.subset_span ⟨i₀, hi₀, rfl⟩
          · exact Submodule.subset_span ⟨i₁, hi₁, rfl⟩
        · rw [finrank_span_eq_card hind, Fintype.card_fin]; exact hrk
      have hall_line : ∀ i ∈ A, ∃ t : ZMod p, f i = f i₀ + t • (f i₁ - f i₀) := by
        intro i hi
        have hmem : monLe1Vec (f i) ∈ Submodule.span (ZMod p) (Set.range ![monLe1Vec (f i₀), monLe1Vec (f i₁)]) :=
          hspan_eq ▸ Submodule.subset_span ⟨i, hi, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        rcases hmem with ⟨c, hc⟩
        have h0 := congrFun hc 0
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, monLe1Vec, mul_one] at h0
        refine ⟨c 1, ?_⟩
        ext r
        have hkr := congrFun hc r.succ
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hkr
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hc0_eq : c 0 = 1 - c 1 := by linear_combination h0
        have hkr' : c 0 * f i₀ r + c 1 * f i₁ r = f i r := by simpa [monLe1Vec_succ] using hkr
        rw [hc0_eq] at hkr'; linear_combination -hkr'
      have hcard := card_le_of_subset_affine_line hp hAs hno (f i₀) (f i₁ - f i₀)
        (sub_ne_zero.mpr hne.symm) (fun y hy => by
          rcases Multiset.mem_map.mp hy with ⟨i, hi, rfl⟩; exact hall_line i hi)
      simpa using hcard
  have h3 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 3 → A.card ≤ 4 * p - 3 := by
    intro hrk
    have hdim := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (f i)) A
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) A)) := by
      omega
    have : Nontrivial (LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) A)) :=
      Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) A))
    have hc0 : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
    have hvan : ∀ i ∈ A, c 0 + dot3 ![c 1, c 2, c 3] (f i) = 0 := by
      intro i hi
      have hci : (evalOn (fun j => monLe1Vec (f j)) A c) ⟨i, hi⟩ = 0 :=
        congrFun (LinearMap.mem_ker.mp hc_ker) ⟨i, hi⟩
      rw [← evalLe1_eq_const_add_dot3]
      simpa [evalOn, evalLe1] using hci
    let v : Fin 3 → ZMod p := ![c 1, c 2, c 3]
    by_cases hv : v = 0
    · have hc0_ne : c 0 ≠ 0 := by
        intro h0; apply hc0; ext k; fin_cases k
        · exact h0
        · exact congrFun hv 0
        · exact congrFun hv 1
        · exact congrFun hv 2
      have hA0 : A = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
        have := hvan i hi; change c 0 + dot3 v (f i) = 0 at this
        rw [hv] at this; simp [dot3] at this; exact hc0_ne this
      subst hA0; simp
    · have hle_filt : A.val.map f ≤ s.filter (fun x => dot3 v x = -c 0) := by
        have hfA : (A.val.map f).filter (fun x => dot3 v x = -c 0) = A.val.map f := by
          rw [Multiset.filter_eq_self]; intro y hy
          rcases Multiset.mem_map.mp hy with ⟨i, hi, rfl⟩
          have := hvan i hi; linear_combination this
        rw [← hfA]; exact Multiset.filter_le_filter _ hAs
      have hcard := Multiset.card_le_card hle_filt
      rw [Multiset.card_map, Finset.card_val] at hcard
      exact le_trans hcard (card_filter_affine_plane_le hp hp3 hno hv (-c 0))
  exact ⟨h1, h2, h3⟩

theorem quadric_rank_split_plane {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {f : ι → Fin 3 → ZMod p} {A : Finset ι} (c₁ : Fin 4 → ZMod p) :
    let A₁ := A.filter (fun i => evalLe1 c₁ (f i) = 0)
    let A₂ := A.filter (fun i => evalLe1 c₁ (f i) ≠ 0)
    vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A₂ ≤
      vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A -
        vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A₁ := by
  classical
  intro A₁ A₂
  set r₁ := vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A₁
  set r := vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A
  have hr₁_le : r₁ ≤ r := vecRank_mono (K := ZMod p) (fun i => monLe2Vec (f i)) (Finset.filter_subset _ A)
  obtain ⟨B₁, hB₁_sub, hB₁_ind, hB₁_card⟩ :=
    exists_vecIndep_basis (K := ZMod p) (fun i => monLe2Vec (f i)) A₁
  have hB₁_subA : B₁ ⊆ A := hB₁_sub.trans (Finset.filter_subset _ A)
  have hext : ∀ (S : Finset ι), B₁ ⊆ S → S ⊆ A → VecIndep (K := ZMod p) (fun i => monLe2Vec (f i)) S →
      ∃ B : Finset ι, S ⊆ B ∧ B ⊆ A ∧ VecIndep (K := ZMod p) (fun i => monLe2Vec (f i)) B ∧ B.card = r := by
    intro S hB₁S hSA hSind
    have hcard_le : S.card ≤ r := by
      rw [← vecRank_eq_card_of_vecIndep hSind]; exact vecRank_mono _ hSA
    generalize hd : r - S.card = diff
    induction diff generalizing S with
    | zero => exact ⟨S, Finset.Subset.rfl, hSA, hSind, by omega⟩
    | succ d ih =>
      have hlt : vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) S < r := by
        rw [vecRank_eq_card_of_vecIndep hSind]; omega
      have hex_add : ∃ x ∈ A, monLe2Vec (f x) ∉
          Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (S : Set ι)) := by
        by_contra hall; push Not at hall
        have hle : Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (A : Set ι)) ≤
            Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (S : Set ι)) := by
          rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact hall x hx
        have hfr : vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A ≤
            vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) S := Submodule.finrank_mono hle
        omega
      obtain ⟨x, hxA, hx_not⟩ := hex_add
      have hxS : x ∉ S := fun h => hx_not (Submodule.subset_span ⟨x, h, rfl⟩)
      have hind' : VecIndep (K := ZMod p) (fun i => monLe2Vec (f i)) (insert x S) :=
        (vecIndep_insert_iff hSind hxS).mpr hx_not
      have hsub' : insert x S ⊆ A := Finset.insert_subset_iff.mpr ⟨hxA, hSA⟩
      have hcard' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
      have hle' : (insert x S).card ≤ r := by
        rw [← vecRank_eq_card_of_vecIndep hind']; exact vecRank_mono _ hsub'
      obtain ⟨B, hSB, hBA, hBind, hBcard⟩ :=
        ih (insert x S) (hB₁S.trans (Finset.subset_insert x S)) hsub' hind' hle' (by omega)
      exact ⟨B, (Finset.subset_insert x S).trans hSB, hBA, hBind, hBcard⟩
  obtain ⟨B, hB₁B, hBA, hBind, hBcard⟩ := hext B₁ Finset.Subset.rfl hB₁_subA hB₁_ind
  let B₂ : Finset ι := B \ B₁
  have hB₂_card : B₂.card = r - r₁ := by rw [Finset.card_sdiff_of_subset hB₁B, hBcard, hB₁_card]
  have hspanB : Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (B : Set ι)) =
      Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (A : Set ι)) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hBA)))
    have hfrB : Module.finrank (ZMod p) (Submodule.span (ZMod p) ((fun i => monLe2Vec (f i)) '' (B : Set ι))) = r := by
      change vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) B = r
      rw [vecRank_eq_card_of_vecIndep hBind, hBcard]
    rw [hfrB]; exact le_rfl
  have hker_le : LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) B₂) ≤
      LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) A₂) := by
    intro c₂ hc₂
    rw [LinearMap.mem_ker]; ext ⟨i, hiA₂⟩
    have hvanB₂ : ∀ j ∈ B₂, evalLe1 c₂ (f j) = 0 := fun j hj => by
      have h := congrFun (LinearMap.mem_ker.mp hc₂) ⟨j, hj⟩
      simpa [evalOn, evalLe1] using h
    obtain ⟨q, hq⟩ := exists_mul_evalLe1 c₁ c₂
    have hvanB : ∀ j ∈ B, evalLe2 q (f j) = 0 := by
      intro j hj; rw [hq]
      by_cases hj1 : j ∈ B₁
      · rw [(Finset.mem_filter.mp (hB₁_sub hj1)).2, zero_mul]
      · rw [hvanB₂ j (Finset.mem_sdiff.mpr ⟨hj, hj1⟩), mul_zero]
    have hmem_span : monLe2Vec (f i) ∈ Submodule.span (ZMod p) ((fun j => monLe2Vec (f j)) '' (B : Set ι)) :=
      hspanB ▸ Submodule.subset_span ⟨i, (Finset.mem_filter.mp hiA₂).1, rfl⟩
    let φq : (Fin 10 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => ∑ k : Fin 10, q k * v k
        map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a u => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }
    have hφq_zero : φq (monLe2Vec (f i)) = 0 := by
      refine Submodule.span_induction ?_ (map_zero φq) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a _ _ hb => by rw [map_smul, hb, smul_zero]) hmem_span
      rintro _ ⟨j, hj, rfl⟩; exact hvanB j hj
    have hprod0 : evalLe1 c₁ (f i) * evalLe1 c₂ (f i) = 0 := by rw [← hq]; exact hφq_zero
    have hc2_eq0 : evalLe1 c₂ (f i) = 0 := (mul_eq_zero.mp hprod0).resolve_left (Finset.mem_filter.mp hiA₂).2
    simpa [evalOn, evalLe1] using hc2_eq0
  have hdimA₂ := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (f i)) A₂
  have hdimB₂ := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (f i)) B₂
  have hfr_le := Submodule.finrank_mono hker_le
  have hrkB₂_le : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) B₂ ≤ B₂.card := by
    have h1 := finrank_span_le_card (R := ZMod p) ((fun i => monLe1Vec (f i)) '' (B₂ : Set ι))
    have h2 : (((fun i => monLe1Vec (f i)) '' (B₂ : Set ι)).toFinset).card ≤ B₂.card := by
      have heq : ((fun i => monLe1Vec (f i)) '' (B₂ : Set ι)).toFinset = B₂.image (fun i => monLe1Vec (f i)) := by
        ext v; simp
      rw [heq]; exact Finset.card_image_le
    exact le_trans h1 h2
  omega

theorem card_le_of_vecRank_monLe2_le {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {f : ι → Fin 3 → ZMod p} {A : Finset ι} (hAs : A.val.map f ≤ s) :
    letI : Fact p.Prime := ⟨hp⟩
    let r₂ := vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A
    (r₂ ≤ 1 → A.card ≤ p - 1) ∧
    (r₂ ≤ 2 → A.card ≤ 2 * p - 2) ∧
    (r₂ ≤ 3 → A.card ≤ 4 * p - 3) ∧
    (r₂ ≤ 4 → A.card ≤ 5 * p - 4) ∧
    (r₂ ≤ 5 → A.card ≤ 6 * p - 5) ∧
    (r₂ ≤ 6 → A.card ≤ 8 * p - 6) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro r₂
  have h1le2 := vecRank_monLe1_le_monLe2 f A
  have hcaps1 := card_le_of_vecRank_monLe1_le hp hp3 hno hAs
  have hplane_split : r₂ ≤ 6 →
      A.card ≤ 4 * p - 3 ∨
      ∃ (A₁ A₂ : Finset ι), A.card = A₁.card + A₂.card ∧ A₁ ⊆ A ∧ A₂ ⊆ A ∧
        A₁.card ≤ 4 * p - 3 ∧ vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A₂ ≤ r₂ - 3 := by
    intro hr6
    by_cases hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 3
    · exact Or.inl (hcaps1.2.2 hr1)
    · have hr1_4 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A = 4 := by
        have hle4 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A ≤ 4 := by
          have := Submodule.finrank_le (Submodule.span (ZMod p) ((fun i => monLe1Vec (f i)) '' (A : Set ι)))
          rwa [Module.finrank_fin_fun] at this
        omega
      obtain ⟨B, hBA, hBind, hBcard⟩ := exists_vecIndep_basis (K := ZMod p) (fun i => monLe1Vec (f i)) A
      rw [hr1_4] at hBcard
      obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
      have hTrk : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) T = 3 := by
        rw [vecRank_eq_card_of_vecIndep (vecIndep_subset hBind hTB), hTcard]
      have hdimT := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (f i)) T
      have : Nontrivial (LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) T)) :=
        Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
      obtain ⟨⟨c₁, hc₁_ker⟩, hc₁_ne⟩ := exists_ne (0 : LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) T))
      have hc₁0 : c₁ ≠ 0 := fun h => hc₁_ne (Subtype.ext h)
      let A₁ := A.filter (fun i => evalLe1 c₁ (f i) = 0)
      let A₂ := A.filter (fun i => evalLe1 c₁ (f i) ≠ 0)
      have hTA₁ : T ⊆ A₁ := fun i hi => Finset.mem_filter.mpr ⟨hBA (hTB hi), by
        simpa [evalOn, evalLe1] using congrFun (LinearMap.mem_ker.mp hc₁_ker) ⟨i, hi⟩⟩
      have hr2_A₁ : 3 ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A₁ :=
        calc 3 = vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) T := hTrk.symm
          _ ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) T := vecRank_monLe1_le_monLe2 f T
          _ ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A₁ := vecRank_mono _ hTA₁
      have hA₂_rk := quadric_rank_split_plane (f := f) (A := A) c₁
      change vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A₂ ≤
        r₂ - vecRank (K := ZMod p) (fun i => monLe2Vec (f i)) A₁ at hA₂_rk
      have hA₁_rk1 : vecRank (K := ZMod p) (fun i => monLe1Vec (f i)) A₁ ≤ 3 := by
        have hdimA₁ := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (f i)) A₁
        have hc₁_mem : c₁ ∈ LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) A₁) := by
          rw [LinearMap.mem_ker]; ext ⟨i, hi⟩
          simpa [evalOn, evalLe1] using (Finset.mem_filter.mp hi).2
        have hge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i => monLe1Vec (f i)) A₁)) := by
          have hfr := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc₁_mem))
          rwa [finrank_span_singleton hc₁0] at hfr
        omega
      have hA₁_s : A₁.val.map f ≤ s :=
        le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ A))) hAs
      have hA₁_cap := (card_le_of_vecRank_monLe1_le hp hp3 hno hA₁_s).2.2 hA₁_rk1
      right
      refine ⟨A₁, A₂, (Finset.card_filter_add_card_filter_not (s := A) (p := fun i => evalLe1 c₁ (f i) = 0)).symm,
        Finset.filter_subset _ A, Finset.filter_subset _ A, hA₁_cap, by omega⟩
  refine ⟨fun h => hcaps1.1 (le_trans h1le2 h), fun h => hcaps1.2.1 (le_trans h1le2 h),
    fun h => hcaps1.2.2 (le_trans h1le2 h), ?_, ?_, ?_⟩
  · intro hr4
    rcases hplane_split (by omega) with h | ⟨A₁, A₂, hsum, _, hA₂A, h1c, h2rk⟩
    · omega
    · have h2c := (card_le_of_vecRank_monLe1_le hp hp3 hno
        (le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr hA₂A)) hAs)).1 (by omega)
      omega
  · intro hr5
    rcases hplane_split (by omega) with h | ⟨A₁, A₂, hsum, _, hA₂A, h1c, h2rk⟩
    · omega
    · have h2c := (card_le_of_vecRank_monLe1_le hp hp3 hno
        (le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr hA₂A)) hAs)).2.1 (by omega)
      omega
  · intro hr6
    rcases hplane_split hr6 with h | ⟨A₁, A₂, hsum, _, hA₂A, h1c, h2rk⟩
    · omega
    · have h2c := (card_le_of_vecRank_monLe1_le hp hp3 hno
        (le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr hA₂A)) hAs)).2.2 (by omega)
      omega

end EGZAndRankCaps

section Phi2Equivalence

def phi2ToMonLe2 (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    (Fin 10 → ZMod p) ≃ₗ[ZMod p] (Fin 10 → ZMod p) :=
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  { toFun := fun v =>
      ![v 0, v 3, v 2, v 1, v 3 + 2 * v 6, v 9, v 2 + 2 * v 5, v 8, v 7, v 1 + 2 * v 4]
    invFun := fun w =>
      ![w 0, w 3, w 2, w 1, (2 : ZMod p)⁻¹ * (w 9 - w 3), (2 : ZMod p)⁻¹ * (w 6 - w 2),
        (2 : ZMod p)⁻¹ * (w 4 - w 1), w 8, w 7, w 5]
    map_add' := fun u v => by ext k; fin_cases k <;> simp <;> ring
    map_smul' := fun c u => by ext k; fin_cases k <;> simp <;> ring
    left_inv := fun v => by
      ext k; fin_cases k <;> simp [h2ne]
    right_inv := fun w => by
      ext k; fin_cases k <;> simp [h2ne] }

lemma phi2ToMonLe2_apply (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (x : Fin 3 → ZMod p) :
    phi2ToMonLe2 p hp3 (phi2 p x) = monLe2Vec x := by
  ext k
  have h0 : phi2 p x 0 = 1 := coeff3_zero_zero_zero x
  have h1 : phi2 p x 1 = x 0 := coeff3_unit_0 x
  have h2 : phi2 p x 2 = x 1 := coeff3_unit_1 x
  have h3 : phi2 p x 3 = x 2 := coeff3_unit_2 x
  have h4 : phi2 p x 1 + 2 * phi2 p x 4 = x 0 * x 0 := coeff3_sq_0 x
  have h5 : phi2 p x 2 + 2 * phi2 p x 5 = x 1 * x 1 := coeff3_sq_1 x
  have h6 : phi2 p x 3 + 2 * phi2 p x 6 = x 2 * x 2 := coeff3_sq_2 x
  have h7 : phi2 p x 7 = x 0 * x 1 := by
    simp [phi2, coeff3, Nat.choose_zero_right, Nat.choose_one_right]
  have h8 : phi2 p x 8 = x 0 * x 2 := by
    simp [phi2, coeff3, Nat.choose_zero_right, Nat.choose_one_right]
  have h9 : phi2 p x 9 = x 1 * x 2 := by
    simp [phi2, coeff3, Nat.choose_zero_right, Nat.choose_one_right]
  fin_cases k
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h0]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h3]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h2]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h1]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h6, sq]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h9]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h5, sq]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h8]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h7]
  · simp [phi2ToMonLe2, monLe2Vec, monLe2, tripleLe2, tripleToMonom, monomEval, Fin.prod_univ_three, h4, sq]

lemma lRank_eq_vecRank_monLe2Vec {α : Type*} (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (S : α → Fin 3 → ZMod p) (X : Finset α) :
    lRank p S X = vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) X := by
  let e := phi2ToMonLe2 p hp3
  have himg : (fun i => monLe2Vec (S i)) '' (X : Set α) =
      e.toLinearMap '' ((fun i => phi2 p (S i)) '' (X : Set α)) := by
    ext w; simp [e, phi2ToMonLe2_apply]
  unfold lRank matroidRank vecRank
  rw [himg, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

lemma phi2_zero_mem_span_iff_monLe2Vec {α : Type*} (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (S : α → Fin 3 → ZMod p) (X : Finset α) :
    phi2 p 0 ∈ Submodule.span (ZMod p) (Set.range fun x : X => phi2 p (S x.val)) ↔
      monLe2Vec (0 : Fin 3 → ZMod p) ∈
        Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (X : Set α)) := by
  let e := phi2ToMonLe2 p hp3
  have hrange : Set.range (fun x : X => phi2 p (S x.val)) = (fun i => phi2 p (S i)) '' (X : Set α) := by
    ext w; simp
  have himg : (fun i => monLe2Vec (S i)) '' (X : Set α) =
      e.toLinearMap '' ((fun i => phi2 p (S i)) '' (X : Set α)) := by
    ext w; simp [e, phi2ToMonLe2_apply]
  rw [hrange, himg, ← Submodule.map_span, ← phi2ToMonLe2_apply p hp3 0]
  exact ⟨fun h => ⟨phi2 p 0, h, rfl⟩, fun ⟨v, hv, hveq⟩ => (e.injective hveq) ▸ hv⟩

end Phi2Equivalence

end

end DavenportC53
