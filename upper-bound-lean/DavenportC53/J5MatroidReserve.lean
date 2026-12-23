module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import DavenportC53.Rank78Support
public import DavenportC53.SmallPrimes

@[expose] public section

open scoped BigOperators


namespace DavenportC53

section ZeroSumAndLowRankCaps

lemma exists_subset_map_eq_of_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : α → β) : ∀ (A : Finset α) (t : Multiset β), t ≤ A.val.map S →
      ∃ I ⊆ A, I.val.map S = t := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro t ht
    have ht0 : t = 0 := Multiset.le_zero.mp (by simpa using ht)
    exact ⟨∅, Finset.Subset.rfl, by simp [ht0]⟩
  | @insert a A ha ih =>
    intro t ht
    have hmap : (insert a A).val.map S = S a ::ₘ A.val.map S := by
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
    rw [hmap] at ht
    by_cases hmem : S a ∈ t
    · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have ht' : t' ≤ A.val.map S := (Multiset.cons_le_cons_iff (S a)).mp ht
      obtain ⟨I, hIA, hIeq⟩ := ih t' ht'
      have haI : a ∉ I := fun h => ha (hIA h)
      refine ⟨insert a I, Finset.insert_subset_insert a hIA, ?_⟩
      rw [Finset.insert_val_of_notMem haI, Multiset.map_cons, hIeq]
    · have ht' : t ≤ A.val.map S := by
        rw [Multiset.le_iff_count] at ht ⊢
        intro x
        by_cases hx : x = S a
        · subst hx; simp [Multiset.count_eq_zero.mpr hmem]
        · have := ht x; rwa [Multiset.count_cons_of_ne hx] at this
      obtain ⟨I, hIA, hIeq⟩ := ih t ht'
      exact ⟨I, hIA.trans (Finset.subset_insert a A), hIeq⟩

private lemma not_hasZeroSumLe_add {N p r : ℕ}
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S) :
    ¬ HasZeroSumLe p ((Finset.univ : Finset (Fin N)).val.map S) := by
  rintro ⟨t, ht_le, ht_ne, ht_card, ht_sum⟩
  obtain ⟨I, _, hIeq⟩ := exists_subset_map_eq_of_le S Finset.univ t ht_le
  apply hno
  refine ⟨I, ?_, ?_, ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp; exact ht_ne (by simpa using hIeq.symm)
  · have hcard : I.card = t.card := by
      have := congrArg Multiset.card hIeq; simpa using this
    omega
  · change (I.val.map S).sum = 0; rw [hIeq]; exact ht_sum

lemma ne_zero_of_not_hasBoundedZeroSum {N p r : ℕ} (hp1 : 1 ≤ p)
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S) (x : Fin N) :
    S x ≠ 0 := fun hx => hno ⟨{x}, Finset.singleton_nonempty x, by simp; omega, by simp [hx]⟩

lemma card_point_cap {N p r : ℕ} [Fact p.Prime]
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (v : Fin 3 → ZMod p) :
    (Y.filter fun x => S x = v).card ≤ p - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_contra hgt
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (show p ≤ (Y.filter fun x => S x = v).card by omega)
  apply hno
  refine ⟨I, Finset.card_pos.mp (by omega), by omega, ?_⟩
  have hconst : ∑ x ∈ I, S x = ∑ _x ∈ I, v := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp (hIsub hx)).2
  rw [hconst, Finset.sum_const, hIcard]
  ext k; simp [nsmul_eq_mul]

lemma card_le_p_sub_one_of_hRank_le_one {N p r : ℕ} [Fact p.Prime]
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (hh : hRank p S Y ≤ 1) :
    Y.card ≤ p - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hY0 : Y = ∅
  · subst hY0; simp
  obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
  have hne0 : S y₀ ≠ 0 := ne_zero_of_not_hasBoundedZeroSum (by omega) hno y₀
  have hspan_eq : Submodule.span (ZMod p) (S '' (Y : Set (Fin N))) = Submodule.span (ZMod p) {S y₀} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr
        (show S y₀ ∈ S '' (Y : Set (Fin N)) from ⟨y₀, Finset.mem_coe.mpr hy₀, rfl⟩))
    · have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {S y₀}) = 1 := finrank_span_singleton hne0
      have hle := Submodule.finrank_mono
        (Submodule.span_mono (R := ZMod p) (Set.singleton_subset_iff.mpr (show S y₀ ∈ S '' (Y : Set (Fin N)) from ⟨y₀, Finset.mem_coe.mpr hy₀, rfl⟩)))
      unfold hRank matroidRank at hh
      omega
  have hline : ∀ y ∈ Y, ∃ c : ZMod p, S y = c • S y₀ := fun y hy => by
    have hmem : S y ∈ Submodule.span (ZMod p) {S y₀} :=
      hspan_eq ▸ Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  by_contra hgt
  obtain ⟨U, hUY, hUcard⟩ := Finset.exists_subset_card_eq (show p ≤ Y.card by omega)
  choose c hc using fun y : U => hline y.val (hUY y.property)
  let e : Fin p ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
  let T : Fin p → Fin 1 → ZMod p := fun i _ => c (e i)
  have hcong := olson_congruence_general p 1 p 1 p (pow_one p).symm (by omega) T
  have hex : ∃ J : Finset (Fin p), J.Nonempty ∧ ∑ i ∈ J, T i = 0 := by
    by_contra hall; push Not at hall
    have honly : (Finset.univ.filter fun J : Finset (Fin p) => ∑ i ∈ J, T i = 0) = {∅} := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hsum; by_contra hne; exact hall J (Finset.nonempty_iff_ne_empty.mpr hne) hsum
      · rintro rfl; simp
    rw [honly, Finset.sum_singleton, Finset.card_empty, pow_zero] at hcong
    exact one_ne_zero hcong
  obtain ⟨J, hJne, hJsum⟩ := hex
  let emb : Fin p ↪ Fin N := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  apply hno
  refine ⟨J.map emb, hJne.map, ?_, ?_⟩
  · rw [Finset.card_map]; have := Finset.card_le_univ J; simp at this; omega
  · rw [Finset.sum_map]
    calc ∑ i ∈ J, S (e i).val = ∑ i ∈ J, c (e i) • S y₀ := Finset.sum_congr rfl fun i _ => hc (e i)
      _ = (∑ i ∈ J, c (e i)) • S y₀ := by rw [Finset.sum_smul]
      _ = (0 : ZMod p) • S y₀ := by
          have h0 := congrFun hJsum 0
          simp only [Finset.sum_apply, Pi.zero_apply, T] at h0
          rw [h0]
      _ = 0 := zero_smul _ _

lemma card_le_three_p_sub_three_of_hRank_le_two {N p r : ℕ} [Fact p.Prime]
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (hh : hRank p S Y ≤ 2) :
    Y.card ≤ 3 * p - 3 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_contra hgt
  set W := Submodule.span (ZMod p) (S '' (Y : Set (Fin N)))
  have hWne : W ≠ ⊤ := fun htop => by
    have hfr : Module.finrank (ZMod p) W = 3 := by rw [htop, finrank_top, Module.finrank_fin_fun]
    unfold hRank matroidRank at hh; change Module.finrank (ZMod p) W ≤ 2 at hh; omega
  have hex_v : ∃ v : Fin 3 → ZMod p, v ∉ W := by
    by_contra hall; push Not at hall; exact hWne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨v, hv⟩ := hex_v
  obtain ⟨f, hf_v, hfW⟩ := W.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let w : Fin 3 → ZMod p := fun k => f (Pi.single k 1)
  have hf_eq : ∀ x : Fin 3 → ZMod p, f x = ∑ k : Fin 3, w k * x k := fun x => by
    have hx : x = ∑ k : Fin 3, x k • Pi.single k (1 : ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hw_ne : w ≠ 0 := fun h0 => by
    apply hf_v; rw [hf_eq]; simp [h0]
  have hYplane : ∀ y ∈ Y, ∑ k : Fin 3, w k * S y k = 0 := fun y hy => by
    rw [← hf_eq]
    have hmem : f (S y) ∈ W.map f := Submodule.mem_map.mpr ⟨S y, Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩, rfl⟩
    rwa [hfW, Submodule.mem_bot] at hmem
  let e : Fin Y.card ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let emb : Fin Y.card ↪ Fin N := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  obtain ⟨J, hJne, hJcard, hJsum⟩ :=
    hasBoundedZeroSum_of_linear_plane p (fun i : Fin Y.card => S (e i).val) w hw_ne
      (fun i => hYplane (e i).val (e i).property) (by omega)
  exact hno ⟨J.map emb, hJne.map, by rw [Finset.card_map]; omega, by rwa [Finset.sum_map]⟩

lemma card_le_four_p_sub_four_of_monLe1_le_three {N p r : ℕ} [Fact p.Prime]
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y ≤ 3) :
    Y.card ≤ 4 * p - 4 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hY0 : Y = ∅
  · subst hY0; simp
  have hdim := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (S i)) Y
  have : Nontrivial (LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) Y)) :=
    Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) Y))
  have hc0 : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
  have hYvan : ∀ y ∈ Y, evalLe1 c (S y) = 0 := fun y hy => by
    simpa [evalOn, evalLe1] using congrFun (LinearMap.mem_ker.mp hc_ker) ⟨y, hy⟩
  let w : Fin 3 → ZMod p := ![c 1, c 2, c 3]
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
    have h0 := hYvan y₀ hy₀
    rw [evalLe1_eq_const_add_dot3] at h0
    have hdot0 : dot3 w (S y₀) = 0 := by simp [w, hw0, dot3]
    change c 0 + dot3 w (S y₀) = 0 at h0
    rw [hdot0, add_zero] at h0
    apply hc0; ext k; fin_cases k
    · exact h0
    · exact congrFun hw0 0
    · exact congrFun hw0 1
    · exact congrFun hw0 2
  have hYplane : ∀ y ∈ Y, ∑ k : Fin 3, w k * S y k = -(c 0) := fun y hy => by
    have h0 := hYvan y hy
    rw [evalLe1_eq_const_add_dot3] at h0
    exact eq_neg_of_add_eq_zero_right h0
  by_contra hgt
  let e : Fin Y.card ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let emb : Fin Y.card ↪ Fin N := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  obtain ⟨J, hJcard, hJsum⟩ :=
    hasExactZeroSum_of_affine_plane p (fun i : Fin Y.card => S (e i).val) w hw_ne (-(c 0))
      (fun i => hYplane (e i).val (e i).property) (by omega)
  exact hno ⟨J.map emb, Finset.card_pos.mp (by rw [Finset.card_map]; omega),
    by rw [Finset.card_map]; omega, by rwa [Finset.sum_map]⟩

lemma card_affine_plane_cap {N p r : ℕ} [Fact p.Prime]
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (c : ZMod p) (hφ : φ ≠ 0) :
    (Y.filter fun x => φ (S x) = c).card ≤ 4 * p - 4 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let w : Fin 3 → ZMod p := fun k => φ (Pi.single k 1)
  have hφ_eq : ∀ x : Fin 3 → ZMod p, φ x = ∑ k : Fin 3, w k * x k := fun x => by
    have hx : x = ∑ k : Fin 3, x k • Pi.single k (1 : ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hw_ne : w ≠ 0 := fun h0 => hφ (LinearMap.ext fun x => by rw [hφ_eq]; simp [h0])
  set U := Y.filter fun x => φ (S x) = c
  by_contra hgt
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let emb : Fin U.card ↪ Fin N := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  obtain ⟨J, hJcard, hJsum⟩ :=
    hasExactZeroSum_of_affine_plane p (fun i : Fin U.card => S (e i).val) w hw_ne c
      (fun i => by rw [← hφ_eq]; exact (Finset.mem_filter.mp (e i).property).2) (by omega)
  exact hno ⟨J.map emb, Finset.card_pos.mp (by rw [Finset.card_map]; omega),
    by rw [Finset.card_map]; omega, by rwa [Finset.sum_map]⟩

lemma card_le_three_p_sub_three_of_rank_le_3 {N p r : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (hr2 : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y ≤ 3) :
    Y.card ≤ 3 * p - 3 := by
  have hno_ms := not_hasZeroSumLe_add hno
  have hYs : Y.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y))
  have h1le2 := vecRank_monLe1_le_monLe2 S Y
  by_cases hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y ≤ 2
  · have := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hYs).2.1 hr1
    omega
  have hr1_eq : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y = 3 := by omega
  obtain ⟨T, hTY, hTind, hTcard⟩ := exists_vecIndep_basis (K := ZMod p) (fun i => monLe1Vec (S i)) Y
  rw [hr1_eq] at hTcard
  have hTrk1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) T = 3 := by
    rw [vecRank_eq_card_of_vecIndep hTind, hTcard]
  have hTrk2 : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) T = 3 := by
    have h1 := vecRank_monLe1_le_monLe2 S T
    have h2 := vecRank_mono (K := ZMod p) (fun i => monLe2Vec (S i)) hTY
    omega
  have hsurj : Function.Surjective (evalOn (fun i => monLe1Vec (S i)) T) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hdim := LinearMap.finrank_range_add_finrank_ker (evalOn (fun i => monLe1Vec (S i)) T)
    have hdim2 := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (S i)) T
    rw [Module.finrank_fin_fun] at hdim
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTcard]
    omega
  have hci : ∀ t : T, ∃ c : Fin 4 → ZMod p, ∀ u : T, evalLe1 c (S u.val) = if u = t then 1 else 0 := by
    intro t
    obtain ⟨c, hc⟩ := hsurj (fun u : T => if u = t then 1 else 0)
    exact ⟨c, fun u => by simpa [evalOn, evalLe1] using congrFun hc u⟩
  choose c hc using hci
  have hspan1 : Submodule.span (ZMod p) ((fun i => monLe1Vec (S i)) '' (Y : Set (Fin N))) =
      Submodule.span (ZMod p) ((fun i => monLe1Vec (S i)) '' (T : Set (Fin N))) := by
    symm
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTY))) (by unfold vecRank at hr1_eq hTrk1; omega)
  have hspan2 : Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (Y : Set (Fin N))) =
      Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (T : Set (Fin N))) := by
    symm
    have hsub := Submodule.span_mono (R := ZMod p) (Set.image_mono (f := fun i => monLe2Vec (S i)) (Finset.coe_subset.mpr hTY))
    have hmono := Submodule.finrank_mono hsub
    exact Submodule.eq_of_le_of_finrank_eq hsub (by unfold vecRank at hr2 hTrk2; omega)
  have hsupp : ∀ y ∈ Y, ∃ t ∈ T, S y = S t := by
    intro y hy
    have hy1 : monLe1Vec (S y) ∈ Submodule.span (ZMod p) ((fun i => monLe1Vec (S i)) '' (T : Set (Fin N))) :=
      hspan1 ▸ Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩
    obtain ⟨α, hα⟩ := mem_span_image_iff_exists_sum.mp hy1
    have hα_eval : ∀ t : T, evalLe1 (c t) (S y) = α t.val := by
      intro t
      have hdot : ∑ k : Fin 4, c t k * monLe1Vec (S y) k =
          ∑ u ∈ T, α u * evalLe1 (c t) (S u) := by
        rw [← hα]
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold evalLe1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      change ∑ k : Fin 4, c t k * monLe1Vec (S y) k = α t.val
      rw [hdot, Finset.sum_eq_single t.val]
      · have := hc t t; simp at this; rw [this, mul_one]
      · intro u hu hne
        have := hc t ⟨u, hu⟩
        have hne' : (⟨u, hu⟩ : T) ≠ t := fun h => hne (congrArg Subtype.val h)
        simp [hne'] at this; rw [this, mul_zero]
      · intro h; exact absurd t.property h
    have hα_sum : ∑ u ∈ T, α u = 1 := by
      have h0 := congrFun hα 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monLe1Vec, Matrix.cons_val_zero, mul_one] at h0
      exact h0
    have hα_prod : ∀ t₁ t₂ : T, t₁ ≠ t₂ → α t₁.val * α t₂.val = 0 := by
      intro t₁ t₂ hne
      obtain ⟨q, hq⟩ := exists_mul_evalLe1 (c t₁) (c t₂)
      have hqT : ∀ u ∈ T, evalLe2 q (S u) = 0 := fun u hu => by
        rw [hq, hc t₁ ⟨u, hu⟩, hc t₂ ⟨u, hu⟩]
        by_cases h1 : (⟨u, hu⟩ : T) = t₁
        · simp [h1, hne]
        · simp [h1]
      have hy2 : monLe2Vec (S y) ∈ Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (T : Set (Fin N))) :=
        hspan2 ▸ Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩
      obtain ⟨β, hβ⟩ := mem_span_image_iff_exists_sum.mp hy2
      have hqy : evalLe2 q (S y) = 0 := by
        unfold evalLe2; rw [← hβ]
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u hu => ?_
        have h1 : ∑ k : Fin 10, q k * (β u * monLe2Vec (S u) k) = β u * evalLe2 q (S u) := by
          unfold evalLe2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hqT u hu, mul_zero]
      rw [hq, hα_eval t₁, hα_eval t₂] at hqy; exact hqy
    have hex_nz : ∃ t₀ ∈ T, α t₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ u ∈ T, α u = 0 := Finset.sum_eq_zero hall
      rw [hα_sum] at this; exact one_ne_zero this
    obtain ⟨t₀, ht₀, hnz⟩ := hex_nz
    have hother : ∀ u ∈ T, u ≠ t₀ → α u = 0 := fun u hu hne =>
      (mul_eq_zero.mp (hα_prod ⟨t₀, ht₀⟩ ⟨u, hu⟩ (fun h => hne (congrArg Subtype.val h).symm))).resolve_left hnz
    have hαt₀ : α t₀ = 1 := by
      rw [← hα_sum, Finset.sum_eq_single t₀ (fun u hu hne => hother u hu hne) (fun h => absurd ht₀ h)]
    refine ⟨t₀, ht₀, ?_⟩
    rw [Finset.sum_eq_single t₀ (fun u hu hne => by rw [hother u hu hne, zero_smul]) (fun h => absurd ht₀ h),
      hαt₀, one_smul] at hα
    ext k
    have hk := congrFun hα k.succ
    fin_cases k <;> simpa [monLe1Vec] using hk.symm
  have hsub : Y ⊆ T.biUnion (fun t => Y.filter fun y => S y = S t) := fun y hy => by
    obtain ⟨t, ht, heq⟩ := hsupp y hy
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hy, heq⟩⟩
  calc Y.card ≤ (T.biUnion (fun t => Y.filter fun y => S y = S t)).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (Y.filter fun y => S y = S t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, (p - 1) := Finset.sum_le_sum fun t _ => card_point_cap hno Y (S t)
    _ = 3 * (p - 1) := by rw [Finset.sum_const, hTcard, smul_eq_mul]
    _ = 3 * p - 3 := by omega

theorem sharp_low_rank_caps {N p r : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) :
    (lRank p S Y ≤ 3 → Y.card ≤ 3 * p - 3) ∧
    (lRank p S Y ≤ 4 → Y.card ≤ 4 * p - 4) ∧
    (lRank p S Y ≤ 5 → Y.card ≤ 5 * p - 5) ∧
    (lRank p S Y ≤ 6 → Y.card ≤ 7 * p - 7) := by
  have hl_eq : lRank p S Y = vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y :=
    lRank_eq_vecRank_monLe2Vec p hp3 S Y
  have hno_ms := not_hasZeroSumLe_add hno
  have hYs : Y.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y))
  have hc3 : lRank p S Y ≤ 3 → Y.card ≤ 3 * p - 3 := fun h =>
    card_le_three_p_sub_three_of_rank_le_3 hp3 hno Y (hl_eq ▸ h)
  have hc4 : lRank p S Y ≤ 4 → Y.card ≤ 4 * p - 4 := fun h => by
    by_contra hgt
    have h5 := lRank_ge_five_of_card_gt_affine_plane (p := p) S Y (by omega)
      (fun v => card_point_cap hno Y v) (fun φ c hφ => card_affine_plane_cap hno Y φ c hφ)
    omega
  have hsplit : ∀ k : ℕ, lRank p S Y ≤ k →
      Y.card ≤ 4 * p - 4 ∨
      ∃ (Y₁ Y₂ : Finset (Fin N)), Y.card = Y₁.card + Y₂.card ∧ Y₁ ⊆ Y ∧ Y₂ ⊆ Y ∧
        ((Y₁.card ≤ 3 * p - 3 ∧ vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y₂ ≤ k - 3) ∨
         (Y₁.card ≤ 4 * p - 4 ∧ vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y₂ ≤ k - 4)) := by
    intro k hk
    by_cases hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y ≤ 3
    · exact Or.inl (card_le_four_p_sub_four_of_monLe1_le_three hno Y hr1)
    have hr1_4 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y = 4 := by
      have hle4 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y ≤ 4 := by
        have := Submodule.finrank_le (Submodule.span (ZMod p) ((fun i => monLe1Vec (S i)) '' (Y : Set (Fin N))))
        rwa [Module.finrank_fin_fun] at this
      omega
    obtain ⟨B, hBY, hBind, hBcard⟩ := exists_vecIndep_basis (K := ZMod p) (fun i => monLe1Vec (S i)) Y
    rw [hr1_4] at hBcard
    obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
    have hTrk : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) T = 3 := by
      rw [vecRank_eq_card_of_vecIndep (vecIndep_subset hBind hTB), hTcard]
    have hdimT := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (S i)) T
    have : Nontrivial (LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) T)) :=
      Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
    obtain ⟨⟨c₁, hc₁_ker⟩, hc₁_ne⟩ := exists_ne (0 : LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) T))
    have hc₁0 : c₁ ≠ 0 := fun h => hc₁_ne (Subtype.ext h)
    let Y₁ := Y.filter (fun i => evalLe1 c₁ (S i) = 0)
    let Y₂ := Y.filter (fun i => evalLe1 c₁ (S i) ≠ 0)
    have hTY₁ : T ⊆ Y₁ := fun i hi => Finset.mem_filter.mpr ⟨hBY (hTB hi), by
      simpa [evalOn, evalLe1] using congrFun (LinearMap.mem_ker.mp hc₁_ker) ⟨i, hi⟩⟩
    have hr2_Y₁ : 3 ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y₁ :=
      calc 3 = vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) T := hTrk.symm
        _ ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) T := vecRank_monLe1_le_monLe2 S T
        _ ≤ vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y₁ := vecRank_mono _ hTY₁
    have hY₂_rk : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y₂ ≤
        vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y - vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y₁ :=
      quadric_rank_split_plane (f := S) (A := Y) c₁
    have hY₁_rk1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y₁ ≤ 3 := by
      have hdimY₁ := vecRank_add_finrank_vanish (p := p) (N := 4) (fun i => monLe1Vec (S i)) Y₁
      have hc₁_mem : c₁ ∈ LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) Y₁) := by
        rw [LinearMap.mem_ker]; ext ⟨i, hi⟩
        simpa [evalOn, evalLe1] using (Finset.mem_filter.mp hi).2
      have hge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker (evalOn (fun i => monLe1Vec (S i)) Y₁)) := by
        have hfr := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc₁_mem))
        rwa [finrank_span_singleton hc₁0] at hfr
      omega
    have hY₁_cap4 := card_le_four_p_sub_four_of_monLe1_le_three hno Y₁ hY₁_rk1
    have hsum : Y.card = Y₁.card + Y₂.card :=
      (Finset.card_filter_add_card_filter_not (s := Y) (p := fun i => evalLe1 c₁ (S i) = 0)).symm
    right
    refine ⟨Y₁, Y₂, hsum, Finset.filter_subset _ Y, Finset.filter_subset _ Y, ?_⟩
    by_cases hr3 : vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y₁ ≤ 3
    · left; refine ⟨card_le_three_p_sub_three_of_rank_le_3 hp3 hno Y₁ hr3, ?_⟩
      rw [hl_eq] at hk; omega
    · right; refine ⟨hY₁_cap4, ?_⟩
      rw [hl_eq] at hk; omega
  refine ⟨hc3, hc4, ?_, ?_⟩
  · intro h5
    rcases hsplit 5 h5 with h4 | ⟨Y₁, Y₂, hsum, _, hY₂Y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · omega
    · have hY₂s : Y₂.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
        Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y₂))
      have := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hY₂s).2.1 h2
      omega
    · have hY₂s : Y₂.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
        Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y₂))
      have := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hY₂s).1 h2
      omega
  · intro h6
    rcases hsplit 6 h6 with h4 | ⟨Y₁, Y₂, hsum, _, hY₂Y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · omega
    · have := card_le_four_p_sub_four_of_monLe1_le_three hno Y₂ h2
      omega
    · have hY₂s : Y₂.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
        Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y₂))
      have := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hY₂s).2.1 h2
      omega

lemma peel_r_zero_blocks_or_zeroSum_reiher_tight {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (t : ℕ) (U : Finset α) (hU : t = 0 ∨ 4 * p - 3 + 4 * (t - 1) ≤ U.card) (S : α → (Fin 3 → ZMod p)) :
    (∃ I ⊆ U, I.card = p ∧ ∑ x ∈ I, S x = 0) ∨
    (∃ (C : Fin t → Finset α) (μ : Fin t → α → ZMod p) (U' : Finset α),
      (∀ i, C i ⊆ U) ∧ U' ⊆ U ∧
      (∀ i, Disjoint (C i) U') ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      U.card - 4 * t ≤ U'.card ∧
      (∀ i, 1 - ∑ x ∈ C i, μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ 2)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  cases t with
  | zero =>
    right
    exact ⟨Fin.elim0, Fin.elim0, U, fun i => i.elim0, Finset.Subset.rfl, fun i => i.elim0,
      fun i => i.elim0, by simp, fun i => i.elim0⟩
  | succ t' =>
    have hU' : 4 * p - 3 + 4 * t' ≤ U.card := by
      rcases hU with h0 | hle
      · omega
      · simpa using hle
    rcases peel_r_zero_blocks_or_zeroSum_reiher p t' U hU' S with
      ⟨I, hIU, hIcard, hIsum⟩ | ⟨C, μ, U₁, hCU, hU₁U, hCU₁, hCdisj, hU₁card, hCJ⟩
    · exact Or.inl ⟨I, hIU, hIcard, hIsum⟩
    have hU₁_ge : 4 * p - 3 ≤ U₁.card := by omega
    by_cases hmem : phi1 p 0 ∈ Submodule.span (ZMod p) (Set.range (fun x : U₁ => phi1 p (S x.val)))
    · have hU₁ne : U₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C₀, μ₀, hC₀U₁, hC₀le, hC₀J⟩ := peel_one_zero_aff_block p U₁ hU₁ne S hmem
      let U' := U₁ \ C₀
      right
      refine ⟨Fin.cons C₀ C, Fin.cons μ₀ μ, U', ?_, Finset.sdiff_subset.trans hU₁U, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.cases (hC₀U₁.trans hU₁U) hCU j
      · intro j; refine Fin.cases Finset.disjoint_sdiff (fun i => (hCU₁ i).mono_right Finset.sdiff_subset) j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
        · exact absurd rfl hij
        · simp only [Fin.cons_zero, Fin.cons_succ]; exact (hCU₁ j').symm.mono_left hC₀U₁
        · simp only [Fin.cons_zero, Fin.cons_succ]; exact (hCU₁ i').mono_right hC₀U₁
        · simp only [Fin.cons_succ]; exact hCdisj (fun h => hij (congrArg Fin.succ h))
      · have hcard : U₁.card - 4 ≤ U'.card := by rw [Finset.card_sdiff_of_subset hC₀U₁]; omega
        omega
      · intro j; refine Fin.cases hC₀J hCJ j
    ·
      left
      set W := Submodule.span (ZMod p) (Set.range (fun x : U₁ => phi1 p (S x.val)))
      obtain ⟨f, hf0, hfWbot⟩ := W.exists_dual_map_eq_bot_of_notMem hmem inferInstance
      have hfW : ∀ v ∈ W, f v = 0 := fun v hv => by
        have hm : f v ∈ W.map f := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
        rwa [hfWbot, Submodule.mem_bot] at hm
      let c0 : ZMod p := f (Pi.single 0 1)
      let w : Fin 3 → ZMod p := fun j => f (Pi.single j.succ 1)
      have hf_eval : ∀ x : Fin 3 → ZMod p, f (phi1 p x) = c0 + ∑ j : Fin 3, w j * x j := fun x => by
        have hdecomp : phi1 p x = (1 : ZMod p) • Pi.single 0 1 + ∑ j : Fin 3, x j • Pi.single j.succ 1 := by
          ext k; refine Fin.cases ?_ (fun j => ?_) k
          · simp [phi1, coeff3_zero_zero_zero, Finset.sum_apply]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
              Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
            fin_cases j <;> simp [phi1, coeff3_unit_0, coeff3_unit_1, coeff3_unit_2]
        rw [hdecomp, map_add, map_smul, map_sum, one_smul]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hc0_ne : c0 ≠ 0 := by
        have h0 := hf_eval 0; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
        rwa [← h0]
      have hplane : ∀ u ∈ U₁, ∑ j : Fin 3, w j * S u j = -c0 := fun u hu => by
        have hfu : f (phi1 p (S u)) = 0 := hfW _ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
        rw [hf_eval (S u)] at hfu; exact eq_neg_of_add_eq_zero_right hfu
      have hw_ne : w ≠ 0 := fun hw0 => by
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
        have h1 := hplane u₀ hu₀; simp only [hw0, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
        exact hc0_ne (neg_eq_zero.mp h1.symm)
      let e : Fin U₁.card ≃ U₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe U₁)).symm
      let emb : Fin U₁.card ↪ α := ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h)⟩
      obtain ⟨J, hJcard, hJsum⟩ :=
        hasExactZeroSum_of_affine_plane p (fun i : Fin U₁.card => S (e i).1) w hw_ne (-c0)
          (fun i => hplane (e i).1 (e i).2) hU₁_ge
      refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJcard], by rwa [Finset.sum_map]⟩
      intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact hU₁U (e i).2

end ZeroSumAndLowRankCaps


section LmaxEdmondsReserve

private lemma descent_step_arith' {M L z F j yC xC uxC y'C lY lX lUX lY' hY' : ℕ} {Δ : ℤ}
    (hcard : uxC + y'C = yC + xC)
    (hlsub : lUX + lY' ≤ lY + lX)
    (hdefY : (yC : ℤ) - (M : ℤ) * 3 - (L : ℤ) * (lY : ℤ) ≥ (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1))
    (hdefX : (xC : ℤ) - (M : ℤ) * 3 - (L : ℤ) * (lX : ℤ) ≥ Δ - ((z : ℤ) - 1))
    (hdefUX : (uxC : ℤ) - (M : ℤ) * 3 - (L : ℤ) * (lUX : ℤ) ≤ Δ) :
    (y'C : ℤ) - (M : ℤ) * (hY' : ℤ) - (L : ℤ) * (lY' : ℤ) ≥
      (F : ℤ) - ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ) * (3 - (hY' : ℤ)) := by
  have h1 : (y'C : ℤ) + (uxC : ℤ) = (yC : ℤ) + (xC : ℤ) := by exact_mod_cast (by omega : y'C + uxC = yC + xC)
  have h2 : (lUX : ℤ) + (lY' : ℤ) ≤ (lY : ℤ) + (lX : ℤ) := by exact_mod_cast hlsub
  have hL0 : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg L
  have hLmul : (L : ℤ) * ((lUX : ℤ) + (lY' : ℤ)) ≤ (L : ℤ) * ((lY : ℤ) + (lX : ℤ)) :=
    mul_le_mul_of_nonneg_left h2 hL0
  push_cast; linarith

theorem reserve_descent_exists_packing_lmax {p : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    {M L z F lmax : ℕ} (S : α → (Fin 3 → ZMod p)) (R : Finset α)
    (hz : 1 ≤ z) (hFz : z ≤ F) (hlR : lRank p S R ≤ lmax)
    (hF : (F : ℤ) ≤ deficiency p M L S R)
    (hlow : ∀ X ⊆ R, hRank p S X < 3 → deficiency p M L S X ≤ 0)
    (hdrop : ∀ X ⊆ R, hRank p S X < 3 → lRank p S X ≤ lmax →
      deficiency p M L S X < (F : ℤ) - ((lmax - lRank p S X : ℕ) : ℤ) * ((z : ℤ) - 1) +
        (M : ℤ) * (3 - (hRank p S X : ℤ)))
    (hgeom : ∀ (Y : Finset α) (j : ℕ), Y ⊆ R → hRank p S Y = 3 → j + lRank p S Y ≤ lmax →
      (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1) →
      ∃ (B : Finset α) (a : Fin 3 → ZMod p), B ⊆ Y ∧ B.card = z ∧ ∀ x ∈ B, S x = a) :
    ∃ (B : Finset α) (a : Fin 3 → ZMod p)
      (I_lin : Fin M → Finset α) (I_quad : Fin L → Finset α),
      B ⊆ R ∧ B.card = z ∧ (∀ x ∈ B, S x = a) ∧
      (∀ m, I_lin m ⊆ R \ B) ∧ (∀ l, I_quad l ⊆ R \ B) ∧
      Pairwise (fun m₁ m₂ => Disjoint (I_lin m₁) (I_lin m₂)) ∧
      Pairwise (fun l₁ l₂ => Disjoint (I_quad l₁) (I_quad l₂)) ∧
      (∀ m l, Disjoint (I_lin m) (I_quad l)) ∧
      (∀ m, a ∈ Submodule.span (ZMod p) (S '' (I_lin m : Set α))) ∧
      (∀ l, phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (I_quad l : Set α))) := by
  obtain ⟨IR, XR, hIR, hXRU, hIR_eq, hXR_max, hIR_opt⟩ :=
    maxMixedPackingSize_eq_sub_max_deficiency (p := p) M L S R
  set Δ : ℤ := deficiency p M L S XR
  have hΔ_ge : (F : ℤ) ≤ Δ := hF.trans (hXR_max R Finset.Subset.rfl)
  have hwin : ∀ (B : Finset α) (a : Fin 3 → ZMod p),
      B ⊆ R → B.card = z → (∀ x ∈ B, S x = a) →
      (∀ X ⊆ R \ B, deficiency p M L S X ≤ Δ - (z : ℤ)) →
      ∃ (B : Finset α) (a : Fin 3 → ZMod p)
        (I_lin : Fin M → Finset α) (I_quad : Fin L → Finset α),
        B ⊆ R ∧ B.card = z ∧ (∀ x ∈ B, S x = a) ∧
        (∀ m, I_lin m ⊆ R \ B) ∧ (∀ l, I_quad l ⊆ R \ B) ∧
        Pairwise (fun m₁ m₂ => Disjoint (I_lin m₁) (I_lin m₂)) ∧
        Pairwise (fun l₁ l₂ => Disjoint (I_quad l₁) (I_quad l₂)) ∧
        (∀ m l, Disjoint (I_lin m) (I_quad l)) ∧
        (∀ m, a ∈ Submodule.span (ZMod p) (S '' (I_lin m : Set α))) ∧
        (∀ l, phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (I_quad l : Set α))) := by
    intro B a hBR hBcard hBa hdef_le
    obtain ⟨IB, XB, hIB, hXBU, hIB_eq, _, _⟩ :=
      maxMixedPackingSize_eq_sub_max_deficiency (p := p) M L S (R \ B)
    have hRB_card : (R \ B).card + B.card = R.card := Finset.card_sdiff_add_card_eq_card hBR
    have hIB_ge : packingSize IR ≤ packingSize IB := by have := hdef_le XB hXBU; omega
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hspan_all : ∀ t : Fin (M + L),
        mixedPsi p M L S t b₀ ∈ Submodule.span (ZMod p) (mixedPsi p M L S t '' (IB t : Set α)) := by
      intro t; by_contra hns
      let IB' : Fin (M + L) → Finset α := fun s => if s = t then insert b₀ (IB t) else IB s
      have hb₀_not : ∀ s, b₀ ∉ IB s := fun s hmem => (Finset.mem_sdiff.mp (hIB.1 s hmem)).2 hb₀
      have hIB'_pack : IsLinearPacking (ZMod p) (mixedPsi p M L S) R IB' := by
        refine ⟨?_, ?_, ?_⟩
        · intro s; simp only [IB']; split_ifs
          · exact Finset.insert_subset (hBR hb₀) ((hIB.1 t).trans Finset.sdiff_subset)
          · exact (hIB.1 s).trans Finset.sdiff_subset
        · intro s₁ s₂ hne
          by_cases hs1 : s₁ = t <;> by_cases hs2 : s₂ = t
          · exact absurd (hs1.trans hs2.symm) hne
          · simp only [IB', hs1, hs2, ↓reduceIte]; exact Finset.disjoint_insert_left.mpr ⟨hb₀_not s₂, hIB.2.1 (hs1 ▸ hne)⟩
          · simp only [IB', hs1, hs2, ↓reduceIte]; exact Finset.disjoint_insert_right.mpr ⟨hb₀_not s₁, hIB.2.1 (hs2 ▸ hne)⟩
          · simp only [IB', hs1, hs2, ↓reduceIte]; exact hIB.2.1 hne
        · intro s
          by_cases hs : s = t
          · subst s; have hIBt : IB' t = insert b₀ (IB t) := by simp [IB']
            rw [hIBt, linearIndependent_iff_sum_eq_zero]; intro c hcsum
            have hc0 : c b₀ = 0 := by
              by_contra hne0; rw [Finset.sum_insert (hb₀_not t)] at hcsum
              have h1 : mixedPsi p M L S t b₀ = (c b₀)⁻¹ • (- ∑ z ∈ IB t, c z • mixedPsi p M L S t z) := by
                have h2 := eq_neg_of_add_eq_zero_left hcsum
                rw [← h2, smul_smul, inv_mul_cancel₀ hne0, one_smul]
              apply hns; rw [h1]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun z hz =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, Finset.mem_coe.mpr hz, rfl⟩)))
            rw [Finset.sum_insert (hb₀_not t), hc0, zero_smul, zero_add] at hcsum
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzI
            · exact hc0
            · exact (linearIndependent_iff_sum_eq_zero.mp (hIB.2.2 t)) c hcsum z hzI
          · have hIBs : IB' s = IB s := by simp [IB', hs]
            rw [hIBs]; exact hIB.2.2 s
      have hsz' : packingSize IB' = packingSize IB + 1 := by
        unfold packingSize
        have h1 : ∀ s : Fin (M + L), (IB' s).card = (IB s).card + if s = t then 1 else 0 := fun s => by
          simp only [IB']; split_ifs with hs
          · subst s; rw [Finset.card_insert_of_notMem (hb₀_not t)]
          · omega
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hle := hIR_opt IB' hIB'_pack; omega
    refine ⟨B, a, fun m => IB (Fin.castAdd L m), fun l => IB (Fin.natAdd M l),
      hBR, hBcard, hBa, fun m => hIB.1 _, fun l => hIB.1 _,
      fun m₁ m₂ hne => hIB.2.1 (by intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))),
      fun l₁ l₂ hne => hIB.2.1 (by intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))),
      fun m l => hIB.2.1 (by intro h; have := congrArg Fin.val h; simp at this; omega), ?_, ?_⟩
    · intro m; have hs := hspan_all (Fin.castAdd L m)
      have hpsi : mixedPsi p M L S (Fin.castAdd L m) = fun x => embed3To10 p (S x) := by ext x; simp [mixedPsi, m.isLt]
      rw [hpsi] at hs; dsimp only at hs; rw [hBa b₀ hb₀] at hs
      exact (embed3To10_mem_span_iff S (IB (Fin.castAdd L m)) a).mp hs
    · intro l; have hs := hspan_all (Fin.natAdd M l)
      have hpsi : mixedPsi p M L S (Fin.natAdd M l) = fun x => phi2 p (S x) := by
        ext x; simp [mixedPsi, show ¬ (M + l.val < M) by omega]
      rw [hpsi] at hs; dsimp only at hs; rw [hBa b₀ hb₀] at hs; exact hs
  by_contra hno_win
  have hfail : ∀ (B : Finset α) (a : Fin 3 → ZMod p),
      B ⊆ R → B.card = z → (∀ x ∈ B, S x = a) →
      ∃ X ⊆ R \ B, deficiency p M L S X ≥ Δ - ((z : ℤ) - 1) := by
    intro B a hBR hBcard hBa; by_contra hle; push Not at hle
    exact hno_win (hwin B a hBR hBcard hBa fun X hX => by have := hle X hX; omega)
  have hdescent : ∀ j : ℕ, ∃ Y : Finset α,
      Y ⊆ R ∧ hRank p S Y = 3 ∧ j + lRank p S Y ≤ lmax ∧
      deficiency p M L S Y ≥ (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1) := by
    intro j; induction j with
    | zero =>
      have hhR : hRank p S R = 3 := by
        have hle3 : hRank p S R ≤ 3 := matroidRank_le_dim S R
        by_contra hne3; have := hlow R Finset.Subset.rfl (by omega); omega
      exact ⟨R, Finset.Subset.rfl, hhR, by omega, by simpa using hF⟩
    | succ j ih =>
      obtain ⟨Y, hYR, hhY, hlY, hdefY⟩ := ih
      have hYcard : (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) -
          (j : ℤ) * ((z : ℤ) - 1) := by
        unfold deficiency at hdefY; rw [hhY] at hdefY; push_cast at hdefY; linarith
      obtain ⟨B, a, hBY, hBcard, hBa⟩ := hgeom Y j hYR hhY hlY hYcard
      obtain ⟨X, hXRB, hdefX⟩ := hfail B a (hBY.trans hYR) hBcard hBa
      have hXR : X ⊆ R := hXRB.trans Finset.sdiff_subset
      have hnot_span : phi2 p a ∉ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (X : Set α)) := by
        intro hspan_phi2
        have hdisj_XB : Disjoint X B := Finset.disjoint_sdiff.symm.mono_left hXRB
        have hl_eq : lRank p S (X ∪ B) = lRank p S X := by
          apply le_antisymm _ (matroidRank_mono _ Finset.subset_union_left)
          apply Submodule.finrank_mono; rw [Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxB
          · exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxX, rfl⟩
          · dsimp only; rw [hBa x hxB]; exact hspan_phi2
        have hh_eq : hRank p S (X ∪ B) = hRank p S X := by
          apply le_antisymm _ (matroidRank_mono _ Finset.subset_union_left)
          apply Submodule.finrank_mono; rw [Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxB
          · exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxX, rfl⟩
          · rw [hBa x hxB]
            obtain ⟨c, hc⟩ := mem_span_image_iff_exists_sum.mp hspan_phi2
            rw [SetLike.mem_coe, mem_span_image_iff_exists_sum]
            refine ⟨c, ?_⟩; funext i; fin_cases i
            · have h1 := congrFun hc 1; rw [Finset.sum_apply] at h1 ⊢; simpa [phi2, coeff3_unit_0] using h1
            · have h2 := congrFun hc 2; rw [Finset.sum_apply] at h2 ⊢; simpa [phi2, coeff3_unit_1] using h2
            · have h3 := congrFun hc 3; rw [Finset.sum_apply] at h3 ⊢; simpa [phi2, coeff3_unit_2] using h3
        have hdef_XB : deficiency p M L S (X ∪ B) = deficiency p M L S X + (z : ℤ) := by
          unfold deficiency; rw [Finset.card_union_of_disjoint hdisj_XB, hBcard, hh_eq, hl_eq]; push_cast; ring
        have hleΔ := hXR_max (X ∪ B) (Finset.union_subset hXR (hBY.trans hYR)); linarith
      let Y' : Finset α := Y ∩ X
      have hlY'_lt : lRank p S Y' < lRank p S Y := by
        have hsub : Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y' : Set α)) <
            Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y : Set α)) := by
          apply lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
          intro heq
          obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          have hmemY : phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y : Set α)) :=
            Submodule.subset_span ⟨b₀, Finset.mem_coe.mpr (hBY hb₀), by dsimp only; rw [hBa b₀ hb₀]⟩
          rw [← heq] at hmemY
          exact hnot_span (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)) hmemY)
        exact Submodule.finrank_lt_finrank_of_lt hsub
      have hhX : hRank p S X = 3 := by
        have hle3 : hRank p S X ≤ 3 := matroidRank_le_dim S X
        by_contra hne3; have := hlow X hXR (by omega); omega
      have hhUX : hRank p S (Y ∪ X) = 3 :=
        le_antisymm (matroidRank_le_dim S (Y ∪ X)) (hhY ▸ matroidRank_mono S Finset.subset_union_left)
      have hcard_ui : (Y ∪ X).card + Y'.card = Y.card + X.card := Finset.card_union_add_card_inter Y X
      have hl_sub : lRank p S (Y ∪ X) + lRank p S Y' ≤ lRank p S Y + lRank p S X :=
        matroidRank_submodular (K := ZMod p) (fun x => phi2 p (S x)) Y X
      have hdef_UX_le : deficiency p M L S (Y ∪ X) ≤ Δ := hXR_max (Y ∪ X) (Finset.union_subset hYR hXR)
      have hdefY'_ge :
          deficiency p M L S Y' ≥ (F : ℤ) - ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) +
            (M : ℤ) * (3 - (hRank p S Y' : ℤ)) := by
        unfold deficiency at hdefY hdefX hdef_UX_le ⊢
        rw [hhY] at hdefY; rw [hhX] at hdefX; rw [hhUX] at hdef_UX_le
        exact descent_step_arith' hcard_ui hl_sub
          (by simpa using hdefY) (by simpa using hdefX) (by simpa using hdef_UX_le)
      have hY'R : Y' ⊆ R := Finset.inter_subset_left.trans hYR
      have hlY'_bound : j + 1 + lRank p S Y' ≤ lmax := by omega
      have hhY' : hRank p S Y' = 3 := by
        have hle3 : hRank p S Y' ≤ 3 := matroidRank_le_dim S Y'
        by_contra hne3
        have hdrop' := hdrop Y' hY'R (by omega) (by omega)
        have hj_le : ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) ≤ ((lmax - lRank p S Y' : ℕ) : ℤ) * ((z : ℤ) - 1) := by
          have hz0 : (0 : ℤ) ≤ (z : ℤ) - 1 := by omega
          have h1 : ((j + 1 : ℕ) : ℤ) ≤ ((lmax - lRank p S Y' : ℕ) : ℤ) := by exact_mod_cast (by omega : j + 1 ≤ lmax - lRank p S Y')
          exact mul_le_mul_of_nonneg_right h1 hz0
        linarith
      refine ⟨Y', hY'R, hhY', hlY'_bound, ?_⟩
      rw [hhY'] at hdefY'_ge; simpa using hdefY'_ge
  obtain ⟨_, _, _, hl, _⟩ := hdescent (lmax + 1)
  omega

private lemma exists_const_subset_of_image_lt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : α → β} {Y : Finset α} {z : ℕ} (hz : 1 ≤ z)
    (hlt : (z - 1) * (Y.image S).card < Y.card) :
    ∃ (B : Finset α) (a : β), B ⊆ Y ∧ B.card = z ∧ ∀ x ∈ B, S x = a := by
  have hex : ∃ a ∈ Y.image S, z ≤ (Y.filter fun x => S x = a).card := by
    by_contra hall; push Not at hall
    have hsum : Y.card = ∑ a ∈ Y.image S, (Y.filter fun x => S x = a).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem S hx)
    have hle : ∑ a ∈ Y.image S, (Y.filter fun x => S x = a).card ≤ ∑ _a ∈ Y.image S, (z - 1) :=
      Finset.sum_le_sum fun a ha => by have := hall a ha; omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle; omega
  obtain ⟨a, _, hge⟩ := hex
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
  exact ⟨B, a, hBsub.trans (Finset.filter_subset _ Y), hBcard, fun x hx => (Finset.mem_filter.mp (hBsub hx)).2⟩

theorem edmonds_reserve_contradiction_lmax {N p r d k_st M L z lmax F : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p)
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hlmax9 : lmax ≤ 9) (hz1 : 1 ≤ z) (hFz : z ≤ F)
    (hMLz : (k_st + L) + M + z = 2 * p - 1)
    (hM_lt : M ≤ p - 1) (hMd : M ≤ d + 2)
    (hlow1 : p - 1 ≤ M + L) (hlow2a : 2 * p - 2 ≤ 2 * M + 2 * L) (hlow2b : 3 * p - 3 ≤ 2 * M + 3 * L)
    (hdrop0 : (0 : ℤ) < (F : ℤ) - (lmax : ℤ) * ((z : ℤ) - 1) + 3 * (M : ℤ))
    (hdrop1 : ∀ l : ℕ, 1 ≤ l → l ≤ lmax →
      ((p - 1 : ℕ) : ℤ) - (M : ℤ) - (L : ℤ) * (l : ℤ) <
        (F : ℤ) - ((lmax - l : ℕ) : ℤ) * ((z : ℤ) - 1) + 2 * (M : ℤ))
    (hdrop2a : 2 ≤ lmax →
      ((2 * p - 2 : ℕ) : ℤ) - 2 * (M : ℤ) - 2 * (L : ℤ) <
        (F : ℤ) - ((lmax - 2 : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ))
    (hdrop2b : ∀ l : ℕ, 3 ≤ l → l ≤ lmax →
      ((3 * p - 3 : ℕ) : ℤ) - 2 * (M : ℤ) - (L : ℤ) * (l : ℤ) <
        (F : ℤ) - ((lmax - l : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ))
    (hgeom3 : 3 ≤ lmax → ((3 * p - 3 : ℕ) : ℤ) < 3 * (M : ℤ) + 3 * (L : ℤ) + (F : ℤ) - ((lmax - 3 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom4 : 4 ≤ lmax → ((4 * p - 4 : ℕ) : ℤ) < 3 * (M : ℤ) + 4 * (L : ℤ) + (F : ℤ) - ((lmax - 4 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom5 : 5 ≤ lmax → ((5 * p - 5 : ℕ) : ℤ) < 3 * (M : ℤ) + 5 * (L : ℤ) + (F : ℤ) - ((lmax - 5 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom6 : 6 ≤ lmax → ((7 * p - 7 : ℕ) : ℤ) < 3 * (M : ℤ) + 6 * (L : ℤ) + (F : ℤ) - ((lmax - 6 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom7 : 7 ≤ lmax → ((max (8 * p - 6) ((z - 1) * (p + 3)) : ℕ) : ℤ) <
      3 * (M : ℤ) + 7 * (L : ℤ) + (F : ℤ) - ((lmax - 7 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom8 : 8 ≤ lmax → ((max (8 * p - 6) ((z - 1) * (2 * p + 4)) : ℕ) : ℤ) <
      3 * (M : ℤ) + 8 * (L : ℤ) + (F : ℤ) - ((lmax - 8 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom9 : 9 ≤ lmax → ((max (8 * p - 6) ((z - 1) * (p * p + 3 * p - 4)) : ℕ) : ℤ) <
      3 * (M : ℤ) + 9 * (L : ℤ) + (F : ℤ) - ((lmax - 9 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (B_k : Fin k_st → Finset (Fin N))
    (hBkdisj : Pairwise (fun i j => Disjoint (B_k i) (B_k j)))
    (hBkPdisj : ∀ j i, Disjoint (B_k j) (P_blk i))
    (R : Finset (Fin N))
    (hRPdisj : ∀ i, Disjoint R (P_blk i))
    (hBkRdisj : ∀ j, Disjoint (B_k j) R)
    (hBkspan : ∀ j, ∀ u ∈ R, ∃ c : Fin N → ZMod p, ∑ x ∈ B_k j, c x • phi2 p (S x) = phi2 p (S u))
    (hR_not0 : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : R => phi2 p (S x.val)))
    (hR_lmax : lRank p S R ≤ lmax)
    (hR_card : 3 * M + lmax * L + F ≤ R.card) :
    False := by
  have hp3 : 3 ≤ p := by omega
  have hno_ms := not_hasZeroSumLe_add hno
  have hdefR : (F : ℤ) ≤ deficiency p M L S R := by
    unfold deficiency
    have hh3 : hRank p S R ≤ 3 := matroidRank_le_dim S R
    have hLmul : (L : ℤ) * (lRank p S R : ℤ) ≤ (L : ℤ) * (lmax : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hR_lmax) (Int.natCast_nonneg L)
    have hMmul : (M : ℤ) * (hRank p S R : ℤ) ≤ (M : ℤ) * 3 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hh3) (Int.natCast_nonneg M)
    have hRc : (3 * M + lmax * L + F : ℤ) ≤ (R.card : ℤ) := by exact_mod_cast hR_card
    linarith
  have hdef_cap : ∀ X : Finset (Fin N), hRank p S X < 3 →
      (hRank p S X = 0 → lRank p S X = 0 ∧ deficiency p M L S X = 0) ∧
      (hRank p S X = 1 → 1 ≤ lRank p S X ∧ deficiency p M L S X ≤ ((p - 1 : ℕ) : ℤ) - (M : ℤ) - (L : ℤ) * (lRank p S X : ℤ)) ∧
      (hRank p S X = 2 → lRank p S X = 2 → deficiency p M L S X ≤ ((2 * p - 2 : ℕ) : ℤ) - 2 * (M : ℤ) - 2 * (L : ℤ)) ∧
      (hRank p S X = 2 → 3 ≤ lRank p S X → deficiency p M L S X ≤ ((3 * p - 3 : ℕ) : ℤ) - 2 * (M : ℤ) - (L : ℤ) * (lRank p S X : ℤ)) := by
    intro X _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have hX0 : X = ∅ := by
        by_contra hne; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hxne : S x ≠ 0 := ne_zero_of_not_hasBoundedZeroSum (by omega) hno x
        have h1 : 1 ≤ hRank p S X := by
          have := Submodule.finrank_mono (Submodule.span_mono (R := ZMod p) (Set.singleton_subset_iff.mpr
            (show S x ∈ S '' (X : Set (Fin N)) from ⟨x, Finset.mem_coe.mpr hx, rfl⟩)))
          rwa [finrank_span_singleton hxne] at this
        omega
      subst hX0; simp [lRank, matroidRank, deficiency, h0]
    · intro h1
      have hl1 : 1 ≤ lRank p S X := h1 ▸ hRank_le_lRank S X
      have hcap := card_le_p_sub_one_of_hRank_le_one hno X (by omega)
      refine ⟨hl1, ?_⟩
      unfold deficiency; rw [h1]; push_cast
      have hcap' : (X.card : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hcap
      linarith
    · intro h2 hl2
      have hXs : X.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
        Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ X))
      have hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) X ≤ 2 := by
        have := vecRank_monLe1_le_monLe2 S X
        rw [← lRank_eq_vecRank_monLe2Vec p hp3 S X] at this; omega
      have hcap := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hXs).2.1 hr1
      unfold deficiency; rw [h2, hl2]; push_cast
      have hcap' : (X.card : ℤ) ≤ ((2 * p - 2 : ℕ) : ℤ) := by exact_mod_cast hcap
      linarith
    · intro h2 _
      have hcap := card_le_three_p_sub_three_of_hRank_le_two hno X (by omega)
      unfold deficiency; rw [h2]; push_cast
      have hcap' : (X.card : ℤ) ≤ ((3 * p - 3 : ℕ) : ℤ) := by exact_mod_cast hcap
      linarith
  have hlow : ∀ X ⊆ R, hRank p S X < 3 → deficiency p M L S X ≤ 0 := by
    intro X _ hh
    have hc := hdef_cap X hh
    have hl_ge := hRank_le_lRank S X
    interval_cases h : hRank p S X
    · linarith [(hc.1 rfl).2]
    · have ⟨hl1, hle⟩ := hc.2.1 rfl
      have hLle : (L : ℤ) ≤ (L : ℤ) * (lRank p S X : ℤ) := by
        have : (1 : ℤ) ≤ (lRank p S X : ℤ) := by exact_mod_cast hl1
        nlinarith [Int.natCast_nonneg L]
      have hlow1' : ((p - 1 : ℕ) : ℤ) ≤ (M : ℤ) + (L : ℤ) := by exact_mod_cast hlow1
      linarith
    · by_cases hl2 : lRank p S X = 2
      · have hle := hc.2.2.1 rfl hl2
        have h2a' : ((2 * p - 2 : ℕ) : ℤ) ≤ 2 * (M : ℤ) + 2 * (L : ℤ) := by exact_mod_cast hlow2a
        linarith
      · have hl3 : 3 ≤ lRank p S X := by omega
        have hle := hc.2.2.2 rfl hl3
        have hLle : 3 * (L : ℤ) ≤ (L : ℤ) * (lRank p S X : ℤ) := by
          have : (3 : ℤ) ≤ (lRank p S X : ℤ) := by exact_mod_cast hl3
          nlinarith [Int.natCast_nonneg L]
        have h2b' : ((3 * p - 3 : ℕ) : ℤ) ≤ 2 * (M : ℤ) + 3 * (L : ℤ) := by exact_mod_cast hlow2b
        linarith
  have hdrop : ∀ X ⊆ R, hRank p S X < 3 → lRank p S X ≤ lmax →
      deficiency p M L S X < (F : ℤ) - ((lmax - lRank p S X : ℕ) : ℤ) * ((z : ℤ) - 1) +
        (M : ℤ) * (3 - (hRank p S X : ℤ)) := by
    intro X _ hh hl_le
    have hc := hdef_cap X hh
    have hl_ge := hRank_le_lRank S X
    interval_cases h : hRank p S X
    · have ⟨hl0, hdef0⟩ := hc.1 rfl
      rw [hl0, hdef0, Nat.sub_zero]; push_cast; linarith
    · have ⟨hl1, hle⟩ := hc.2.1 rfl
      have hd1 := hdrop1 (lRank p S X) hl1 hl_le
      push_cast; linarith
    · by_cases hl2 : lRank p S X = 2
      · have hle := hc.2.2.1 rfl hl2
        have hd2 := hdrop2a (by omega)
        rw [hl2]; push_cast; linarith
      · have hl3 : 3 ≤ lRank p S X := by omega
        have hle := hc.2.2.2 rfl hl3
        have hd2 := hdrop2b (lRank p S X) hl3 hl_le
        push_cast; linarith
  have hgeom : ∀ (Y : Finset (Fin N)) (j : ℕ), Y ⊆ R → hRank p S Y = 3 → j + lRank p S Y ≤ lmax →
      (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1) →
      ∃ (B : Finset (Fin N)) (a : Fin 3 → ZMod p), B ⊆ Y ∧ B.card = z ∧ ∀ x ∈ B, S x = a := by
    intro Y j hYR hhY hjl hYcard
    have hl3 : 3 ≤ lRank p S Y := hhY ▸ hRank_le_lRank S Y
    have hj_le : (j : ℤ) * ((z : ℤ) - 1) ≤ ((lmax - lRank p S Y : ℕ) : ℤ) * ((z : ℤ) - 1) := by
      have hz0 : (0 : ℤ) ≤ (z : ℤ) - 1 := by omega
      have h1 : (j : ℤ) ≤ ((lmax - lRank p S Y : ℕ) : ℤ) := by exact_mod_cast (by omega : j ≤ lmax - lRank p S Y)
      exact mul_le_mul_of_nonneg_right h1 hz0
    have hcaps := sharp_low_rank_caps hp3 hno Y
    have hYs : Y.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
      Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y))
    have hl_eq : lRank p S Y = vecRank (K := ZMod p) (fun i => monLe2Vec (S i)) Y :=
      lRank_eq_vecRank_monLe2Vec p hp3 S Y
    have hlt_l : lRank p S Y ≤ 9 := by omega
    interval_cases hl : lRank p S Y
    · exfalso; have hc := hcaps.1 (by omega); have hg := hgeom3 (by omega)
      push_cast at hYcard hg; linarith [show (Y.card : ℤ) ≤ ((3 * p - 3 : ℕ) : ℤ) by exact_mod_cast hc]
    · exfalso; have hc := hcaps.2.1 (by omega); have hg := hgeom4 (by omega)
      push_cast at hYcard hg; linarith [show (Y.card : ℤ) ≤ ((4 * p - 4 : ℕ) : ℤ) by exact_mod_cast hc]
    · exfalso; have hc := hcaps.2.2.1 (by omega); have hg := hgeom5 (by omega)
      push_cast at hYcard hg; linarith [show (Y.card : ℤ) ≤ ((5 * p - 5 : ℕ) : ℤ) by exact_mod_cast hc]
    · exfalso; have hc := hcaps.2.2.2 (by omega); have hg := hgeom6 (by omega)
      push_cast at hYcard hg; linarith [show (Y.card : ℤ) ≤ ((7 * p - 7 : ℕ) : ℤ) by exact_mod_cast hc]
    · have hg := hgeom7 (by omega)
      have hY_gt : max (8 * p - 6) ((z - 1) * (p + 3)) < Y.card := by
        have : ((max (8 * p - 6) ((z - 1) * (p + 3)) : ℕ) : ℤ) < (Y.card : ℤ) := by push_cast at hYcard; linarith
        exact_mod_cast this
      have himg := card_image_le_p_add_3_of_rank_le_7 (Fact.out : p.Prime) hp3 hno_ms hYs (by omega) (by rw [← hl_eq])
      exact exists_const_subset_of_image_lt hz1 (by
        have h1 : (z - 1) * (Y.image S).card ≤ (z - 1) * (p + 3) := Nat.mul_le_mul_left _ himg
        omega)
    · have hg := hgeom8 (by omega)
      have hY_gt : max (8 * p - 6) ((z - 1) * (2 * p + 4)) < Y.card := by
        have : ((max (8 * p - 6) ((z - 1) * (2 * p + 4)) : ℕ) : ℤ) < (Y.card : ℤ) := by push_cast at hYcard; linarith
        exact_mod_cast this
      have himg := card_image_le_2p_add_4_of_rank_le_8 (Fact.out : p.Prime) hp3 hno_ms hYs (by omega) (by rw [← hl_eq])
      exact exists_const_subset_of_image_lt hz1 (by
        have h1 : (z - 1) * (Y.image S).card ≤ (z - 1) * (2 * p + 4) := Nat.mul_le_mul_left _ himg
        omega)
    · have hg := hgeom9 (by omega)
      have hY_gt : max (8 * p - 6) ((z - 1) * (p * p + 3 * p - 4)) < Y.card := by
        have : ((max (8 * p - 6) ((z - 1) * (p * p + 3 * p - 4)) : ℕ) : ℤ) < (Y.card : ℤ) := by push_cast at hYcard; linarith
        exact_mod_cast this
      have hY_not0 : monLe2Vec (0 : Fin 3 → ZMod p) ∉
          Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (Y : Set (Fin N))) := by
        rw [← phi2_zero_mem_span_iff_monLe2Vec p hp3 S Y]
        intro hmem; apply hR_not0
        have hsub : Submodule.span (ZMod p) (Set.range fun x : Y => phi2 p (S x.val)) ≤
            Submodule.span (ZMod p) (Set.range fun x : R => phi2 p (S x.val)) := by
          rw [Submodule.span_le]; rintro _ ⟨⟨x, hx⟩, rfl⟩
          exact Submodule.subset_span ⟨⟨x, hYR hx⟩, rfl⟩
        exact hsub hmem
      have himg := card_image_le_quadric_of_rank_9 (Fact.out : p.Prime) hp5 hno_ms hYs (by omega)
        (by rw [← hl_eq]) hY_not0
      exact exists_const_subset_of_image_lt hz1 (by
        have h1 : (z - 1) * (Y.image S).card ≤ (z - 1) * (p * p + 3 * p - 4) := Nat.mul_le_mul_left _ himg
        omega)
  obtain ⟨B, a, I_lin, I_quad, hBR, hBcard, hBa, hIlin_sub, hIquad_sub, hIlin_disj, hIquad_disj,
    hI_cross, hspan_lin, hspan_quad⟩ :=
    reserve_descent_exists_packing_lmax S R hz1 hFz hR_lmax hdefR hlow hdrop hgeom
  let R_all : Finset (Fin N) := R ∪ Finset.univ.biUnion B_k
  have hRall_P : ∀ i, Disjoint R_all (P_blk i) := fun i => by
    rw [Finset.disjoint_union_left]
    exact ⟨hRPdisj i, (Finset.disjoint_biUnion_left Finset.univ B_k (P_blk i)).mpr fun j _ => hBkPdisj j i⟩
  have hBR_all : B ⊆ R_all := hBR.trans Finset.subset_union_left
  let I_quad_all : Fin (k_st + L) → Finset (Fin N) := Fin.append B_k I_quad
  have hBdisj_Bk : ∀ j, Disjoint (B_k j) B := fun j => (hBkRdisj j).mono_right hBR
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  exact reserve_ep_contradiction (M := M) (L := k_st + L) (z := z) S hno (by omega) hM_lt hMd
    P_blk P_c hPdisj hPmem R_all B a hRall_P hBR_all hBcard hBa I_lin I_quad_all
    (fun m => Finset.subset_sdiff.mpr ⟨(hIlin_sub m).trans (Finset.sdiff_subset.trans Finset.subset_union_left),
      Finset.disjoint_sdiff.symm.mono_left (hIlin_sub m)⟩)
    (fun l => Fin.addCases
      (fun j => by
        simp only [I_quad_all, Fin.append_left]
        exact Finset.subset_sdiff.mpr ⟨(Finset.subset_biUnion_of_mem B_k (Finset.mem_univ j)).trans Finset.subset_union_right,
          hBdisj_Bk j⟩)
      (fun l' => by
        simp only [I_quad_all, Fin.append_right]
        exact Finset.subset_sdiff.mpr ⟨(hIquad_sub l').trans (Finset.sdiff_subset.trans Finset.subset_union_left),
          Finset.disjoint_sdiff.symm.mono_left (hIquad_sub l')⟩) l)
    hIlin_disj
    (by
      intro l₁ l₂ hne
      revert hne
      refine Fin.addCases (fun j₁ => ?_) (fun l₁' => ?_) l₁ <;>
        refine Fin.addCases (fun j₂ => ?_) (fun l₂' => ?_) l₂ <;> intro hne
      · simp only [I_quad_all, Fin.append_left]
        exact hBkdisj fun h => hne (by rw [h])
      · simp only [I_quad_all, Fin.append_left, Fin.append_right]
        exact (hBkRdisj j₁).mono_right ((hIquad_sub l₂').trans Finset.sdiff_subset)
      · simp only [I_quad_all, Fin.append_left, Fin.append_right]
        exact ((hBkRdisj j₂).mono_right ((hIquad_sub l₁').trans Finset.sdiff_subset)).symm
      · simp only [I_quad_all, Fin.append_right]
        exact hIquad_disj fun h => hne (by rw [h]))
    (fun m l => Fin.addCases
      (fun j => by
        simp only [I_quad_all, Fin.append_left]
        exact ((hBkRdisj j).mono_right ((hIlin_sub m).trans Finset.sdiff_subset)).symm)
      (fun l' => by simp only [I_quad_all, Fin.append_right]; exact hI_cross m l') l)
    hspan_lin
    (fun l => Fin.addCases
      (fun j => by
        simp only [I_quad_all, Fin.append_left]
        obtain ⟨c, hc⟩ := hBkspan j b₀ (hBR hb₀)
        rw [hBa b₀ hb₀] at hc
        exact mem_span_image_iff_exists_sum.mpr ⟨c, hc⟩)
      (fun l' => by simp only [I_quad_all, Fin.append_right]; exact hspan_quad l') l)

end LmaxEdmondsReserve


section J5DirectAndPeel

private lemma exists_subset_of_subfamily_prod_coeff_ne_zero {N p tot : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p)
    (D : Fin tot → Finset (Fin N)) (hDdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (sub : Fin tot → Finset (Finset (Fin N))) (w : Fin tot → Finset (Fin N) → ZMod p)
    (maxLen : Fin tot → ℕ)
    (hsub : ∀ j, ∀ T ∈ sub j, T ⊆ D j ∧ 1 ≤ T.card ∧ T.card ≤ maxLen j)
    (A : Finset (Fin tot)) (g : Fin 3 → ZMod p)
    (hcoeff : (∏ j ∈ A, ∑ T ∈ sub j, w j T •
      AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p)).coeff g ≠ 0) :
    ∃ I : Finset (Fin N), I ⊆ A.biUnion D ∧ A.card ≤ I.card ∧ I.card ≤ ∑ j ∈ A, maxLen j ∧
      ∑ x ∈ I, S x = g := by
  induction A using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hcoeff
    have hg0 : g = 0 := by
      by_contra hne; simp [Ne.symm hne] at hcoeff
    exact ⟨∅, Finset.empty_subset _, by simp, by simp, by simp [hg0]⟩
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
    obtain ⟨T, hTmem, hTnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hTnz
    have hmul_nz : (AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p) *
        ∏ j ∈ A, ∑ T' ∈ sub j, w j T' • AddMonoidAlgebra.single (∑ x ∈ T', S x) (1 : ZMod p)).coeff g ≠ 0 :=
      right_ne_zero_of_mul hTnz
    rw [coeff_single_one_mul] at hmul_nz
    obtain ⟨I', hI'sub, hI'lo, hI'hi, hI'sum⟩ := ih (g - ∑ x ∈ T, S x) hmul_nz
    obtain ⟨hTD, hT1, hTmax⟩ := hsub a T hTmem
    have hdisj_TI' : Disjoint T I' := by
      refine Disjoint.mono hTD hI'sub ?_
      exact (Finset.disjoint_biUnion_right (D a) A D).mpr fun j hj => hDdisj (fun h => ha (h ▸ hj))
    refine ⟨T ∪ I', Finset.union_subset (hTD.trans (Finset.subset_biUnion_of_mem D (Finset.mem_insert_self a A)))
      (hI'sub.trans (Finset.biUnion_subset_biUnion_of_subset_left D (Finset.subset_insert a A))), ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj_TI', Finset.card_insert_of_notMem ha]; omega
    · rw [Finset.card_union_of_disjoint hdisj_TI', Finset.sum_insert ha]; omega
    · rw [Finset.sum_union hdisj_TI', hI'sum]; abel

theorem direct_product_subfamily_contradiction {N p r tot : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (D : Fin tot → Finset (Fin N)) (hDdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (sub : Fin tot → Finset (Finset (Fin N))) (w : Fin tot → Finset (Fin N) → ZMod p)
    (maxLen : Fin tot → ℕ)
    (hsub : ∀ j, ∀ T ∈ sub j, T ⊆ D j ∧ 1 ≤ T.card ∧ T.card ≤ maxLen j)
    (hlen : ∑ j : Fin tot, maxLen j ≤ p + r)
    (hQmem : ∏ j : Fin tot, (1 - ∑ T ∈ sub j, w j T •
        AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p)) ∈ (augIdeal p p 3) ^ (3 * p - 2)) :
    False := by
  let H : Fin tot → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := fun j =>
    ∑ T ∈ sub j, w j T • AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p)
  have hQ0 : (∏ j : Fin tot, (1 - H j)) = 0 := by
    rw [augIdeal_cube_pow_eq_bot p] at hQmem; exact Ideal.mem_bot.mp hQmem
  have hexp : ∏ j : Fin tot, (1 - H j) = ∑ A ∈ (Finset.univ : Finset (Fin tot)).powerset,
      ((-1 : ZMod p) ^ A.card) • ∏ j ∈ A, H j := by
    rw [prod_one_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl fun A _ => by rw [Algebra.smul_def, map_pow, map_neg, map_one]
  have hcoeff0 : (∏ j : Fin tot, (1 - H j)).coeff 0 = 1 := by
    rw [hexp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (∅ : Finset (Fin tot))]
    · simp [AddMonoidAlgebra.one_def]
    · intro A _ hAne; by_contra hnz
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hnz
      obtain ⟨I, _, hIlo, hIhi, hIsum⟩ :=
        exists_subset_of_subfamily_prod_coeff_ne_zero S D hDdisj sub w maxLen hsub A 0 (right_ne_zero_of_mul hnz)
      have hIne : I.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAne)) hIlo)
      have hIle : I.card ≤ p + r := hIhi.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hlen)
      exact hno ⟨I, hIne, hIle, hIsum⟩
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
  rw [hQ0, AddMonoidAlgebra.coeff_zero] at hcoeff0
  exact zero_ne_one hcoeff0

lemma peel_t_rank9_bases_or_obstruction {N p : ℕ} [Fact p.Prime] (_hp3 : 3 ≤ p)
    (t : ℕ) (ht : 1 ≤ t) (S : Fin N → Fin 3 → ZMod p) (U : Finset (Fin N))
    (hlU : lRank p S U ≤ 9) :
    (lRank p S U = 9 ∧ ∃ B : Fin t → Finset (Fin N),
      (∀ j, B j ⊆ U) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ j, (B j).card = 9) ∧ (∀ j, lRank p S (B j) = 9)) ∨
    (∃ Y ⊆ U, lRank p S Y ≤ 8 ∧ U.card + 1 ≤ Y.card + t * (9 - lRank p S Y)) := by
  by_cases hl9 : lRank p S U = 9
  · obtain ⟨I, X, hI, hXU, hpack_eq, _, _⟩ :=
      maxMixedPackingSize_eq_sub_max_deficiency (p := p) 0 t S U
    have hI_le9 : ∀ j : Fin (0 + t), (I j).card ≤ 9 := fun j => by
      have hli : LinearIndependent (ZMod p) (fun x : I j => phi2 p (S x.val)) := by
        simpa [mixedPsi] using hI.2.2 j
      have hrk : lRank p S (I j) = (I j).card := matroidRank_eq_card_of_linearIndependent _ hli
      have hmono : lRank p S (I j) ≤ lRank p S U := matroidRank_mono _ (hI.1 j)
      omega
    have hpack_le : packingSize I ≤ 9 * t := by
      unfold packingSize
      calc ∑ j : Fin (0 + t), (I j).card ≤ ∑ _j : Fin (0 + t), 9 := Finset.sum_le_sum fun j _ => hI_le9 j
        _ = 9 * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add, mul_comm]
    by_cases hfull : packingSize I = 9 * t
    · left
      let B : Fin t → Finset (Fin N) := fun j => I ⟨j.val, by omega⟩
      have hB9 : ∀ j : Fin t, (B j).card = 9 := by
        intro j; by_contra hne
        have hlt : (B j).card < 9 := by have := hI_le9 ⟨j.val, by omega⟩; dsimp only [B] at hne ⊢; omega
        have hsum_lt : packingSize I < 9 * t := by
          unfold packingSize
          calc ∑ i : Fin (0 + t), (I i).card < ∑ _i : Fin (0 + t), 9 :=
                Finset.sum_lt_sum (fun i _ => hI_le9 i) ⟨⟨j.val, by omega⟩, Finset.mem_univ _, hlt⟩
            _ = 9 * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add, mul_comm]
        omega
      refine ⟨hl9, B, fun j => hI.1 _, fun i j hij => hI.2.1 (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))), hB9, ?_⟩
      intro j
      have hli : LinearIndependent (ZMod p) (fun x : B j => phi2 p (S x.val)) := by
        simpa [B, mixedPsi] using hI.2.2 ⟨j.val, by omega⟩
      unfold lRank
      rw [matroidRank_eq_card_of_linearIndependent _ hli, hB9 j]
    · right
      have hlX_le9 : lRank p S X ≤ 9 := (matroidRank_mono _ hXU).trans hlU
      have hXcard_ge : (U.card : ℤ) + 1 ≤ (X.card : ℤ) + (t : ℤ) * ((9 - lRank p S X : ℕ) : ℤ) := by
        unfold deficiency at hpack_eq
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hpack_eq
        have hlt : (packingSize I : ℤ) ≤ 9 * (t : ℤ) - 1 := by omega
        have hsub : ((9 - lRank p S X : ℕ) : ℤ) = 9 - (lRank p S X : ℤ) := by
          rw [Nat.cast_sub hlX_le9]; push_cast; ring
        rw [hsub]; linarith
      have hlX_le8 : lRank p S X ≤ 8 := by
        by_contra hgt; have hlX9 : lRank p S X = 9 := by omega
        rw [hlX9] at hXcard_ge
        have hXleU : X.card ≤ U.card := Finset.card_le_card hXU
        omega
      have hXnat : U.card + 1 ≤ X.card + t * (9 - lRank p S X) := by exact_mod_cast hXcard_ge
      exact ⟨X, hXU, hlX_le8, hXnat⟩
  · right
    have hl8 : lRank p S U ≤ 8 := by omega
    have hge1 : 1 ≤ t * (9 - lRank p S U) := by
      have : 1 ≤ 9 - lRank p S U := by omega
      nlinarith
    exact ⟨U, Finset.Subset.rfl, hl8, by omega⟩

theorem j5_direct_or_rank78_obstruction {N p r b k5 k2 k1 : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hk5 : 1 ≤ k5)
    (hlen : b + 2 * k5 + k2 + k1 ≤ p + r)
    (hdeg : 3 * p - 2 ≤ 3 * b + 5 * k5 + 2 * k2 + k1)
    (B3 : Fin b → Finset (Fin N)) (lam3 : Fin b → Fin N → ZMod p)
    (hB3disj : Pairwise (fun i j => Disjoint (B3 i) (B3 j)))
    (hB3lam : ∀ j, ∑ x ∈ B3 j, lam3 j x • phi2 p (S x) = phi2 p 0)
    (U0 : Finset (Fin N)) (hB3U0 : ∀ j, Disjoint (B3 j) U0)
    (hU0_not0 : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : U0 => phi2 p (S x.val)))
    (hU0_j5 : 8 * p - 5 ≤ U0.card)
    (hU0_k2 : k2 = 0 ∨ 18 * k5 + (4 * p - 3) + 4 * (k2 - 1) ≤ U0.card)
    (hU0_k1 : 18 * k5 + 4 * k2 + k1 ≤ U0.card) :
    ∃ Y ⊆ U0, lRank p S Y ≤ 8 ∧ U0.card + 1 ≤ Y.card + 2 * k5 * (9 - lRank p S Y) := by
  have hp3 : 3 ≤ p := by omega
  have hno_ms := not_hasZeroSumLe_add hno
  have hlU0 : lRank p S U0 ≤ 9 := by
    have hfr := finrank_span_le_pred_of_not_mem U0 (fun x => phi2 p (S x)) (phi2 p 0) hU0_not0
    have hrange : Set.range (fun x : U0 => phi2 p (S x.val)) = (fun x => phi2 p (S x)) '' (U0 : Set (Fin N)) := by
      ext v; simp
    unfold lRank matroidRank; rwa [← hrange]
  rcases peel_t_rank9_bases_or_obstruction hp3 (2 * k5) (by omega) S U0 hlU0 with
    ⟨hlU0_9, B9, hB9U0, hB9disj, hB9card, hB9rk⟩ | hobs
  · exfalso
    let U_used : Finset (Fin N) := Finset.univ.biUnion B9
    let U_rem : Finset (Fin N) := U0 \ U_used
    have hUused_sub : U_used ⊆ U0 := Finset.biUnion_subset.mpr fun j _ => hB9U0 j
    have hUused_card : U_used.card = 18 * k5 := by
      rw [Finset.card_biUnion (fun i _ j _ hne => hB9disj hne)]
      simp [hB9card]; ring
    have hUrem_card : U0.card - 18 * k5 ≤ U_rem.card := by
      have := Finset.card_sdiff_add_card_eq_card hUused_sub; dsimp only [U_rem]; omega
    have hguard2 : k2 = 0 ∨ 4 * p - 3 + 4 * (k2 - 1) ≤ U_rem.card := by
      rcases hU0_k2 with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)
    rcases peel_r_zero_blocks_or_zeroSum_reiher_tight p k2 U_rem hguard2 S with
      ⟨I, _, hIcard, hIsum⟩ | ⟨C2, μ2, U_rem2, hC2sub, hUrem2sub, hC2Urem2, hC2disj, hUrem2_card, hC2J2⟩
    · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
    obtain ⟨S1_set, hS1sub, hS1card⟩ := Finset.exists_subset_card_eq (show k1 ≤ U_rem2.card by omega)
    obtain ⟨e1⟩ : Nonempty (Fin k1 ≃ S1_set) := ⟨(Fintype.equivFinOfCardEq (by simp [hS1card])).symm⟩
    have hU0_not0_m : monLe2Vec (0 : Fin 3 → ZMod p) ∉
        Submodule.span (ZMod p) ((fun i => monLe2Vec (S i)) '' (U0 : Set (Fin N))) :=
      (phi2_zero_mem_span_iff_monLe2Vec p hp3 S U0).not.mp hU0_not0
    have hU0s : U0.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
      Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ U0))
    have hJ5_ex : ∀ j : Fin k5,
        let B1 := B9 ⟨2 * j.val, by omega⟩
        let B2 := B9 ⟨2 * j.val + 1, by omega⟩
        let sub := B1.image ({·}) ∪ (B1 ×ˢ B2).image (fun ij => {ij.1, ij.2})
        (∀ T ∈ sub, T ⊆ B1 ∪ B2 ∧ 1 ≤ T.card ∧ T.card ≤ 2) ∧
        ∃ w : Finset (Fin N) → ZMod p,
          (1 : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) -
              ∑ T ∈ sub, w T • AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p) ∈
            (augIdeal p p 3) ^ 5 := by
      intro j
      have hres := exists_j5_block_of_rank9 (Fact.out : p.Prime) hp5 hno_ms hU0s hU0_j5
        (hB9U0 ⟨2 * j.val, by omega⟩) (hB9U0 ⟨2 * j.val + 1, by omega⟩)
        (hB9disj (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
        (by rw [← lRank_eq_vecRank_monLe2Vec p hp3 S U0]; exact hlU0_9)
        (by rw [← lRank_eq_vecRank_monLe2Vec p hp3 S _]; exact hB9rk _)
        (by rw [← lRank_eq_vecRank_monLe2Vec p hp3 S _]; exact hB9rk _)
        hU0_not0_m
      rcases hres with ⟨hsub, w, hw1, hmom⟩
      exact ⟨hsub, w, j5_block_mem_augIdeal_pow5 hp5 S _ w hw1 hmom⟩
    choose hJ5_sub w5 hJ5_mem using hJ5_ex
    let tot := b + k5 + k2 + k1
    let D : Fin tot → Finset (Fin N) := fun idx =>
      if h1 : idx.val < b then B3 ⟨idx.val, h1⟩
      else if h2 : idx.val < b + k5 then
        B9 ⟨2 * (idx.val - b), by omega⟩ ∪ B9 ⟨2 * (idx.val - b) + 1, by omega⟩
      else if h3 : idx.val < b + k5 + k2 then C2 ⟨idx.val - b - k5, by omega⟩
      else {(e1 ⟨idx.val - b - k5 - k2, by omega⟩).val}
    let sub : Fin tot → Finset (Finset (Fin N)) := fun idx =>
      if h1 : idx.val < b then (B3 ⟨idx.val, h1⟩).image ({·})
      else if h2 : idx.val < b + k5 then
        let B1 := B9 ⟨2 * (idx.val - b), by omega⟩
        let B2 := B9 ⟨2 * (idx.val - b) + 1, by omega⟩
        B1.image ({·}) ∪ (B1 ×ˢ B2).image (fun ij => {ij.1, ij.2})
      else if h3 : idx.val < b + k5 + k2 then (C2 ⟨idx.val - b - k5, by omega⟩).image ({·})
      else {{(e1 ⟨idx.val - b - k5 - k2, by omega⟩).val}}
    let w : Fin tot → Finset (Fin N) → ZMod p := fun idx T =>
      if h1 : idx.val < b then
        if h : ∃ x ∈ B3 ⟨idx.val, h1⟩, ({x} : Finset (Fin N)) = T then lam3 ⟨idx.val, h1⟩ h.choose else 0
      else if h2 : idx.val < b + k5 then w5 ⟨idx.val - b, by omega⟩ T
      else if h3 : idx.val < b + k5 + k2 then
        if h : ∃ x ∈ C2 ⟨idx.val - b - k5, by omega⟩, ({x} : Finset (Fin N)) = T then
          μ2 ⟨idx.val - b - k5, by omega⟩ h.choose else 0
      else 1
    let maxLen : Fin tot → ℕ := fun idx =>
      if idx.val < b then 1 else if idx.val < b + k5 then 2 else 1
    let deg : Fin tot → ℕ := fun idx =>
      if idx.val < b then 3 else if idx.val < b + k5 then 5 else if idx.val < b + k5 + k2 then 2 else 1
    have hDdisj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
      intro i j hne
      have hB9_Urem : ∀ q : Fin (2 * k5), Disjoint (B9 q) U_rem := fun q =>
        Finset.disjoint_sdiff.mono_left (Finset.subset_biUnion_of_mem B9 (Finset.mem_univ q))
      dsimp only [D]
      split_ifs
      · exact hB3disj fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      · exact (hB3U0 _).mono_right (Finset.union_subset (hB9U0 _) (hB9U0 _))
      · exact (hB3U0 _).mono_right ((hC2sub _).trans Finset.sdiff_subset)
      · exact (hB3U0 _).mono_right (Finset.singleton_subset_iff.mpr (Finset.sdiff_subset (hUrem2sub (hS1sub (e1 _).property))))
      · exact ((hB3U0 _).mono_right (Finset.union_subset (hB9U0 _) (hB9U0 _))).symm
      · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        have hne' : i.val - b ≠ j.val - b := fun h => hne (Fin.ext (by omega))
        exact ⟨⟨hB9disj (fun h => hne' (by have := congrArg Fin.val h; dsimp at this; omega)),
          hB9disj (fun h => hne' (by have := congrArg Fin.val h; dsimp at this; omega))⟩,
          ⟨hB9disj (fun h => hne' (by have := congrArg Fin.val h; dsimp at this; omega)),
          hB9disj (fun h => hne' (by have := congrArg Fin.val h; dsimp at this; omega))⟩⟩
      · exact Finset.disjoint_union_left.mpr ⟨(hB9_Urem _).mono_right (hC2sub _), (hB9_Urem _).mono_right (hC2sub _)⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨(hB9_Urem _).mono_right (Finset.singleton_subset_iff.mpr (hUrem2sub (hS1sub (e1 _).property))),
           (hB9_Urem _).mono_right (Finset.singleton_subset_iff.mpr (hUrem2sub (hS1sub (e1 _).property)))⟩
      · exact ((hB3U0 _).mono_right ((hC2sub _).trans Finset.sdiff_subset)).symm
      · exact (Finset.disjoint_union_left.mpr ⟨(hB9_Urem _).mono_right (hC2sub _), (hB9_Urem _).mono_right (hC2sub _)⟩).symm
      · exact hC2disj fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · exact (hC2Urem2 _).mono_right (Finset.singleton_subset_iff.mpr (hS1sub (e1 _).property))
      · exact ((hB3U0 _).mono_right (Finset.singleton_subset_iff.mpr (Finset.sdiff_subset (hUrem2sub (hS1sub (e1 _).property))))).symm
      · exact (Finset.disjoint_union_left.mpr
          ⟨(hB9_Urem _).mono_right (Finset.singleton_subset_iff.mpr (hUrem2sub (hS1sub (e1 _).property))),
           (hB9_Urem _).mono_right (Finset.singleton_subset_iff.mpr (hUrem2sub (hS1sub (e1 _).property)))⟩).symm
      · exact ((hC2Urem2 _).mono_right (Finset.singleton_subset_iff.mpr (hS1sub (e1 _).property))).symm
      · rw [Finset.disjoint_singleton]
        intro heq
        have := e1.injective (Subtype.ext heq)
        have hv := congrArg Fin.val this; dsimp at hv
        exact hne (Fin.ext (by omega))
    have hsub_ok : ∀ idx, ∀ T ∈ sub idx, T ⊆ D idx ∧ 1 ≤ T.card ∧ T.card ≤ maxLen idx := by
      intro idx T hT
      dsimp only [sub, D, maxLen] at hT ⊢
      split_ifs at hT ⊢ with h1 h2 h3
      · rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr hx, by simp, by simp⟩
      · exact hJ5_sub ⟨idx.val - b, by omega⟩ T hT
      · rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr hx, by simp, by simp⟩
      · rw [Finset.mem_singleton] at hT; subst hT; exact ⟨Finset.Subset.rfl, by simp, by simp⟩
    have hlen_sum : ∑ idx : Fin tot, maxLen idx = b + 2 * k5 + k2 + k1 := by
      have h1 : ∀ idx : Fin tot, maxLen idx = 1 + (if b ≤ idx.val ∧ idx.val < b + k5 then 1 else 0) := fun idx => by
        dsimp only [maxLen]; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole]
      have hfilt : (Finset.univ.filter fun idx : Fin tot => b ≤ idx.val ∧ idx.val < b + k5).card = k5 := by
        have hcr : (Finset.univ.filter fun idx : Fin tot => b ≤ idx.val ∧ idx.val < b + k5).card =
            (Finset.Ico b (b + k5)).card := by
          refine Finset.card_bij (fun idx _ => idx.val) ?_ ?_ ?_
          · intro idx hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
          · intro a _ c _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        rw [Nat.card_Ico] at hcr; omega
      simp only [Nat.cast_id, hfilt]; omega
    have hdeg_sum : ∑ idx : Fin tot, deg idx = 3 * b + 5 * k5 + 2 * k2 + k1 := by
      have h1 : ∀ idx : Fin tot, deg idx =
          1 + (if idx.val < b then 2 else 0) + (if b ≤ idx.val ∧ idx.val < b + k5 then 4 else 0) +
          (if b + k5 ≤ idx.val ∧ idx.val < b + k5 + k2 then 1 else 0) := fun idx => by
        dsimp only [deg]; split_ifs <;> omega
      have hcnt : ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ tot →
          (Finset.univ.filter fun idx : Fin tot => lo ≤ idx.val ∧ idx.val < hi).card = hi - lo := by
        intro lo hi hlo hhi
        have hcr : (Finset.univ.filter fun idx : Fin tot => lo ≤ idx.val ∧ idx.val < hi).card =
            (Finset.Ico lo hi).card := by
          refine Finset.card_bij (fun idx _ => idx.val) ?_ ?_ ?_
          · intro idx h; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp h).2
          · intro a _ c _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        rwa [Nat.card_Ico] at hcr
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have s1 : (∑ idx : Fin tot, if idx.val < b then 2 else 0) = 2 * b := by
        have hfeq : (Finset.univ.filter fun idx : Fin tot => idx.val < b) =
            (Finset.univ.filter fun idx : Fin tot => 0 ≤ idx.val ∧ idx.val < b) := by
          ext idx; simp
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
          hfeq, hcnt 0 b (by omega) (by omega)]; omega
      have s2 : (∑ idx : Fin tot, if b ≤ idx.val ∧ idx.val < b + k5 then 4 else 0) = 4 * k5 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
          hcnt b (b + k5) (by omega) (by omega)]; omega
      have s3 : (∑ idx : Fin tot, if b + k5 ≤ idx.val ∧ idx.val < b + k5 + k2 then 1 else 0) = k2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
          hcnt (b + k5) (b + k5 + k2) (by omega) (by omega)]; omega
      rw [s1, s2, s3]; omega
    have hterm_mem : ∀ idx ∈ (Finset.univ : Finset (Fin tot)),
        1 - ∑ T ∈ sub idx, w idx T • AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p) ∈
          (augIdeal p p 3) ^ deg idx := by
      intro idx _
      dsimp only [sub, w, deg]
      split_ifs with h1 h2 h3
      · rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
        have hsum_eq : ∑ x ∈ B3 ⟨idx.val, h1⟩,
            (if h : ∃ y ∈ B3 ⟨idx.val, h1⟩, ({y} : Finset (Fin N)) = {x} then lam3 ⟨idx.val, h1⟩ h.choose else 0) •
              AddMonoidAlgebra.single (∑ z ∈ ({x} : Finset (Fin N)), S z) (1 : ZMod p) =
            ∑ x ∈ B3 ⟨idx.val, h1⟩, lam3 ⟨idx.val, h1⟩ x • AddMonoidAlgebra.single (S x) (1 : ZMod p) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hex : ∃ y ∈ B3 ⟨idx.val, h1⟩, ({y} : Finset (Fin N)) = {x} := ⟨x, hx, rfl⟩
          simp only [hex, ↓reduceDIte, Finset.sum_singleton, Finset.singleton_injective hex.choose_spec.2]
        rw [hsum_eq]
        have hm := ((augIdeal p p 3) ^ 3).neg_mem (block_sub_single_mem_pow3 p (B3 ⟨idx.val, h1⟩)
          (lam3 ⟨idx.val, h1⟩) S 0 (phi2_eq_implies_degLt3_3 p _ _ S 0 (hB3lam ⟨idx.val, h1⟩)))
        simpa [AddMonoidAlgebra.one_def] using hm
      · exact hJ5_mem ⟨idx.val - b, by omega⟩
      · rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
        have hsum_eq : ∑ x ∈ C2 ⟨idx.val - b - k5, by omega⟩,
            (if h : ∃ y ∈ C2 ⟨idx.val - b - k5, by omega⟩, ({y} : Finset (Fin N)) = {x} then
              μ2 ⟨idx.val - b - k5, by omega⟩ h.choose else 0) •
              AddMonoidAlgebra.single (∑ z ∈ ({x} : Finset (Fin N)), S z) (1 : ZMod p) =
            ∑ x ∈ C2 ⟨idx.val - b - k5, by omega⟩,
              μ2 ⟨idx.val - b - k5, by omega⟩ x • AddMonoidAlgebra.single (S x) (1 : ZMod p) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hex : ∃ y ∈ C2 ⟨idx.val - b - k5, by omega⟩, ({y} : Finset (Fin N)) = {x} := ⟨x, hx, rfl⟩
          simp only [hex, ↓reduceDIte, Finset.sum_singleton, Finset.singleton_injective hex.choose_spec.2]
        rw [hsum_eq]; exact hC2J2 ⟨idx.val - b - k5, by omega⟩
      · simp only [Finset.sum_singleton, one_smul, pow_one]
        have hm := (augIdeal p p 3).neg_mem (single_sub_one_mem_augIdeal p p 3 (S (e1 ⟨idx.val - b - k5 - k2, by omega⟩).val))
        simpa using hm
    have hQmem : ∏ idx : Fin tot, (1 - ∑ T ∈ sub idx, w idx T • AddMonoidAlgebra.single (∑ x ∈ T, S x) (1 : ZMod p)) ∈
        (augIdeal p p 3) ^ (3 * p - 2) :=
      Ideal.pow_le_pow_right (by omega) (prod_mem_ideal_pow_deg (augIdeal p p 3) Finset.univ _ deg hterm_mem)
    exact direct_product_subfamily_contradiction S hno D hDdisj sub w maxLen hsub_ok (by omega) hQmem
  · exact hobs

lemma steinitz_branch_caseB_dimR {N p r d m1 m2 k dimR : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hS0 : ∀ x : Fin N, S x ≠ 0)
    (hm : m2 + m1 = 2 * p - 2) (hm1_pos : 1 ≤ m1) (hk_m1 : k + m1 ≤ p - 1) (hk_m2 : k ≤ m2)
    (hd : 3 * p - 2 ≤ d + (3 * p - m1))
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (S' R : Finset (Fin N)) (hPS'disj : ∀ t, Disjoint (P_blk t) S') (hRS' : R ⊆ S')
    (B_k : Fin k → Finset (Fin N)) (lam_k : Fin k → Fin N → ZMod p)
    (hBkS' : ∀ j, B_k j ⊆ S') (hBkR : ∀ j, Disjoint (B_k j) R)
    (hBkdisj : Pairwise (fun i j => Disjoint (B_k i) (B_k j)))
    (hBklam : ∀ j, ∑ x ∈ B_k j, lam_k j x • phi2 p (S x) = phi2 p 0)
    (hBkspan : ∀ j, ∀ u ∈ R, ∃ c : Fin N → ZMod p, ∑ x ∈ B_k j, c x • phi2 p (S x) = phi2 p (S u))
    (hD : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (fun x : R => phi2 p (S x.val)))) ≤ dimR)
    (hR_enough : dimR * (m2 - k) + 3 * m1 - min (2 * m1) (k - ((p - 1) / 3 - m1)) + 1 ≤ R.card) :
    False := by
  let U_supp : Fin k → Finset (Fin N) := fun j => (B_k j).filter (fun x => lam_k j x ≠ 0)
  have hU3 : ∀ j, 3 ≤ (U_supp j).card := fun j =>
    phi2_zero_support_ge_three p (B_k j) (lam_k j) S (fun x _ => hS0 x) (hBklam j)
  have hUdisj : Pairwise (fun j₁ j₂ => Disjoint (U_supp j₁) (U_supp j₂)) := fun j₁ j₂ hne =>
    (hBkdisj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hline : ∀ d0 : Fin 3 → ZMod p, d0 ≠ 0 →
      ((Finset.univ : Finset (Fin N)).filter (fun a => projDir (S a) = d0)).card ≤ p - 1 := by
    intro d0 hd0
    have h := card_on_line_lt_prime p S Finset.univ
      (fun I _ hIne hIle hsum => hno ⟨I, hIne, by omega, hsum⟩) d0 hd0
    have heq : Finset.univ.filter (fun a : Fin N => projDir (S a) = d0) =
        Finset.univ.filter (fun a : Fin N => S a ≠ 0 ∧ projDir (S a) = d0) := by ext a; simp [hS0 a]
    rw [heq]; exact h
  obtain ⟨x_sw, P_bkt, hx_sw_mem, hPbkt_sub, hPbkt_disj, hPbkt_le2, hPbkt_dir, hPbkt_sum⟩ :=
    two_pack_buckets p k m1 hm1_pos S Finset.univ (fun a _ => hS0 a) hline
      U_supp (fun _ => Finset.subset_univ _) hUdisj hU3
  obtain ⟨B_rem, R₁, hBremR, hR₁R, hBremR₁, hBremdisj, hR₁card, hBremspan⟩ :=
    peel_many_subspace_bases (m2 - k) dimR R (fun x => phi2 p (S x)) hD
  have hP_disj_R₁ : ∀ t, Disjoint (P_bkt t) R₁ := fun t => by
    rw [Finset.disjoint_left]; intro a haP haR₁
    rcases Finset.mem_image.mp (hPbkt_sub t haP) with ⟨j, _, rfl⟩
    exact Finset.disjoint_left.mp (hBkR j) (Finset.mem_filter.mp (hx_sw_mem j)).1 (hR₁R haR₁)
  obtain ⟨E_bkt, R₂, hEbktR₁, hR₂R₁, hEbktR₂, hEbktdisj, hR₂card, hEbktspan⟩ :=
    peel_many_zero_seeded_phi1 m1 S P_bkt R₁ hP_disj_R₁ (fun _ u _ => hS0 u) hPbkt_le2 hPbkt_dir
  have hR₂ne : R₂.Nonempty := by
    have hsum_rem : ∑ t : Fin m1, (3 - (P_bkt t).card) = 3 * m1 - ∑ t : Fin m1, (P_bkt t).card := by
      have hadd : (∑ t : Fin m1, (3 - (P_bkt t).card)) + (∑ t : Fin m1, (P_bkt t).card) = 3 * m1 := by
        rw [← Finset.sum_add_distrib]
        have h3 : ∀ t : Fin m1, (3 - (P_bkt t).card) + (P_bkt t).card = 3 := fun t => by have := hPbkt_le2 t; omega
        rw [Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      omega
    rw [hsum_rem] at hR₂card
    have hmul : (m2 - k) * dimR = dimR * (m2 - k) := Nat.mul_comm _ _
    exact Finset.card_pos.mp (by omega)
  obtain ⟨a_star, ha_star⟩ := hR₂ne
  let B_fin : Fin (2 * p - 1) → Finset (Fin N ⊕ Fin (k + m1)) := fun j =>
    if h1 : j.val < k then
      insert (Sum.inr ⟨j.val, by omega⟩) (((B_k ⟨j.val, h1⟩).erase (x_sw ⟨j.val, h1⟩)).image Sum.inl)
    else if h2 : j.val < m2 then (B_rem ⟨j.val - k, by omega⟩).image Sum.inl
    else if h3 : j.val < m2 + m1 then
      insert (Sum.inr ⟨k + (j.val - m2), by omega⟩) ((P_bkt ⟨j.val - m2, by omega⟩ ∪ E_bkt ⟨j.val - m2, by omega⟩).image Sum.inl)
    else {Sum.inl a_star}
  have hx_sw_in_Bk : ∀ j : Fin k, x_sw j ∈ B_k j := fun j => (Finset.mem_filter.mp (hx_sw_mem j)).1
  have hBfin_disj : Pairwise (fun j₁ j₂ => Disjoint (B_fin j₁) (B_fin j₂)) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro y hy1 hy2
    cases y with
    | inr t =>
      have htag : ∀ j : Fin (2 * p - 1), Sum.inr t ∈ B_fin j →
          (j.val < k ∧ t.val = j.val) ∨ (m2 ≤ j.val ∧ j.val < m2 + m1 ∧ t.val = k + (j.val - m2)) := by
        intro j hj; dsimp only [B_fin] at hj; split_ifs at hj with h1 h2 h3
        · rcases Finset.mem_insert.mp hj with hEq | hj'
          · exact Or.inl ⟨h1, congrArg Fin.val (Sum.inr.inj hEq)⟩
          · rcases Finset.mem_image.mp hj' with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hj with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_insert.mp hj with hEq | hj'
          · exact Or.inr ⟨by omega, h3, congrArg Fin.val (Sum.inr.inj hEq)⟩
          · rcases Finset.mem_image.mp hj' with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rw [Finset.mem_singleton] at hj; exact absurd hj.symm Sum.inl_ne_inr
      rcases htag j₁ hy1 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases htag j₂ hy2 with ⟨_, _⟩ | ⟨_, _, _⟩
      · exact hne (Fin.ext (by omega))
      · omega
      · omega
      · exact hne (Fin.ext (by omega))
    | inl x =>
      have hloc : ∀ j : Fin (2 * p - 1), Sum.inl x ∈ B_fin j →
          (∃ h1 : j.val < k, x ∈ (B_k ⟨j.val, h1⟩).erase (x_sw ⟨j.val, h1⟩)) ∨
          (∃ _ : ¬ j.val < k, ∃ _ : j.val < m2, x ∈ B_rem ⟨j.val - k, by omega⟩) ∨
          (∃ _ : ¬ j.val < m2, ∃ _ : j.val < m2 + m1,
            x ∈ P_bkt ⟨j.val - m2, by omega⟩ ∨ x ∈ E_bkt ⟨j.val - m2, by omega⟩) ∨
          (j.val = 2 * p - 2 ∧ x = a_star) := by
        intro j hj; dsimp only [B_fin] at hj; split_ifs at hj with h1 h2 h3
        · rcases Finset.mem_insert.mp hj with h0 | hj'
          · exact absurd h0 Sum.inl_ne_inr
          · rcases Finset.mem_image.mp hj' with ⟨a, ha, hEq⟩; cases hEq; exact Or.inl ⟨h1, ha⟩
        · rcases Finset.mem_image.mp hj with ⟨a, ha, hEq⟩; cases hEq; exact Or.inr (Or.inl ⟨h1, h2, ha⟩)
        · rcases Finset.mem_insert.mp hj with h0 | hj'
          · exact absurd h0 Sum.inl_ne_inr
          · rcases Finset.mem_image.mp hj' with ⟨a, ha, hEq⟩; cases hEq
            exact Or.inr (Or.inr (Or.inl ⟨h2, h3, Finset.mem_union.mp ha⟩))
        · rw [Finset.mem_singleton] at hj; cases hj; exact Or.inr (Or.inr (Or.inr ⟨by have := j.isLt; omega, rfl⟩))
      have hP_is_xsw : ∀ t, x ∈ P_bkt t → ∃ j₀ : Fin k, x = x_sw j₀ := fun t hx => by
        rcases Finset.mem_image.mp (hPbkt_sub t hx) with ⟨j₀, _, hEq⟩; exact ⟨j₀, hEq.symm⟩
      have hnot_Bk_and_R : ∀ j : Fin k, x ∈ B_k j → x ∈ R → False :=
        fun j hx1 hx2 => Finset.disjoint_left.mp (hBkR j) hx1 hx2
      have hnot_xsw_in_erase : ∀ (j₀ j : Fin k), x = x_sw j₀ → x ∈ (B_k j).erase (x_sw j) → False := by
        intro j₀ j rfl hmem; rw [Finset.mem_erase] at hmem
        by_cases hj : j₀ = j
        · subst hj; exact hmem.1 rfl
        · exact Finset.disjoint_left.mp (hBkdisj hj) (hx_sw_in_Bk j₀) hmem.2
      rcases hloc j₁ hy1 with ⟨h1, hx1⟩ | ⟨_, h2, hx1⟩ | ⟨_, h3, hx1 | hx1⟩ | ⟨h1, rfl⟩ <;>
      rcases hloc j₂ hy2 with ⟨h1', hx2⟩ | ⟨_, h2', hx2⟩ | ⟨_, h3', hx2 | hx2⟩ | ⟨h2', hx2⟩
      · exact Finset.disjoint_left.mp (hBkdisj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))))
          (Finset.mem_of_mem_erase hx1) (Finset.mem_of_mem_erase hx2)
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx1) (hBremR _ hx2)
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩; exact hnot_xsw_in_erase j₀ _ hEq hx1
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx1) (hR₁R (hEbktR₁ _ hx2))
      · subst hx2; exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx1) (hR₁R (hR₂R₁ ha_star))
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx2) (hBremR _ hx1)
      · exact Finset.disjoint_left.mp (hBremdisj (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩; exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hBremR _ hx1)
      · exact Finset.disjoint_left.mp (hBremR₁ _) hx1 (hEbktR₁ _ hx2)
      · subst hx2; exact Finset.disjoint_left.mp (hBremR₁ _) hx1 (hR₂R₁ ha_star)
      · rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩; exact hnot_xsw_in_erase j₀ _ hEq hx2
      · rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩; exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hBremR _ hx2)
      · exact Finset.disjoint_left.mp (hPbkt_disj (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩; exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hEbktR₁ _ hx2))
      · subst hx2; rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩; exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hR₂R₁ ha_star))
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx2) (hR₁R (hEbktR₁ _ hx1))
      · exact Finset.disjoint_left.mp (hBremR₁ _) hx2 (hEbktR₁ _ hx1)
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩; exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hEbktR₁ _ hx1))
      · exact Finset.disjoint_left.mp (hEbktdisj (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · subst hx2; exact Finset.disjoint_left.mp (hEbktR₂ _) hx1 ha_star
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx2) (hR₁R (hR₂R₁ ha_star))
      · exact Finset.disjoint_left.mp (hBremR₁ _) hx2 (hR₂R₁ ha_star)
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩; exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hR₂R₁ ha_star))
      · exact Finset.disjoint_left.mp (hEbktR₂ _) hx2 ha_star
      · exact hne (Fin.ext (by omega))
  have hBPfin_disj : ∀ (j : Fin (2 * p - 1)) (t : Fin r) (x : Fin N), Sum.inl x ∈ B_fin j → x ∉ P_blk t := by
    intro j t x hx
    have hxS' : x ∈ S' := by
      dsimp only [B_fin] at hx; split_ifs at hx with h1 h2 h3
      · rcases Finset.mem_insert.mp hx with h0 | hx'
        · exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hx' with ⟨a, ha, hEq⟩; cases hEq; exact hBkS' _ (Finset.mem_of_mem_erase ha)
      · rcases Finset.mem_image.mp hx with ⟨a, ha, hEq⟩; cases hEq; exact hRS' (hBremR _ ha)
      · rcases Finset.mem_insert.mp hx with h0 | hx'
        · exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hx' with ⟨a, ha, hEq⟩; cases hEq
          rcases Finset.mem_union.mp ha with haP | haE
          · rcases Finset.mem_image.mp (hPbkt_sub _ haP) with ⟨j₀, _, rfl⟩; exact hBkS' j₀ (hx_sw_in_Bk j₀)
          · exact hRS' (hR₁R (hEbktR₁ _ haE))
      · rw [Finset.mem_singleton] at hx; cases hx; exact hRS' (hR₁R (hR₂R₁ ha_star))
    exact Finset.disjoint_right.mp (hPS'disj t) hxS'
  let deg : Fin (2 * p - 1) → ℕ := fun j => if j.val < m2 then 3 else if j.val < m2 + m1 then 2 else 0
  have hcoeffs : ∀ j : Fin (2 * p - 1),
      ∃ cj : (Fin N ⊕ Fin (k + m1)) → ZMod p,
        ((∑ y ∈ B_fin j, cj y • AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) -
          AddMonoidAlgebra.single (S a_star) 1 ∈ (augIdeal p p 3) ^ deg j) ∧
        (j.val = 2 * p - 2 →
          ∑ y ∈ B_fin j, cj y • AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p) =
            AddMonoidAlgebra.single (S a_star) 1) := by
    intro j
    by_cases h1 : j.val < k
    · obtain ⟨cf, hcf⟩ := hBkspan ⟨j.val, h1⟩ a_star (hR₁R (hR₂R₁ ha_star))
      have hlam_ne : lam_k ⟨j.val, h1⟩ (x_sw ⟨j.val, h1⟩) ≠ 0 := (Finset.mem_filter.mp (hx_sw_mem ⟨j.val, h1⟩)).2
      obtain ⟨c0, c', hc'⟩ := steinitz_exchange_phi2 S (B_k ⟨j.val, h1⟩) (lam_k ⟨j.val, h1⟩)
        (x_sw ⟨j.val, h1⟩) (hx_sw_in_Bk ⟨j.val, h1⟩) hlam_ne (hBklam ⟨j.val, h1⟩) cf hcf
      let cj : (Fin N ⊕ Fin (k + m1)) → ZMod p := fun y => match y with | Sum.inl x => c' x | Sum.inr _ => c0
      refine ⟨cj, ?_, fun h => by omega⟩
      simp only [B_fin, deg, h1, show j.val < m2 by omega, ↓reduceDIte, ↓reduceIte]
      have hphi2_eq : ∑ y ∈ insert (Sum.inr ⟨j.val, by omega⟩)
          (((B_k ⟨j.val, h1⟩).erase (x_sw ⟨j.val, h1⟩)).image Sum.inl),
          cj y • phi2 p (Sum.elim S (fun _ => 0) y) = phi2 p (S a_star) := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]; simpa [cj] using hc'
      exact block_sub_single_mem_pow3 p _ cj (Sum.elim S (fun _ => 0)) (S a_star)
        (phi2_eq_implies_degLt3_3 p _ cj _ _ hphi2_eq)
    · by_cases h2 : j.val < m2
      · obtain ⟨cf, hcf⟩ := hBremspan ⟨j.val - k, by omega⟩ a_star (hR₂R₁ ha_star)
        refine ⟨fun y => match y with | Sum.inl x => cf x | Sum.inr _ => 0, ?_, fun h => by omega⟩
        simp only [B_fin, deg, h1, h2, ↓reduceDIte, ↓reduceIte,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), Sum.elim_inl]
        exact block_sub_single_mem_pow3 p _ cf S (S a_star) (phi2_eq_implies_degLt3_3 p _ cf S _ hcf)
      · by_cases h3 : j.val < m2 + m1
        · obtain ⟨c0, cf, hcf⟩ := hEbktspan ⟨j.val - m2, by omega⟩ a_star ha_star
          let cj : (Fin N ⊕ Fin (k + m1)) → ZMod p := fun y => match y with | Sum.inl x => cf x | Sum.inr _ => c0
          refine ⟨cj, ?_, fun h => by omega⟩
          simp only [B_fin, deg, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          have hphi1_eq : ∑ y ∈ insert (Sum.inr ⟨k + (j.val - m2), by omega⟩)
              ((P_bkt ⟨j.val - m2, by omega⟩ ∪ E_bkt ⟨j.val - m2, by omega⟩).image Sum.inl),
              cj y • phi1 p (Sum.elim S (fun _ => 0) y) = phi1 p (S a_star) := by
            rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]; simpa [cj] using hcf
          exact block_sub_single_mem_pow2 p _ cj (Sum.elim S (fun _ => 0)) (S a_star)
            (phi1_eq_implies_degLt3_2 p _ cj _ _ hphi1_eq)
        · refine ⟨fun _ => 1, ?_, fun _ => by simp [B_fin, h1, h2, h3]⟩
          simp only [B_fin, deg, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, one_smul, Sum.elim_inl, sub_self]
          exact Submodule.zero_mem _
  choose c hc_η hc_last using hcoeffs
  have hEmem : elemSymm p (fun j => ∑ y ∈ B_fin j, c j y •
      AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) - 1 ∈ (augIdeal p p 3) ^ (3 * p - m1) :=
    elemSymm_p_sub_one_mem (r := 3) (D := 3 * p - m1) (S a_star) _ deg hc_η
      (hc_last ⟨2 * p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ rfl)
      (fun C hC hnot => deg_sum_ge_three_mul_sub p m2 m1 (Fact.out : p.Prime).two_le hm (by omega) C hC hnot)
  exact ep_finish_contradiction S hno hk_m1 hd P_blk P_c hPdisj hPmem B_fin c hBfin_disj hBPfin_disj hEmem

end J5DirectAndPeel


section TargetBounds

private lemma finish_rank78_with_peel {N p r b r3 r2 k_st M L z l F : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p)
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hr : r3 + r2 = r) (hrk : r3 + k_st ≤ b) (hl9 : l ≤ 9) (hz1 : 1 ≤ z) (hFz : z ≤ F)
    (hMLz : (k_st + L) + M + z = 2 * p - 1)
    (hM_lt : M ≤ p - 1) (hMd : M ≤ 3 * r3 + 2 * r2 + 2)
    (hlow1 : p - 1 ≤ M + L) (hlow2a : 2 * p - 2 ≤ 2 * M + 2 * L) (hlow2b : 3 * p - 3 ≤ 2 * M + 3 * L)
    (hdrop0 : (0 : ℤ) < (F : ℤ) - (l : ℤ) * ((z : ℤ) - 1) + 3 * (M : ℤ))
    (hdrop1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ l →
      ((p - 1 : ℕ) : ℤ) - (M : ℤ) - (L : ℤ) * (l' : ℤ) <
        (F : ℤ) - ((l - l' : ℕ) : ℤ) * ((z : ℤ) - 1) + 2 * (M : ℤ))
    (hdrop2a : 2 ≤ l →
      ((2 * p - 2 : ℕ) : ℤ) - 2 * (M : ℤ) - 2 * (L : ℤ) <
        (F : ℤ) - ((l - 2 : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ))
    (hdrop2b : ∀ l' : ℕ, 3 ≤ l' → l' ≤ l →
      ((3 * p - 3 : ℕ) : ℤ) - 2 * (M : ℤ) - (L : ℤ) * (l' : ℤ) <
        (F : ℤ) - ((l - l' : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ))
    (hgeom3 : 3 ≤ l → ((3 * p - 3 : ℕ) : ℤ) < 3 * (M : ℤ) + 3 * (L : ℤ) + (F : ℤ) - ((l - 3 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom4 : 4 ≤ l → ((4 * p - 4 : ℕ) : ℤ) < 3 * (M : ℤ) + 4 * (L : ℤ) + (F : ℤ) - ((l - 4 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom5 : 5 ≤ l → ((5 * p - 5 : ℕ) : ℤ) < 3 * (M : ℤ) + 5 * (L : ℤ) + (F : ℤ) - ((l - 5 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom6 : 6 ≤ l → ((7 * p - 7 : ℕ) : ℤ) < 3 * (M : ℤ) + 6 * (L : ℤ) + (F : ℤ) - ((l - 6 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom7 : 7 ≤ l → ((max (8 * p - 6) ((z - 1) * (p + 3)) : ℕ) : ℤ) <
      3 * (M : ℤ) + 7 * (L : ℤ) + (F : ℤ) - ((l - 7 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom8 : 8 ≤ l → ((max (8 * p - 6) ((z - 1) * (2 * p + 4)) : ℕ) : ℤ) <
      3 * (M : ℤ) + 8 * (L : ℤ) + (F : ℤ) - ((l - 8 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgeom9 : 9 ≤ l → ((max (8 * p - 6) ((z - 1) * (p * p + 3 * p - 4)) : ℕ) : ℤ) <
      3 * (M : ℤ) + 9 * (L : ℤ) + (F : ℤ) - ((l - 9 : ℕ) : ℤ) * ((z : ℤ) - 1))
    (B3 : Fin b → Finset (Fin N)) (lam3 : Fin b → Fin N → ZMod p)
    (hB3disj : Pairwise (fun i j => Disjoint (B3 i) (B3 j)))
    (hB3lam : ∀ j, ∑ x ∈ B3 j, lam3 j x • phi2 p (S x) = phi2 p 0)
    (U0 Y : Finset (Fin N)) (hYU0 : Y ⊆ U0) (hB3U0 : ∀ j, Disjoint (B3 j) U0)
    (hB3span : ∀ j, ∀ u ∈ U0, ∃ c : Fin N → ZMod p, ∑ x ∈ B3 j, c x • phi2 p (S x) = phi2 p (S u))
    (hU0_not0 : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : U0 => phi2 p (S x.val)))
    (hYl : lRank p S Y ≤ l)
    (hY_r2 : r2 = 0 ∨ 4 * p - 3 + 4 * (r2 - 1) ≤ Y.card)
    (hY_card : 4 * r2 + 3 * M + l * L + F ≤ Y.card) :
    False := by
  rcases peel_r_zero_blocks_or_zeroSum_reiher_tight p r2 Y hY_r2 S with
    ⟨I, _, hIcard, hIsum⟩ | ⟨C2, μ2, R, hC2Y, hRY, hC2R, hC2disj, hRcard, hC2J2⟩
  · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  let P_blk : Fin r → Finset (Fin N) := fun i =>
    if h : i.val < r3 then B3 ⟨i.val, by omega⟩ else C2 ⟨i.val - r3, by omega⟩
  let P_c : Fin r → Fin N → ZMod p := fun i =>
    if h : i.val < r3 then lam3 ⟨i.val, by omega⟩ else μ2 ⟨i.val - r3, by omega⟩
  have hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)) := by
    intro i j hne; dsimp only [P_blk]; split_ifs with h1 h2
    · exact hB3disj fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
    · exact (hB3U0 _).mono_right ((hC2Y _).trans hYU0)
    · exact ((hB3U0 _).mono_right ((hC2Y _).trans hYU0)).symm
    · exact hC2disj fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hPmem : ∏ i : Fin r, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ (3 * r3 + 2 * r2) := by
    let pdeg : Fin r → ℕ := fun i => if i.val < r3 then 3 else 2
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ pdeg i := by
      intro i _; dsimp only [P_blk, P_c, pdeg]; split_ifs with h1
      · have hm := ((augIdeal p p 3) ^ 3).neg_mem (block_sub_single_mem_pow3 p (B3 ⟨i.val, by omega⟩)
          (lam3 ⟨i.val, by omega⟩) S 0 (phi2_eq_implies_degLt3_3 p _ _ S 0 (hB3lam _)))
        simpa [AddMonoidAlgebra.one_def] using hm
      · exact hC2J2 _
    have hsum : ∑ i : Fin r, pdeg i = 3 * r3 + 2 * r2 := by
      have h1 : ∀ i : Fin r, pdeg i = 2 + (if i.val < r3 then 1 else 0) := fun i => by dsimp only [pdeg]; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_boole]
      have hfilt : (Finset.univ.filter fun i : Fin r => i.val < r3).card = r3 := by
        have hcr : (Finset.univ.filter fun i : Fin r => i.val < r3).card = (Finset.range r3).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ c _ h; exact Fin.ext h
          · intro m hm; exact ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
        rwa [Finset.card_range] at hcr
      simp only [Nat.cast_id, hfilt]; omega
    rw [← hsum]; exact prod_mem_ideal_pow_deg (augIdeal p p 3) Finset.univ _ pdeg hterm
  let B_k : Fin k_st → Finset (Fin N) := fun j => B3 ⟨r3 + j.val, by omega⟩
  have hBkdisj : Pairwise (fun i j => Disjoint (B_k i) (B_k j)) := fun i j hne =>
    hB3disj fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hBkPdisj : ∀ j i, Disjoint (B_k j) (P_blk i) := fun j i => by
    dsimp only [B_k, P_blk]; split_ifs with h1
    · exact hB3disj fun h => by have := congrArg Fin.val h; dsimp at this; omega
    · exact (hB3U0 _).mono_right ((hC2Y _).trans hYU0)
  have hRPdisj : ∀ i, Disjoint R (P_blk i) := fun i => by
    dsimp only [P_blk]; split_ifs with h1
    · exact ((hB3U0 _).mono_right (hRY.trans hYU0)).symm
    · exact (hC2R _).symm
  have hR_not0 : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : R => phi2 p (S x.val)) := fun hmem =>
    hU0_not0 (Submodule.span_mono (by rintro _ ⟨⟨x, hx⟩, rfl⟩; exact ⟨⟨x, hYU0 (hRY hx)⟩, rfl⟩) hmem)
  exact edmonds_reserve_contradiction_lmax (d := 3 * r3 + 2 * r2) (lmax := l) (F := F) hp5 S hno
    hl9 hz1 hFz hMLz hM_lt hMd hlow1 hlow2a hlow2b hdrop0 hdrop1 hdrop2a hdrop2b
    hgeom3 hgeom4 hgeom5 hgeom6 hgeom7 hgeom8 hgeom9
    P_blk P_c hPdisj hPmem B_k hBkdisj hBkPdisj R hRPdisj
    (fun j => (hB3U0 _).mono_right (hRY.trans hYU0))
    (fun j u hu => hB3span _ u (hYU0 (hRY hu)))
    hR_not0 ((matroidRank_mono _ hRY).trans hYl) (by omega)

private lemma finish_bmax_direct {N p r b_max k2 : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hlen : b_max + k2 ≤ p + r) (hdeg : 3 * p - 2 ≤ 3 * b_max + 2 * k2)
    (B3 : Fin b_max → Finset (Fin N)) (lam3 : Fin b_max → Fin N → ZMod p)
    (hB3disj : Pairwise (fun i j => Disjoint (B3 i) (B3 j)))
    (hB3lam : ∀ j, ∑ x ∈ B3 j, lam3 j x • phi2 p (S x) = phi2 p 0)
    (U0 : Finset (Fin N)) (hB3U0 : ∀ j, Disjoint (B3 j) U0)
    (hU0 : k2 = 0 ∨ 4 * p - 3 + 4 * (k2 - 1) ≤ U0.card) :
    False := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases peel_r_zero_blocks_or_zeroSum_reiher_tight p k2 U0 hU0 S with
    ⟨I, _, hIcard, hIsum⟩ | ⟨C2, μ2, _, hC2U0, _, _, hC2disj, _, hC2J2⟩
  · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  let AllBlk : Fin (b_max + k2) → Finset (Fin N) := Fin.append B3 C2
  let AllC : Fin (b_max + k2) → Fin N → ZMod p := Fin.append lam3 μ2
  have hAlldisj : Pairwise (fun i j => Disjoint (AllBlk i) (AllBlk j)) := by
    intro i j hne; revert hne
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> intro hne
    · simp only [AllBlk, Fin.append_left]; exact hB3disj fun h => hne (by rw [h])
    · simp only [AllBlk, Fin.append_left, Fin.append_right]; exact (hB3U0 i').mono_right (hC2U0 j')
    · simp only [AllBlk, Fin.append_left, Fin.append_right]; exact ((hB3U0 j').mono_right (hC2U0 i')).symm
    · simp only [AllBlk, Fin.append_right]; exact hC2disj fun h => hne (by rw [h])
  let adeg : Fin (b_max + k2) → ℕ := fun idx => if idx.val < b_max then 3 else 2
  have hterm : ∀ idx ∈ (Finset.univ : Finset (Fin (b_max + k2))),
      1 - ∑ x ∈ AllBlk idx, AllC idx x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ adeg idx := by
    intro idx _; refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [AllBlk, AllC, adeg, Fin.append_left, Fin.val_castAdd, i.isLt, ↓reduceIte]
      have hm := ((augIdeal p p 3) ^ 3).neg_mem (block_sub_single_mem_pow3 p (B3 i) (lam3 i) S 0
        (phi2_eq_implies_degLt3_3 p _ _ S 0 (hB3lam i)))
      simpa [AddMonoidAlgebra.one_def] using hm
    · simp only [AllBlk, AllC, adeg, Fin.append_right, Fin.val_natAdd, show ¬ (b_max + j.val < b_max) by omega, ↓reduceIte]
      exact hC2J2 j
  have hsum_deg : ∑ idx : Fin (b_max + k2), adeg idx = 3 * b_max + 2 * k2 := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin b_max, adeg (Fin.castAdd k2 i) = 3 * b_max := by
      simp [adeg, mul_comm]
    have h2 : ∑ j : Fin k2, adeg (Fin.natAdd b_max j) = 2 * k2 := by
      have : ∀ j : Fin k2, adeg (Fin.natAdd b_max j) = 2 := fun j => by
        simp [adeg, show ¬ (b_max + j.val < b_max) by omega]
      simp [this, mul_comm]
    rw [h1, h2]
  have hprod := prod_mem_ideal_pow_deg (augIdeal p p 3) Finset.univ _ adeg hterm
  rw [hsum_deg] at hprod
  have hQmem := Ideal.pow_le_pow_right hdeg hprod
  exact direct_product_contradiction S hno hlen AllBlk AllC hAlldisj hQmem

private lemma lRank_eq_7_or_8_of_obstruction {N p r t : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Fin N → Fin 3 → ZMod p} (hno : ¬ HasBoundedZeroSum (p + r) S)
    {U0 Y : Finset (Fin N)} (hY8 : lRank p S Y ≤ 8)
    (hYlb : U0.card + 1 ≤ Y.card + t * (9 - lRank p S Y))
    (hc0 : 9 * t < U0.card + 1)
    (hc1 : p - 1 + 8 * t < U0.card + 1)
    (hc2 : 2 * p - 2 + 7 * t < U0.card + 1)
    (hc3 : 3 * p - 3 + 6 * t < U0.card + 1)
    (hc4 : 4 * p - 4 + 5 * t < U0.card + 1)
    (hc5 : 5 * p - 5 + 4 * t < U0.card + 1)
    (hc6 : 7 * p - 7 + 3 * t < U0.card + 1) :
    lRank p S Y = 7 ∨ lRank p S Y = 8 := by
  have hcaps := sharp_low_rank_caps hp3 hno Y
  have hno_ms := not_hasZeroSumLe_add hno
  have hYs : Y.val.map S ≤ (Finset.univ : Finset (Fin N)).val.map S :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Y))
  have hl_eq := lRank_eq_vecRank_monLe2Vec p hp3 S Y
  interval_cases hl : lRank p S Y
  · exfalso; have h0 : Y = ∅ := by
      by_contra hne; obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hne0 : phi2 p (S y) ≠ 0 := phi2_ne_zero p (S y)
      have h1 : 1 ≤ lRank p S Y := by
        have := Submodule.finrank_mono (Submodule.span_mono (R := ZMod p) (Set.singleton_subset_iff.mpr
          (show phi2 p (S y) ∈ (fun x => phi2 p (S x)) '' (Y : Set (Fin N)) from ⟨y, Finset.mem_coe.mpr hy, rfl⟩)))
        rwa [finrank_span_singleton hne0] at this
      omega
    subst h0; simp only [Finset.card_empty, zero_add] at hYlb; omega
  · exfalso
    have hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y ≤ 1 := by
      have := vecRank_monLe1_le_monLe2 S Y; rw [← hl_eq] at this; omega
    have := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hYs).1 hr1; omega
  · exfalso
    have hr1 : vecRank (K := ZMod p) (fun i => monLe1Vec (S i)) Y ≤ 2 := by
      have := vecRank_monLe1_le_monLe2 S Y; rw [← hl_eq] at this; omega
    have := (card_le_of_vecRank_monLe1_le (Fact.out : p.Prime) hp3 hno_ms hYs).2.1 hr1; omega
  · exfalso; have := hcaps.1 (by omega); omega
  · exfalso; have := hcaps.2.1 (by omega); omega
  · exfalso; have := hcaps.2.2.1 (by omega); omega
  · exfalso; have := hcaps.2.2.2 (by omega); omega
  · exact Or.inl rfl
  · exact Or.inr rfl

private local instance instFactPrimeSevenJ5 : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance instFactPrimeElevenJ5 : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem sLeConstant_seven_9_le_69 : sLeConstant 9 (Fin 3 → ZMod 7) ≤ 69 := by
  apply sLeConstant_le_of_forall; intro S; by_contra hno
  obtain ⟨b, hb_le, B3, lam3, U0, _, _, hB3U0, hB3disj, _, hU0_card, hB3lam, hB3span, hB3stop⟩ :=
    peel_phi2_zero_upto 7 1 (Finset.univ : Finset (Fin 69)) S
  have hU0_lb : 69 - 10 * b ≤ U0.card := by simpa using hU0_card
  interval_cases b
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 7) (r := 2) (b := 0)
      (k5 := 1) (k2 := 7) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 2) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 7) (r := 2) (b := 0) (r3 := 0) (r2 := 2) (k_st := 0)
        (M := 6) (L := 5) (z := 2) (l := 7) (F := 5) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 7) (r := 2) (b := 0) (r3 := 0) (r2 := 2) (k_st := 0)
        (M := 6) (L := 5) (z := 2) (l := 8) (F := 2) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · exact finish_bmax_direct (p := 7) (r := 2) (b_max := 1) (k2 := 8) S hno (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 (Or.inr (by omega))

theorem sLeConstant_seven_8_le_86 : sLeConstant 8 (Fin 3 → ZMod 7) ≤ 86 := by
  apply sLeConstant_le_of_forall; intro S; by_contra hno
  obtain ⟨b, hb_le, B3, lam3, U0, _, _, hB3U0, hB3disj, _, hU0_card, hB3lam, hB3span, hB3stop⟩ :=
    peel_phi2_zero_upto 7 3 (Finset.univ : Finset (Fin 86)) S
  have hU0_lb : 86 - 10 * b ≤ U0.card := by simpa using hU0_card
  interval_cases b
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 7) (r := 1) (b := 0)
      (k5 := 4) (k2 := 0) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inl rfl) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 1) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 7) (r := 1) (b := 0) (r3 := 0) (r2 := 1) (k_st := 0)
        (M := 4) (L := 7) (z := 2) (l := 7) (F := 6) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 7) (r := 1) (b := 0) (r3 := 0) (r2 := 1) (k_st := 0)
        (M := 4) (L := 7) (z := 2) (l := 8) (F := 7) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 7) (r := 1) (b := 1)
      (k5 := 3) (k2 := 0) (k1 := 1) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inl rfl) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 1) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 7) (r := 1) (b := 1) (r3 := 1) (r2 := 0) (k_st := 0)
        (M := 5) (L := 5) (z := 3) (l := 7) (F := 15) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 7) (r := 1) (b := 1) (r3 := 1) (r2 := 0) (k_st := 0)
        (M := 5) (L := 5) (z := 3) (l := 8) (F := 16) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 7) (r := 1) (b := 2)
      (k5 := 1) (k2 := 4) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 1) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 7) (r := 1) (b := 2) (r3 := 1) (r2 := 0) (k_st := 1)
        (M := 5) (L := 5) (z := 2) (l := 7) (F := 13) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 7) (r := 1) (b := 2) (r3 := 1) (r2 := 0) (k_st := 1)
        (M := 5) (L := 5) (z := 2) (l := 8) (F := 10) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h8] at hYlb; omega)
  · exact finish_bmax_direct (p := 7) (r := 1) (b_max := 3) (k2 := 5) S hno (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 (Or.inr (by omega))

theorem etaConstant_seven_le_93 : etaConstant 7 (Fin 3 → ZMod 7) ≤ 93 := by
  apply sLeConstant_le_of_forall; intro S; by_contra hno
  have hS0 : ∀ x : Fin 93, S x ≠ 0 := ne_zero_of_not_hasBoundedZeroSum (r := 0) (by omega) hno
  obtain ⟨b, hb_le, B3, lam3, U0, hB3sub, hU0sub, hB3U0, hB3disj, _, hU0_card, hB3lam, hB3span, hB3stop⟩ :=
    peel_phi2_zero_upto 7 5 (Finset.univ : Finset (Fin 93)) S
  have hU0_lb : 93 - 10 * b ≤ U0.card := by simpa using hU0_card
  have hlU0_le9 : ∀ hnot : phi2 7 0 ∉ Submodule.span (ZMod 7) (Set.range fun x : U0 => phi2 7 (S x.val)),
      lRank 7 S U0 ≤ 9 := fun hnot => by
    have hfr := finrank_span_le_pred_of_not_mem U0 (fun x => phi2 7 (S x)) (phi2 7 0) hnot
    have hrange : Set.range (fun x : U0 => phi2 7 (S x.val)) = (fun x => phi2 7 (S x)) '' (U0 : Set (Fin 93)) := by ext v; simp
    unfold lRank matroidRank; rwa [← hrange]
  interval_cases b
  · have hnot0 := hB3stop (by omega)
    exact finish_rank78_with_peel (p := 7) (r := 0) (b := 0) (r3 := 0) (r2 := 0) (k_st := 0)
      (M := 2) (L := 9) (z := 2) (l := 9) (F := 6) (by omega) S hno rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      B3 lam3 hB3disj hB3lam U0 U0 Finset.Subset.rfl hB3U0 hB3span hnot0 (hlU0_le9 hnot0) (Or.inl rfl) (by omega)
  · have hnot0 := hB3stop (by omega)
    exact finish_rank78_with_peel (p := 7) (r := 0) (b := 1) (r3 := 0) (r2 := 0) (k_st := 1)
      (M := 2) (L := 8) (z := 2) (l := 9) (F := 5) (by omega) S hno rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      B3 lam3 hB3disj hB3lam U0 U0 Finset.Subset.rfl hB3U0 hB3span hnot0 (hlU0_le9 hnot0) (Or.inl rfl) (by omega)
  · have hnot0 := hB3stop (by omega)
    exact finish_rank78_with_peel (p := 7) (r := 0) (b := 2) (r3 := 0) (r2 := 0) (k_st := 2)
      (M := 2) (L := 7) (z := 2) (l := 9) (F := 4) (by omega) S hno rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      B3 lam3 hB3disj hB3lam U0 U0 Finset.Subset.rfl hB3U0 hB3span hnot0 (hlU0_le9 hnot0) (Or.inl rfl) (by omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 7) (r := 0) (b := 3)
      (k5 := 2) (k2 := 0) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inl rfl) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 0) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 7) (r := 0) (b := 3) (r3 := 0) (r2 := 0) (k_st := 3)
        (M := 2) (L := 6) (z := 2) (l := 7) (F := 8) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 7) (r := 0) (b := 3) (r3 := 0) (r2 := 0) (k_st := 3)
        (M := 2) (L := 6) (z := 2) (l := 8) (F := 6) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 7) (r := 0) (b := 4)
      (k5 := 1) (k2 := 1) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 0) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · have hD7 : Module.finrank (ZMod 7) (Submodule.span (ZMod 7) (Set.range fun x : Y => phi2 7 (S x.val))) ≤ 7 := by
        have hr : Set.range (fun x : Y => phi2 7 (S x.val)) = (fun x => phi2 7 (S x)) '' (Y : Set (Fin 93)) := by ext v; simp
        rw [hr]; exact h7.le
      exact steinitz_branch_caseB_dimR (r := 0) (d := 0) (m1 := 2) (m2 := 10) (k := 4) (dimR := 7)
        S hno hS0 (by omega) (by omega) (by omega) (by omega) (by omega)
        Fin.elim0 Fin.elim0 (fun i => i.elim0) (by simp)
        Finset.univ Y (fun t => t.elim0) (Finset.subset_univ Y)
        B3 lam3 hB3sub (fun j => (hB3U0 j).mono_right hYU0) hB3disj hB3lam
        (fun j u hu => hB3span j u (hYU0 hu)) hD7 (by rw [h7] at hYlb; omega)
    · have hD8 : Module.finrank (ZMod 7) (Submodule.span (ZMod 7) (Set.range fun x : Y => phi2 7 (S x.val))) ≤ 8 := by
        have hr : Set.range (fun x : Y => phi2 7 (S x.val)) = (fun x => phi2 7 (S x)) '' (Y : Set (Fin 93)) := by ext v; simp
        rw [hr]; exact h8.le
      exact steinitz_branch_caseB_dimR (r := 0) (d := 0) (m1 := 2) (m2 := 10) (k := 4) (dimR := 8)
        S hno hS0 (by omega) (by omega) (by omega) (by omega) (by omega)
        Fin.elim0 Fin.elim0 (fun i => i.elim0) (by simp)
        Finset.univ Y (fun t => t.elim0) (Finset.subset_univ Y)
        B3 lam3 hB3sub (fun j => (hB3U0 j).mono_right hYU0) hB3disj hB3lam
        (fun j u hu => hB3span j u (hYU0 hu)) hD8 (by rw [h8] at hYlb; omega)
  · exact finish_bmax_direct (p := 7) (r := 0) (b_max := 5) (k2 := 2) S hno (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 (Or.inr (by omega))

theorem kDavenport_seven_linear_29 :
    ∀ k : ℕ, 8 ≤ k → kDavenport k (Fin 3 → ZMod 7) ≤ 7 * k + 29 := by
  have hD5 : kDavenport 5 (Fin 3 → ZMod 7) ≤ 59 := by
    have h := kDavenport_bsp_iter 7 (by omega) 3; norm_num at h; exact h
  have hD6 : kDavenport 6 (Fin 3 → ZMod 7) ≤ 68 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 7) (k := 5) (L := 9) (B := 69)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_seven_9_le_69
    exact h.trans (by omega)
  have hD7 : kDavenport 7 (Fin 3 → ZMod 7) ≤ 77 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 7) (k := 6) (L := 9) (B := 69)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_seven_9_le_69
    exact h.trans (by omega)
  have hD8 : kDavenport 8 (Fin 3 → ZMod 7) ≤ 85 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 7) (k := 7) (L := 8) (B := 86)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_seven_8_le_86
    exact h.trans (by omega)
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 7) (k₀ := 8) (p := 7) (A := 29) (B := 93)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD8 etaConstant_seven_le_93 (by omega)

theorem sLeConstant_eleven_15_le_111 : sLeConstant 15 (Fin 3 → ZMod 11) ≤ 111 := by
  apply sLeConstant_le_of_forall; intro S; by_contra hno
  obtain ⟨b, hb_le, B3, lam3, U0, _, _, hB3U0, hB3disj, _, hU0_card, hB3lam, hB3span, hB3stop⟩ :=
    peel_phi2_zero_upto 11 1 (Finset.univ : Finset (Fin 111)) S
  have hU0_lb : 111 - 10 * b ≤ U0.card := by simpa using hU0_card
  interval_cases b
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 4) (b := 0)
      (k5 := 1) (k2 := 13) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 4) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 4) (b := 0) (r3 := 0) (r2 := 4) (k_st := 0)
        (M := 10) (L := 7) (z := 4) (l := 7) (F := 13) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 4) (b := 0) (r3 := 0) (r2 := 4) (k_st := 0)
        (M := 10) (L := 7) (z := 4) (l := 8) (F := 8) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · exact finish_bmax_direct (p := 11) (r := 4) (b_max := 1) (k2 := 14) S hno (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 (Or.inr (by omega))

theorem sLeConstant_eleven_14_le_125 : sLeConstant 14 (Fin 3 → ZMod 11) ≤ 125 := by
  apply sLeConstant_le_of_forall; intro S; by_contra hno
  obtain ⟨b, hb_le, B3, lam3, U0, _, _, hB3U0, hB3disj, _, hU0_card, hB3lam, hB3span, hB3stop⟩ :=
    peel_phi2_zero_upto 11 3 (Finset.univ : Finset (Fin 125)) S
  have hU0_lb : 125 - 10 * b ≤ U0.card := by simpa using hU0_card
  interval_cases b
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 3) (b := 0)
      (k5 := 3) (k2 := 8) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 3) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 3) (b := 0) (r3 := 0) (r2 := 3) (k_st := 0)
        (M := 8) (L := 9) (z := 4) (l := 7) (F := 15) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 3) (b := 0) (r3 := 0) (r2 := 3) (k_st := 0)
        (M := 8) (L := 9) (z := 4) (l := 8) (F := 12) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 3) (b := 1)
      (k5 := 2) (k2 := 9) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 3) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 3) (b := 1) (r3 := 1) (r2 := 2) (k_st := 0)
        (M := 9) (L := 8) (z := 4) (l := 7) (F := 17) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 3) (b := 1) (r3 := 1) (r2 := 2) (k_st := 0)
        (M := 9) (L := 8) (z := 4) (l := 8) (F := 13) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 3) (b := 2)
      (k5 := 1) (k2 := 10) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 3) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 3) (b := 2) (r3 := 2) (r2 := 1) (k_st := 0)
        (M := 10) (L := 7) (z := 4) (l := 7) (F := 19) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 3) (b := 2) (r3 := 2) (r2 := 1) (k_st := 0)
        (M := 10) (L := 7) (z := 4) (l := 8) (F := 14) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · exact finish_bmax_direct (p := 11) (r := 3) (b_max := 3) (k2 := 11) S hno (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 (Or.inr (by omega))

theorem sLeConstant_eleven_13_le_138 : sLeConstant 13 (Fin 3 → ZMod 11) ≤ 138 := by
  apply sLeConstant_le_of_forall; intro S; by_contra hno
  obtain ⟨b, hb_le, B3, lam3, U0, _, _, hB3U0, hB3disj, _, hU0_card, hB3lam, hB3span, hB3stop⟩ :=
    peel_phi2_zero_upto 11 5 (Finset.univ : Finset (Fin 138)) S
  have hU0_lb : 138 - 10 * b ≤ U0.card := by simpa using hU0_card
  interval_cases b
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 2) (b := 0)
      (k5 := 6) (k2 := 0) (k1 := 1) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inl rfl) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 2) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 0) (r3 := 0) (r2 := 2) (k_st := 0)
        (M := 6) (L := 10) (z := 5) (l := 7) (F := 19) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 0) (r3 := 0) (r2 := 2) (k_st := 0)
        (M := 6) (L := 10) (z := 5) (l := 8) (F := 21) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 2) (b := 1)
      (k5 := 6) (k2 := 0) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inl rfl) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 2) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 1) (r3 := 1) (r2 := 1) (k_st := 0)
        (M := 7) (L := 10) (z := 4) (l := 7) (F := 10) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 1) (r3 := 1) (r2 := 1) (k_st := 0)
        (M := 7) (L := 10) (z := 4) (l := 8) (F := 12) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inr (by omega)) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 2) (b := 2)
      (k5 := 5) (k2 := 0) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inl rfl) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 2) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 2) (r3 := 2) (r2 := 0) (k_st := 0)
        (M := 8) (L := 9) (z := 4) (l := 7) (F := 12) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 2) (r3 := 2) (r2 := 0) (k_st := 0)
        (M := 8) (L := 9) (z := 4) (l := 8) (F := 13) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 2) (b := 3)
      (k5 := 2) (k2 := 6) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 2) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 3) (r3 := 2) (r2 := 0) (k_st := 1)
        (M := 8) (L := 8) (z := 4) (l := 7) (F := 21) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 3) (r3 := 2) (r2 := 0) (k_st := 1)
        (M := 8) (L := 8) (z := 4) (l := 8) (F := 17) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h8] at hYlb; omega)
  · have hnot0 := hB3stop (by omega)
    obtain ⟨Y, hYU0, hY8, hYlb⟩ := j5_direct_or_rank78_obstruction (p := 11) (r := 2) (b := 4)
      (k5 := 1) (k2 := 7) (k1 := 0) (by omega) S hno (by omega) (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 hnot0 (by omega) (Or.inr (by omega)) (by omega)
    rcases lRank_eq_7_or_8_of_obstruction (r := 2) (by omega) hno hY8 hYlb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h7 | h8
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 4) (r3 := 2) (r2 := 0) (k_st := 2)
        (M := 8) (L := 8) (z := 3) (l := 7) (F := 15) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h7] at hYlb; omega)
    · exact finish_rank78_with_peel (p := 11) (r := 2) (b := 4) (r3 := 2) (r2 := 0) (k_st := 2)
        (M := 8) (L := 8) (z := 3) (l := 8) (F := 9) (by omega) S hno rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun l' _ _ => by omega) (fun _ => by omega) (fun l' _ _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        B3 lam3 hB3disj hB3lam U0 Y hYU0 hB3U0 hB3span hnot0 (by omega) (Or.inl rfl) (by rw [h8] at hYlb; omega)
  · exact finish_bmax_direct (p := 11) (r := 2) (b_max := 5) (k2 := 8) S hno (by omega) (by omega)
      B3 lam3 hB3disj hB3lam U0 hB3U0 (Or.inr (by omega))

theorem kDavenport_eleven_linear_52 :
    ∀ k : ℕ, 10 ≤ k → kDavenport k (Fin 3 → ZMod 11) ≤ 11 * k + 52 := by
  have hD5 : kDavenport 5 (Fin 3 → ZMod 11) ≤ 95 := by
    have h := kDavenport_bsp_iter 11 (by omega) 3; norm_num at h; exact h
  have hD6 : kDavenport 6 (Fin 3 → ZMod 11) ≤ 110 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 5) (L := 15) (B := 111)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_15_le_111
    exact h.trans (by omega)
  have hD7 : kDavenport 7 (Fin 3 → ZMod 11) ≤ 124 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 6) (L := 14) (B := 125)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_14_le_125
    exact h.trans (by omega)
  have hD8 : kDavenport 8 (Fin 3 → ZMod 11) ≤ 137 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 7) (L := 13) (B := 138)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_13_le_138
    exact h.trans (by omega)
  have hD9 : kDavenport 9 (Fin 3 → ZMod 11) ≤ 150 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 8) (L := 13) (B := 138)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_13_le_138
    exact h.trans (by omega)
  have hD10 : kDavenport 10 (Fin 3 → ZMod 11) ≤ 162 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 9) (L := 12) (B := 161)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_12_le
    exact h.trans (by omega)
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 11) (k₀ := 10) (p := 11) (A := 52) (B := 173)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD10 etaConstant_eleven_le_173 (by omega)

end TargetBounds

end DavenportC53
