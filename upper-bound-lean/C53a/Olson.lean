module

public import C53a.Elementary
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic


@[expose] public section

open Finset BigOperators

namespace C53a


theorem charP_addMonoidAlgebra_zmod (p : ℕ) (G : Type*) [AddCommGroup G] :
    CharP (AddMonoidAlgebra (ZMod p) G) p := by
  constructor
  intro k
  constructor
  · intro hk
    have h0 : ((k : AddMonoidAlgebra (ZMod p) G).coeff 0) = 0 := by rw [hk]; rfl
    have hcast : ((k : AddMonoidAlgebra (ZMod p) G).coeff 0) = (k : ZMod p) := by
      rw [AddMonoidAlgebra.coeff_natCast, Finsupp.single_eq_same]
    rw [hcast] at h0
    exact (ZMod.natCast_eq_zero_iff k p).mp h0
  · intro hdvd
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_natCast, AddMonoidAlgebra.coeff_zero,
      (ZMod.natCast_eq_zero_iff k p).mpr hdvd, Finsupp.single_zero]

theorem addMonoidAlgebra_single_one_pow {k G : Type*} [Semiring k] [AddCommMonoid G]
    (g : G) : ∀ m : ℕ, (AddMonoidAlgebra.single g (1 : k)) ^ m = AddMonoidAlgebra.single (m • g) 1
  | 0 => by simp [AddMonoidAlgebra.one_def]
  | m + 1 => by
    rw [pow_succ, addMonoidAlgebra_single_one_pow g m, AddMonoidAlgebra.single_mul_single,
      mul_one, add_nsmul, one_nsmul]

def stdBasis (r q : ℕ) (j : Fin r) : Fin r → ZMod q :=
  fun i => if i = j then 1 else 0

theorem fin_zmod_eq_sum_stdBasis {r q : ℕ} [NeZero q] (g : Fin r → ZMod q) :
    g = ∑ j : Fin r, (g j).val • stdBasis r q j := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, stdBasis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem one_sub_single_mem_span {p r q : ℕ} [NeZero q] (g : Fin r → ZMod q) :
    ∃ c : Fin r → AddMonoidAlgebra (ZMod p) (Fin r → ZMod q),
      (1 : AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)) - AddMonoidAlgebra.single g 1 =
      ∑ j : Fin r, c j * (1 - AddMonoidAlgebra.single (stdBasis r q j) 1) := by
  let R := AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)
  let x : Fin r → R := fun j => 1 - AddMonoidAlgebra.single (stdBasis r q j) 1
  let u : Fin r → R := fun j => AddMonoidAlgebra.single (stdBasis r q j) 1
  have hprod : AddMonoidAlgebra.single g (1 : ZMod p) = ∏ j : Fin r, (u j) ^ (g j).val := by
    have h1 : ∀ (S : Finset (Fin r)),
        AddMonoidAlgebra.single (∑ j ∈ S, (g j).val • stdBasis r q j) (1 : ZMod p) =
        ∏ j ∈ S, (u j) ^ (g j).val := by
      intro S
      classical
      induction S using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.prod_empty, AddMonoidAlgebra.one_def]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih,
          addMonoidAlgebra_single_one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
    rw [← h1 Finset.univ, ← fin_zmod_eq_sum_stdBasis g]
  suffices ∀ (S : Finset (Fin r)), ∃ c : Fin r → R,
      (1 : R) - ∏ j ∈ S, (u j) ^ (g j).val = ∑ j : Fin r, c j * x j by
    rw [hprod]
    exact this Finset.univ
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.prod_insert ha]
    let A : R := (u a) ^ (g a).val
    let B : R := ∏ j ∈ S, (u j) ^ (g j).val
    have hA : (1 : R) - A = (∑ t ∈ Finset.range (g a).val, (u a) ^ t) * x a := by
      have hgeom := mul_geom_sum (u a) (g a).val
      have : (1 - u a) * (∑ t ∈ Finset.range (g a).val, (u a) ^ t) = 1 - (u a) ^ (g a).val := by
        have hneg : (1 - u a) * (∑ t ∈ Finset.range (g a).val, (u a) ^ t) =
            -((u a - 1) * (∑ t ∈ Finset.range (g a).val, (u a) ^ t)) := by ring
        rw [hneg, hgeom]; ring
      simpa [A, x, mul_comm] using this.symm
    let d : Fin r → R := fun j =>
      A * c j + (if j = a then ∑ t ∈ Finset.range (g a).val, (u a) ^ t else 0)
    refine ⟨d, ?_⟩
    have hsplit : (1 : R) - A * B = (1 - A) + A * (1 - B) := by ring
    rw [hsplit, hA, hc, Finset.mul_sum]
    have hsum : (∑ j : Fin r, d j * x j) =
        (∑ j : Fin r, A * (c j * x j)) +
        (∑ j : Fin r, (if j = a then (∑ t ∈ Finset.range (g a).val, (u a) ^ t) * x j else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [d]
      split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq' Finset.univ a, ite_eq_left_iff.mpr (fun h => (h (Finset.mem_univ a)).elim),
      add_comm]

theorem olson_group_ring_prod_eq_zero {p a q r n : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (hn : r * (q - 1) + 1 ≤ n) (s : Fin n → (Fin r → ZMod q)) :
    ∏ i : Fin n, ((1 : AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)) -
      AddMonoidAlgebra.single (s i) 1) = 0 := by
  have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_pow a p hp.pos
  have : NeZero q := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  let R := AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)
  have : CharP R p := charP_addMonoidAlgebra_zmod p (Fin r → ZMod q)
  let x : Fin r → R := fun j => 1 - AddMonoidAlgebra.single (stdBasis r q j) 1
  have hx_pow : ∀ j : Fin r, (x j) ^ q = 0 := by
    intro j
    dsimp only [x]
    calc (1 - AddMonoidAlgebra.single (stdBasis r q j) (1 : ZMod p)) ^ q
        = (1 - AddMonoidAlgebra.single (stdBasis r q j) (1 : ZMod p)) ^ (p ^ a) := by
          congr 1
      _ = (1 : R) ^ (p ^ a) - (AddMonoidAlgebra.single (stdBasis r q j) (1 : ZMod p)) ^ (p ^ a) :=
          sub_pow_char_pow _ _ _
      _ = 1 - AddMonoidAlgebra.single (q • stdBasis r q j) 1 := by
          rw [one_pow, addMonoidAlgebra_single_one_pow, ← hq]
      _ = 0 := by
          have hzero : q • stdBasis r q j = 0 := by
            ext i
            simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
            rw [ZMod.natCast_self q, zero_mul]
          rw [hzero, ← AddMonoidAlgebra.one_def, sub_self]
  choose c hc using fun i : Fin n => one_sub_single_mem_span (p := p) (s i)
  have hrew : (∏ i : Fin n, ((1 : R) - AddMonoidAlgebra.single (s i) 1)) =
      ∏ i : Fin n, ∑ j : Fin r, c i j * x j :=
    Finset.prod_congr rfl fun i _ => hc i
  rw [hrew, Fintype.prod_sum]
  apply Finset.sum_eq_zero
  intro φ _
  rw [Finset.prod_mul_distrib]
  have hex : ∃ j : Fin r, q ≤ (Finset.univ.filter (fun i : Fin n => φ i = j)).card := by
    by_contra hall
    push Not at hall
    have hsum_le : (∑ j : Fin r, (Finset.univ.filter (fun i : Fin n => φ i = j)).card) ≤
        r * (q - 1) := by
      calc ∑ j : Fin r, (Finset.univ.filter (fun i : Fin n => φ i = j)).card
          ≤ ∑ _j : Fin r, (q - 1) := Finset.sum_le_sum fun j _ => Nat.le_pred_of_lt (hall j)
        _ = r * (q - 1) := by simp
    have hsum_eq : (∑ j : Fin r, (Finset.univ.filter (fun i : Fin n => φ i = j)).card) = n := by
      rw [← Finset.card_biUnion]
      · have : (Finset.univ.biUnion fun j : Fin r => Finset.univ.filter fun i : Fin n => φ i = j) =
            Finset.univ := by
          ext i; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        rw [Finset.mem_filter] at hi₁ hi₂
        exact hne (hi₁.2.symm.trans hi₂.2)
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hprod_x : (∏ i : Fin n, x (φ i)) = 0 := by
    let F := Finset.univ.filter (fun i : Fin n => φ i = j₀)
    have hsplit : (∏ i : Fin n, x (φ i)) =
        (∏ i ∈ F, x (φ i)) * (∏ i ∈ Finset.univ \ F, x (φ i)) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff)]
      have : F ∪ (Finset.univ \ F) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ F)
      rw [this]
    have hF : (∏ i ∈ F, x (φ i)) = (x j₀) ^ F.card := by
      calc ∏ i ∈ F, x (φ i) = ∏ _i ∈ F, x j₀ :=
            Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = (x j₀) ^ F.card := Finset.prod_const _
    have hF0 : (x j₀) ^ F.card = 0 := by
      rw [← Nat.add_sub_of_le hj₀, pow_add, hx_pow j₀, zero_mul]
    rw [hsplit, hF, hF0, zero_mul]
  rw [hprod_x, mul_zero]

theorem prod_one_sub_single_expand {k G : Type*} [CommRing k] [AddCommGroup G]
    {ι : Type*} (s : ι → G) (S : Finset ι) :
    (∏ i ∈ S, ((1 : AddMonoidAlgebra k G) - AddMonoidAlgebra.single (s i) 1)) =
    ∑ I ∈ S.powerset, AddMonoidAlgebra.single (∑ i ∈ I, s i) ((-1 : k) ^ I.card) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty,
      Finset.card_empty, pow_zero, AddMonoidAlgebra.one_def]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
      Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro I hI1 hI2
        rw [Finset.mem_image] at hI2
        obtain ⟨J, _, rfl⟩ := hI2
        exact ha (Finset.mem_powerset.mp hI1 (Finset.mem_insert_self a J))),
      sub_mul, one_mul, Finset.mul_sum, Finset.sum_image (by
        intro J₁ hJ₁ J₂ hJ₂ heq
        have ha1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
        have ha2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
    rw [AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_insert haJ,
      Finset.card_insert_of_notMem haJ, pow_succ', neg_one_mul, ← AddMonoidAlgebra.single_neg]

theorem olson_congruence {p a q r n : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (hn : r * (q - 1) + 1 ≤ n) (s : Fin n → (Fin r → ZMod q)) :
    (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I => (∑ i ∈ I, s i) = 0),
      (-1 : ZMod p) ^ I.card) = 0 := by
  classical
  have hprod := olson_group_ring_prod_eq_zero hp hq hn s
  rw [prod_one_sub_single_expand s Finset.univ] at hprod
  have h0 : ((∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      AddMonoidAlgebra.single (∑ i ∈ I, s i) ((-1 : ZMod p) ^ I.card)).coeff 0) = 0 := by
    rw [hprod]; rfl
  rw [AddMonoidAlgebra.coeff_sum] at h0
  change (Finsupp.applyAddHom (0 : Fin r → ZMod q))
    (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      (AddMonoidAlgebra.single (∑ i ∈ I, s i) ((-1 : ZMod p) ^ I.card)).coeff) = 0 at h0
  rw [map_sum] at h0
  simp only [Finsupp.applyAddHom_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h0
  rw [← Finset.sum_filter] at h0
  exact h0

def zeroSumCount {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (s : Fin n → G) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I => (∑ i ∈ I, s i) = 0) |>.card

theorem olson_congruence_by_card {p a q r n : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (hn : r * (q - 1) + 1 ≤ n) (s : Fin n → (Fin r → ZMod q)) :
    (∑ k ∈ Finset.range (n + 1), ((-1 : ZMod p) ^ k) * (zeroSumCount s k : ZMod p)) = 0 := by
  classical
  have h := olson_congruence hp hq hn s
  let Z := (Finset.univ : Finset (Fin n)).powerset.filter (fun I => (∑ i ∈ I, s i) = 0)
  have hmaps : ∀ I ∈ Z, I.card ∈ Finset.range (n + 1) := by
    intro I _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)
  change (∑ I ∈ Z, (-1 : ZMod p) ^ I.card) = 0 at h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : Z.filter (fun I => I.card = k) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I => (∑ i ∈ I, s i) = 0) := by
    ext I
    simp only [Z, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    tauto
  rw [hfilt]
  calc ((-1 : ZMod p) ^ k) * (zeroSumCount s k : ZMod p)
      = ((((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun I => (∑ i ∈ I, s i) = 0)).card : ZMod p) * ((-1 : ZMod p) ^ k) := by
        simp [zeroSumCount, mul_comm]
    _ = ∑ _I ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun I => (∑ i ∈ I, s i) = 0), (-1 : ZMod p) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun I => (∑ i ∈ I, s i) = 0), (-1 : ZMod p) ^ I.card := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2]

theorem multiset_indexed_sub {G : Type*} (s : Multiset G) {n : ℕ} (hn : n ≤ s.card) :
    ∃ f : Fin n → G, (Finset.univ.val.map f) ≤ s := by
  obtain ⟨t, ht_le, ht_card⟩ := multiset_exists_sub_of_card_le s hn
  obtain ⟨L, rfl⟩ := Quotient.exists_rep t
  have hL : L.length = n := by simpa using ht_card
  let f : Fin n → G := fun i => L[i.val]'(by omega)
  refine ⟨f, ?_⟩
  have hmap : (Finset.univ.val.map f) = (↑L : Multiset G) := by
    have hlist : List.ofFn f = L := by
      apply List.ext_getElem
      · simp [hL]
      · intro i hi1 hi2; simp [f]
    have h1 : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
    rw [h1, Multiset.map_coe, ← List.ofFn_eq_map, hlist]
  rw [hmap]
  exact ht_le

theorem submultiset_of_indexed_subset {G : Type*} [AddCommGroup G] {n : ℕ}
    {s : Multiset G} {f : Fin n → G} (hf : Finset.univ.val.map f ≤ s)
    (I : Finset (Fin n)) :
    let t := I.val.map f
    t ≤ s ∧ t.card = I.card ∧ t.sum = ∑ i ∈ I, f i :=
  ⟨le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))) hf,
    by simp, rfl⟩


theorem olson_davenport_prime_pow_le {p a q r : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (s : Multiset (Fin r → ZMod q)) (hs : r * (q - 1) + 1 ≤ s.card) :
    HasZeroSum s := by
  classical
  let n := r * (q - 1) + 1
  obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
  have hcong := olson_congruence hp hq (le_refl n) f
  let Z := (Finset.univ : Finset (Fin n)).powerset.filter (fun I => (∑ i ∈ I, f i) = 0)
  by_contra hno
  have hZ_eq : Z = {∅} := by
    ext I
    simp only [Z, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hsum
      by_contra hIne
      apply hno
      have hsub := submultiset_of_indexed_subset hf I
      refine ⟨I.val.map f, hsub.1, ?_, hsub.2.2.trans hsum⟩
      intro h0
      have hc0 : I.card = 0 := by rw [← hsub.2.1, h0]; simp
      exact hIne (Finset.card_eq_zero.mp hc0)
    · rintro rfl; simp
  change (∑ I ∈ Z, (-1 : ZMod p) ^ I.card) = 0 at hcong
  rw [hZ_eq, Finset.sum_singleton, Finset.card_empty, pow_zero] at hcong
  have : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero hcong

theorem olson_prime_power_davenport {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a) :
    davenport (p ^ a) = 3 * p ^ a - 2 := by
  have hpos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  apply le_antisymm
  · apply davenport_le
    intro s hs
    have hcard : 3 * (p ^ a - 1) + 1 ≤ s.card := by omega
    exact olson_davenport_prime_pow_le hp rfl s hcard
  · exact davenport_lower_bound hpos


theorem olson_mod_p_congruence {p r n : ℕ} (hp : p.Prime)
    (hn : (r + 1) * (p - 1) + 1 ≤ n) (f : Fin n → (Fin r → ZMod p)) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k),
      ((-1 : ZMod p) ^ k) * (zeroSumCount f k : ZMod p)) = 0 := by
  classical
  let f' : Fin n → (Fin (r + 1) → ZMod p) :=
    fun i => Fin.snoc (f i) (1 : ZMod p)
  have hcong := olson_congruence (a := 1) (q := p) hp (pow_one p).symm hn f'
  have hiff : ∀ I : Finset (Fin n),
      (∑ i ∈ I, f' i) = 0 ↔ (∑ i ∈ I, f i) = 0 ∧ p ∣ I.card := by
    intro I
    constructor
    · intro h0
      refine ⟨?_, ?_⟩
      · ext j
        have := congrFun h0 j.castSucc
        simpa [f', Finset.sum_apply, Fin.snoc_castSucc] using this
      · have := congrFun h0 (Fin.last r)
        simp only [f', Finset.sum_apply, Fin.snoc_last, Pi.zero_apply, Finset.sum_const,
          nsmul_eq_mul, mul_one] at this
        exact (ZMod.natCast_eq_zero_iff I.card p).mp this
    · rintro ⟨hsum, hdvd⟩
      ext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [f', Finset.sum_apply, Fin.snoc_last, Pi.zero_apply, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        exact (ZMod.natCast_eq_zero_iff I.card p).mpr hdvd
      · have := congrFun hsum j'
        simpa [f', Finset.sum_apply, Fin.snoc_castSucc] using this
  let Z := (Finset.univ : Finset (Fin n)).powerset.filter (fun I => (∑ i ∈ I, f' i) = 0)
  have hmaps : ∀ I ∈ Z, I.card ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k) := by
    intro I hI
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I),
      ((hiff I).mp (Finset.mem_filter.mp hI).2).2⟩
  change (∑ I ∈ Z, (-1 : ZMod p) ^ I.card) = 0 at hcong
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hcong
  rw [← hcong]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpk : p ∣ k := (Finset.mem_filter.mp hk).2
  have hfilt : Z.filter (fun I => I.card = k) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0) := by
    ext I
    simp only [Z, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨h0, rfl⟩; exact ⟨rfl, ((hiff I).mp h0).1⟩
    · rintro ⟨rfl, h0⟩; exact ⟨(hiff I).mpr ⟨h0, hpk⟩, rfl⟩
  rw [hfilt]
  calc ((-1 : ZMod p) ^ k) * (zeroSumCount f k : ZMod p)
      = ((((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun I => (∑ i ∈ I, f i) = 0)).card : ZMod p) * ((-1 : ZMod p) ^ k) := by
        simp [zeroSumCount, mul_comm]
    _ = ∑ _I ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun I => (∑ i ∈ I, f i) = 0), (-1 : ZMod p) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun I => (∑ i ∈ I, f i) = 0), (-1 : ZMod p) ^ I.card := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2]


theorem sum_powersetCard_zeroSumCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n : ℕ} (f : Fin n → G) (m k : ℕ) (hkm : k ≤ m) (_hmn : m ≤ n) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card) =
    (n - k).choose (m - k) * zeroSumCount f k := by
  classical
  let Zk := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)
  have hstep1 : (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∑ I ∈ Zk, if I ⊆ T then 1 else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext I
    simp only [Zk, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hstep1, Finset.sum_comm]
  have hinner : ∀ I ∈ Zk,
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m, if I ⊆ T then 1 else 0) =
      (n - k).choose (m - k) := by
    intro I hI
    have hIk : I.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
    rw [← Finset.card_filter]
    have hbij : (((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun T => I ⊆ T)).card =
        ((Finset.univ \ I).powersetCard (m - k)).card := by
      refine Finset.card_bij (fun T _ => T \ I) ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) (subset_refl I), ?_⟩
        rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hIk]
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : I ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
        have h2 : I ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨I ∪ S, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          have hdisj : Disjoint I S := Finset.disjoint_left.mpr fun x hxI hxS =>
            (Finset.mem_sdiff.mp (hS.1 hxS)).2 hxI
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj, hIk, hS.2, Nat.add_sub_of_le hkm]
        · have hdisj : Disjoint I S := Finset.disjoint_left.mpr fun x hxI hxS =>
            (Finset.mem_sdiff.mp (hS.1 hxS)).2 hxI
          exact Finset.union_sdiff_cancel_left hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin, hIk]
  calc ∑ I ∈ Zk, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (if I ⊆ T then 1 else 0)
      = ∑ _I ∈ Zk, (n - k).choose (m - k) := Finset.sum_congr rfl hinner
    _ = Zk.card * (n - k).choose (m - k) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (n - k).choose (m - k) * zeroSumCount f k := by rw [mul_comm]; rfl

theorem card_filter_powersetCard_eq_zeroSumCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n m : ℕ} (f : Fin n → G) (T : Finset (Fin n)) (e : Fin m ≃ T) (k : ℕ) :
    ((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card =
    zeroSumCount (fun i : Fin m => f (e i).1) k := by
  classical
  unfold zeroSumCount
  symm
  refine Finset.card_bij (fun J _ => J.image (fun i => (e i).1)) ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
    have hinj : Function.Injective (fun i : Fin m => (e i).1) :=
      fun i₁ i₂ h => e.injective (Subtype.ext h)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (e i).2
    · rw [Finset.card_image_of_injective _ hinj, hJ.1.2]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h => hinj h)]
      exact hJ.2
  · intro J₁ _ J₂ _ heq
    have hinj : Function.Injective (fun i : Fin m => (e i).1) :=
      fun i₁ i₂ h => e.injective (Subtype.ext h)
    ext i
    constructor
    · intro hi1
      have hm : (e i).1 ∈ J₁.image (fun j => (e j).1) := Finset.mem_image.mpr ⟨i, hi1, rfl⟩
      rw [heq, Finset.mem_image] at hm
      obtain ⟨j, hj2, hji⟩ := hm
      exact hinj hji ▸ hj2
    · intro hi2
      have hm : (e i).1 ∈ J₂.image (fun j => (e j).1) := Finset.mem_image.mpr ⟨i, hi2, rfl⟩
      rw [← heq, Finset.mem_image] at hm
      obtain ⟨j, hj1, hji⟩ := hm
      exact hinj hji ▸ hj1
  · intro I hI
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
    let J : Finset (Fin m) := Finset.univ.filter (fun i => (e i).1 ∈ I)
    have himg : J.image (fun i => (e i).1) = I := by
      ext a
      simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha
        refine ⟨e.symm ⟨a, hI.1.1 ha⟩, ?_, ?_⟩
        · simpa using ha
        · simp
    have hinj : Function.Injective (fun i : Fin m => (e i).1) :=
      fun i₁ i₂ h => e.injective (Subtype.ext h)
    refine ⟨J, ?_, himg⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have hcard := Finset.card_image_of_injective J hinj
      rw [himg, hI.1.2] at hcard; exact hcard.symm
    · have hsum := Finset.sum_image (f := f) (g := fun i : Fin m => (e i).1) (s := J)
        (fun i₁ _ i₂ _ h => hinj h)
      rw [himg, hI.2] at hsum; exact hsum.symm

theorem olson_mod_p_on_subset {p r n m : ℕ} (hp : p.Prime)
    (hm : (r + 1) * (p - 1) + 1 ≤ m) (f : Fin n → (Fin r → ZMod p))
    (T : Finset (Fin n)) (hT : T.card = m) :
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k => p ∣ k),
      ((-1 : ZMod p) ^ k) *
        (((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card : ZMod p)) = 0 := by
  classical
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
  have hcong := olson_mod_p_congruence hp hm (fun i : Fin m => f (e i).1)
  rw [← hcong]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_filter_powersetCard_eq_zeroSumCount f T e k]

theorem olson_by_card_on_subset {p r n m : ℕ} (hp : p.Prime)
    (hm : r * (p - 1) + 1 ≤ m) (f : Fin n → (Fin r → ZMod p))
    (T : Finset (Fin n)) (hT : T.card = m) :
    (∑ k ∈ Finset.range (m + 1),
      ((-1 : ZMod p) ^ k) *
        (((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card : ZMod p)) = 0 := by
  classical
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
  have hcong := olson_congruence_by_card (a := 1) (q := p) hp (pow_one p).symm hm
    (fun i : Fin m => f (e i).1)
  rw [← hcong]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_filter_powersetCard_eq_zeroSumCount f T e k]

theorem olson_mod_p_double_count {p r n m : ℕ} (hp : p.Prime)
    (hm : (r + 1) * (p - 1) + 1 ≤ m) (hmn : m ≤ n) (f : Fin n → (Fin r → ZMod p)) :
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k => p ∣ k),
      ((-1 : ZMod p) ^ k) * (((n - k).choose (m - k) : ZMod p) * (zeroSumCount f k : ZMod p))) = 0 := by
  classical
  have hsum0 : (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => p ∣ k),
        ((-1 : ZMod p) ^ k) *
          (((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card : ZMod p)) = 0 :=
    Finset.sum_eq_zero fun T hT =>
      olson_mod_p_on_subset hp hm f T (Finset.mem_powersetCard.mp hT).2
  rw [Finset.sum_comm] at hsum0
  rw [← hsum0]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_powersetCard_zeroSumCount f m k hkm hmn, Nat.cast_mul]

theorem olson_by_card_double_count {p r n m : ℕ} (hp : p.Prime)
    (hm : r * (p - 1) + 1 ≤ m) (hmn : m ≤ n) (f : Fin n → (Fin r → ZMod p)) :
    (∑ k ∈ Finset.range (m + 1),
      ((-1 : ZMod p) ^ k) * (((n - k).choose (m - k) : ZMod p) * (zeroSumCount f k : ZMod p))) = 0 := by
  classical
  have hsum0 : (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ZMod p) ^ k) *
          (((T.powersetCard k).filter (fun I => (∑ i ∈ I, f i) = 0)).card : ZMod p)) = 0 :=
    Finset.sum_eq_zero fun T hT =>
      olson_by_card_on_subset hp hm f T (Finset.mem_powersetCard.mp hT).2
  rw [Finset.sum_comm] at hsum0
  rw [← hsum0]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_powersetCard_zeroSumCount f m k hkm hmn, Nat.cast_mul]

theorem filter_dvd_range_eq_image {p m K : ℕ} (_hp : 0 < p) (hlo : (K - 1) * p ≤ m) (hhi : m < K * p) :
    (Finset.range (m + 1)).filter (fun k => p ∣ k) = (Finset.range K).image (fun q => q * p) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hlt, ⟨q, rfl⟩⟩
    refine ⟨q, ?_, mul_comm q p⟩
    by_contra hge
    have hge' : K ≤ q := Nat.le_of_not_lt hge
    have : K * p ≤ p * q := by rw [mul_comm p q]; exact Nat.mul_le_mul_right p hge'
    omega
  · rintro ⟨q, hqK, rfl⟩
    have hqle : q ≤ K - 1 := by omega
    have hqp : q * p ≤ (K - 1) * p := Nat.mul_le_mul_right p hqle
    exact ⟨by omega, dvd_mul_left p q⟩

theorem choose_zmod_lucas {p : ℕ} (hp : p.Prime) {a b r s : ℕ} (hr : r < p) (hs : s < p) :
    (((a * p + r).choose (b * p + s) : ℕ) : ZMod p) =
      ((a.choose b : ℕ) : ZMod p) * ((r.choose s : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a * p + r) (k := b * p + s)
  have h1 : (a * p + r) % p = r := by rw [Nat.mul_add_mod_of_lt hr]
  have h2 : (b * p + s) % p = s := by rw [Nat.mul_add_mod_of_lt hs]
  have h3 : (a * p + r) / p = a := by
    rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]
  have h4 : (b * p + s) / p = b := by
    rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hs, add_zero]
  rw [h1, h2, h3, h4] at hmod
  have heq : (((a * p + r).choose (b * p + s) : ℕ) : ZMod p) =
      (((r.choose s * a.choose b : ℕ) : ZMod p)) := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
  rw [heq, Nat.cast_mul, mul_comm]

theorem zeroSumCount_zero {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (f : Fin n → G) :
    zeroSumCount f 0 = 1 := by
  classical
  simp [zeroSumCount, Finset.filter_singleton]

theorem exists_zeroSum_of_zeroSumCount_pos {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n k : ℕ} {s : Multiset G} {f : Fin n → G} (hf : Finset.univ.val.map f ≤ s)
    (hpos : 0 < zeroSumCount f k) : HasZeroSumEq k s := by
  obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
  have hsub := submultiset_of_indexed_subset hf I
  exact ⟨I.val.map f, hsub.1, hsub.2.1.trans hI.1.2, hsub.2.2.trans hI.2⟩


theorem eta_rank2_le {p : ℕ} (hp : p.Prime)
    (s : Multiset (Fin 2 → ZMod p)) (hs : 3 * p - 2 ≤ s.card) :
    HasZeroSumLe p s := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
  have hcong := olson_mod_p_congruence hp (r := 2) (n := 3 * p - 2) (by omega) f
  rw [filter_dvd_range_eq_image (K := 3) hp.pos (by omega) (by omega),
    Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcong
  simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one] at hcong
  by_cases hNp : 0 < zeroSumCount f p
  · obtain ⟨t, ht_le, ht_card, ht_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf hNp
    refine ⟨t, ht_le, ?_, by omega, ht_sum⟩
    intro h0; rw [h0] at ht_card; simp at ht_card; omega
  · have hNp0 : zeroSumCount f p = 0 := Nat.eq_zero_of_not_pos hNp
    have hN2p : 0 < zeroSumCount f (2 * p) := by
      by_contra h20
      have h2eq : zeroSumCount f (2 * p) = 0 := Nat.eq_zero_of_not_pos h20
      rw [hNp0, h2eq] at hcong
      simp at hcong
    obtain ⟨Z, hZ_le, hZ_card, hZ_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf hN2p
    obtain ⟨Z', hZ'_le, hZ'_card⟩ := multiset_exists_sub_of_card_le Z (by omega : 2 * p - 1 ≤ Z.card)
    have hY_ex : HasZeroSum Z' :=
      olson_davenport_prime_pow_le (a := 1) (q := p) (r := 2) hp (pow_one p).symm Z' (by omega)
    obtain ⟨Y, hY_le_Z', hY_ne, hY_sum⟩ := hY_ex
    have hY_le_Z : Y ≤ Z := hY_le_Z'.trans hZ'_le
    have hY_card_lt : Y.card < 2 * p := by
      have := Multiset.card_le_card hY_le_Z'; omega
    by_cases hYle : Y.card ≤ p
    · exact ⟨Y, hY_le_Z.trans hZ_le, hY_ne, hYle, hY_sum⟩
    · refine ⟨Z - Y, (Multiset.sub_le_self Z Y).trans hZ_le, ?_, ?_, ?_⟩
      · intro h0
        have hc : (Z - Y).card = 0 := by rw [h0]; simp
        rw [Multiset.card_sub hY_le_Z, hZ_card] at hc; omega
      · rw [Multiset.card_sub hY_le_Z, hZ_card]; omega
      · have hsum_add : Y.sum + (Z - Y).sum = Z.sum := by
          rw [← Multiset.sum_add, add_tsub_cancel_of_le hY_le_Z]
        rw [hY_sum, hZ_sum, zero_add] at hsum_add
        exact hsum_add

theorem ronyai_s_rank2_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Multiset (Fin 2 → ZMod p)) (hs : 4 * p - 2 ≤ s.card) :
    HasZeroSumEq p s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hneg_2p : (-1 : ZMod p) ^ (2 * p) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
  by_contra hno
  have hNp0 : zeroSumCount f p = 0 := by
    by_contra hne
    exact hno (exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne))
  have hN3p0 : zeroSumCount f (3 * p) = 0 := by
    by_contra hne
    obtain ⟨Z, hZ_le, hZ_card, hZ_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne)
    obtain ⟨g, hg⟩ := multiset_indexed_sub Z (by omega : 3 * p - 2 ≤ Z.card)
    have hTcong := olson_mod_p_congruence hp (r := 2) (n := 3 * p - 2) (by omega) g
    rw [filter_dvd_range_eq_image (K := 3) hp.pos (by omega) (by omega),
      Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hTcong
    have hgNp0 : zeroSumCount g p = 0 := by
      by_contra hne'
      exact hno (exists_zeroSum_of_zeroSumCount_pos (hg.trans hZ_le) (Nat.pos_of_ne_zero hne'))
    simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one,
      hgNp0, Nat.cast_zero, mul_zero, add_zero, hneg_2p, one_mul] at hTcong
    have hgN2p : 0 < zeroSumCount g (2 * p) := by
      by_contra h20; rw [Nat.eq_zero_of_not_pos h20] at hTcong; simp at hTcong
    obtain ⟨Y, hY_le_Z, hY_card, hY_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hg hgN2p
    apply hno
    refine ⟨Z - Y, (Multiset.sub_le_self Z Y).trans hZ_le, ?_, ?_⟩
    · rw [Multiset.card_sub hY_le_Z, hZ_card, hY_card]; omega
    · have hadd : Y.sum + (Z - Y).sum = Z.sum := by
        rw [← Multiset.sum_add, add_tsub_cancel_of_le hY_le_Z]
      rw [hY_sum, hZ_sum, zero_add] at hadd; exact hadd
  have heq1 : (1 : ZMod p) + (zeroSumCount f (2 * p) : ZMod p) = 0 := by
    have h := olson_mod_p_congruence hp (r := 2) (n := 4 * p - 2) (by omega) f
    rw [filter_dvd_range_eq_image (K := 4) hp.pos (by omega) (by omega),
      Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simpa [zeroSumCount_zero, hNp0, hN3p0, hneg_2p] using h
  have heq2 : (3 : ZMod p) + (zeroSumCount f (2 * p) : ZMod p) = 0 := by
    have h := olson_mod_p_double_count hp (r := 2) (n := 4 * p - 2) (m := 3 * p - 2)
      (by omega) (by omega) f
    rw [filter_dvd_range_eq_image (K := 3) hp.pos (by omega) (by omega),
      Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one, one_mul,
      Nat.sub_zero, hNp0, Nat.cast_zero, mul_zero, add_zero, hneg_2p] at h
    have hc1 : (((4 * p - 2).choose (3 * p - 2) : ℕ) : ZMod p) = 3 := by
      rw [show (4 * p - 2).choose (3 * p - 2) = (3 * p + (p - 2)).choose (2 * p + (p - 2)) by
        congr 1 <;> omega]
      rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
      have : Nat.choose 3 2 = 3 := by decide
      rw [this]; simp
    have hc2 : (((4 * p - 2 - 2 * p).choose (3 * p - 2 - 2 * p) : ℕ) : ZMod p) = 1 := by
      rw [show (4 * p - 2 - 2 * p).choose (3 * p - 2 - 2 * p) =
          (1 * p + (p - 2)).choose (0 * p + (p - 2)) by congr 1 <;> omega]
      rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
      have : Nat.choose 1 0 = 1 := by decide
      rw [this]; simp
    rw [hc1, hc2, one_mul] at h
    exact h
  have h20 : (2 : ZMod p) = 0 := by linear_combination heq2 - heq1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

theorem olson_sLe_2p_sub_2_rank3 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Multiset (Fin 3 → ZMod p)) (hs : 4 * p - 2 ≤ s.card) :
    HasZeroSumLe (2 * p - 2) s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
  by_contra hno
  have hshort0 : ∀ k, 1 ≤ k → k ≤ 2 * p - 2 → zeroSumCount f k = 0 := by
    intro k hk1 hk2
    by_contra hne
    obtain ⟨t, ht_le, ht_card, ht_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne)
    apply hno
    refine ⟨t, ht_le, ?_, by omega, ht_sum⟩
    intro h0; rw [h0] at ht_card; simp at ht_card; omega
  have hmid0 : ∀ k, 3 * p - 1 ≤ k → k ≤ 4 * p - 3 → zeroSumCount f k = 0 := by
    intro k hk1 hk2
    by_contra hne
    obtain ⟨Z, hZ_le, hZ_card, hZ_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne)
    obtain ⟨Z', hZ'_le, hZ'_card⟩ := multiset_exists_sub_of_card_le Z (by omega : 3 * p - 2 ≤ Z.card)
    have hZ'_ex : HasZeroSum Z' :=
      olson_davenport_prime_pow_le (a := 1) (q := p) (r := 3) hp (pow_one p).symm Z' (by omega)
    obtain ⟨Y, hY_le_Z', hY_ne, hY_sum⟩ := hZ'_ex
    have hY_le_Z : Y ≤ Z := hY_le_Z'.trans hZ'_le
    have hY_gt : 2 * p - 1 ≤ Y.card := by
      by_contra hlt; apply hno
      exact ⟨Y, hY_le_Z.trans hZ_le, hY_ne, by omega, hY_sum⟩
    have hZY_ne : Z - Y ≠ 0 := by
      intro h0
      have hc : (Z - Y).card = 0 := by rw [h0]; simp
      rw [Multiset.card_sub hY_le_Z, hZ_card] at hc
      have := Multiset.card_le_card hY_le_Z'
      omega
    have hZY_sum : (Z - Y).sum = 0 := by
      have hadd : Y.sum + (Z - Y).sum = Z.sum := by
        rw [← Multiset.sum_add, add_tsub_cancel_of_le hY_le_Z]
      rw [hY_sum, hZ_sum, zero_add] at hadd; exact hadd
    have hZY_gt : 2 * p - 1 ≤ (Z - Y).card := by
      by_contra hlt; apply hno
      exact ⟨Z - Y, (Multiset.sub_le_self Z Y).trans hZ_le, hZY_ne, by omega, hZY_sum⟩
    rw [Multiset.card_sub hY_le_Z, hZ_card] at hZY_gt
    omega
  let M_sum : ZMod p :=
    ∑ k ∈ Finset.Icc (2 * p - 1) (3 * p - 2), ((-1 : ZMod p) ^ k) * (zeroSumCount f k : ZMod p)
  have heq1 : (1 : ZMod p) + M_sum + (zeroSumCount f (4 * p - 2) : ZMod p) = 0 := by
    have hc := olson_congruence_by_card (a := 1) (q := p) (r := 3) (n := 4 * p - 2)
      hp (pow_one p).symm (by omega) f
    let S_keep : Finset ℕ := insert 0 (insert (4 * p - 2) (Finset.Icc (2 * p - 1) (3 * p - 2)))
    have hsub : S_keep ⊆ Finset.range (4 * p - 2 + 1) := by
      intro k hk
      simp only [S_keep, Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    have hzero_out : ∀ k ∈ Finset.range (4 * p - 2 + 1), k ∉ S_keep →
        ((-1 : ZMod p) ^ k) * (zeroSumCount f k : ZMod p) = 0 := by
      intro k hk hnk
      simp only [S_keep, Finset.mem_insert, Finset.mem_Icc, not_or, not_and_or, not_le] at hnk
      rw [Finset.mem_range] at hk
      have : zeroSumCount f k = 0 := by
        by_cases h1 : k ≤ 2 * p - 2
        · exact hshort0 k (by omega) h1
        · exact hmid0 k (by omega) (by omega)
      rw [this, Nat.cast_zero, mul_zero]
    rw [← Finset.sum_subset hsub hzero_out] at hc
    have h0_not : (0 : ℕ) ∉ insert (4 * p - 2) (Finset.Icc (2 * p - 1) (3 * p - 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h4_not : 4 * p - 2 ∉ Finset.Icc (2 * p - 1) (3 * p - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert h0_not, Finset.sum_insert h4_not] at hc
    have heven : Even (4 * p - 2) := ⟨2 * p - 1, by omega⟩
    have hpow4 : (-1 : ZMod p) ^ (4 * p - 2) = 1 := heven.neg_one_pow
    simp only [pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one, hpow4, one_mul] at hc
    linear_combination hc
  have heq2 : (3 : ZMod p) + M_sum = 0 := by
    have h := olson_by_card_double_count hp (r := 3) (n := 4 * p - 2) (m := 3 * p - 2)
      (by omega) (by omega) f
    let S_keep : Finset ℕ := insert 0 (Finset.Icc (2 * p - 1) (3 * p - 2))
    have hsub : S_keep ⊆ Finset.range (3 * p - 2 + 1) := by
      intro k hk; simp only [S_keep, Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    have hzero_out : ∀ k ∈ Finset.range (3 * p - 2 + 1), k ∉ S_keep →
        ((-1 : ZMod p) ^ k) * ((((4 * p - 2) - k).choose ((3 * p - 2) - k) : ZMod p) *
          (zeroSumCount f k : ZMod p)) = 0 := by
      intro k hk hnk
      simp only [S_keep, Finset.mem_insert, Finset.mem_Icc, not_or, not_and_or, not_le] at hnk
      rw [Finset.mem_range] at hk
      rw [hshort0 k (by omega) (by omega), Nat.cast_zero, mul_zero, mul_zero]
    rw [← Finset.sum_subset hsub hzero_out] at h
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at h
    simp only [pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h
    have hc0 : (((4 * p - 2).choose (3 * p - 2) : ℕ) : ZMod p) = 3 := by
      rw [show (4 * p - 2).choose (3 * p - 2) = (3 * p + (p - 2)).choose (2 * p + (p - 2)) by
        congr 1 <;> omega]
      rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
      have : Nat.choose 3 2 = 3 := by decide
      rw [this]; simp
    have hck : ∀ k ∈ Finset.Icc (2 * p - 1) (3 * p - 2),
        (((4 * p - 2 - k).choose (3 * p - 2 - k) : ℕ) : ZMod p) = 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let r := 3 * p - 2 - k
      have hr : r < p := by omega
      rw [show (4 * p - 2 - k).choose (3 * p - 2 - k) = (1 * p + r).choose (0 * p + r) by
        congr 1 <;> omega]
      rw [choose_zmod_lucas hp hr hr, Nat.choose_self]
      have : Nat.choose 1 0 = 1 := by decide
      rw [this]; simp
    rw [hc0] at h
    have hsum_eq : (∑ k ∈ Finset.Icc (2 * p - 1) (3 * p - 2),
        ((-1 : ZMod p) ^ k) * ((((4 * p - 2 - k).choose (3 * p - 2 - k) : ℕ) : ZMod p) *
          (zeroSumCount f k : ZMod p))) = M_sum := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hck k hk, one_mul]
    rw [hsum_eq] at h
    exact h
  have hN4_eq : (zeroSumCount f (4 * p - 2) : ZMod p) = 2 := by
    linear_combination heq1 - heq2
  have hN4_le : zeroSumCount f (4 * p - 2) ≤ 1 := by
    unfold zeroSumCount
    calc (((Finset.univ : Finset (Fin (4 * p - 2))).powersetCard (4 * p - 2)).filter _).card
        ≤ ((Finset.univ : Finset (Fin (4 * p - 2))).powersetCard (4 * p - 2)).card :=
          Finset.card_filter_le _ _
      _ = (4 * p - 2).choose (4 * p - 2) := by simp
      _ = 1 := Nat.choose_self _
  interval_cases hval : zeroSumCount f (4 * p - 2)
  · rw [Nat.cast_zero] at hN4_eq
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hN4_eq.symm)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  · rw [Nat.cast_one] at hN4_eq
    have h10 : (1 : ZMod p) = 0 := by linear_combination -hN4_eq
    exact one_ne_zero h10

theorem bsp_lemma21_rank3 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Multiset (Fin 3 → ZMod p)) (hs : 6 * p - 3 ≤ s.card) :
    HasZeroSumLe ((3 * p - 1) / 2) s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hneg_2p : (-1 : ZMod p) ^ (2 * p) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hneg_4p : (-1 : ZMod p) ^ (4 * p) = 1 := by
    rw [show 4 * p = 2 * (2 * p) by ring, pow_mul, neg_one_sq, one_pow]
  have hex_p_or_3p : HasZeroSumEq p s ∨ HasZeroSumEq (3 * p) s := by
    obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
    by_contra hno
    push Not at hno
    have hNp0 : zeroSumCount f p = 0 := by
      by_contra hne; exact hno.1 (exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne))
    have hN3p0 : zeroSumCount f (3 * p) = 0 := by
      by_contra hne; exact hno.2 (exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne))
    have hN5p0 : zeroSumCount f (5 * p) = 0 := by
      by_contra hne
      obtain ⟨Z, hZ_le, hZ_card, hZ_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne)
      obtain ⟨g, hg⟩ := multiset_indexed_sub Z (by omega : 4 * p - 3 ≤ Z.card)
      have hTcong := olson_mod_p_congruence hp (r := 3) (n := 4 * p - 3) (by omega) g
      rw [filter_dvd_range_eq_image (K := 4) hp.pos (by omega) (by omega),
        Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hTcong
      have hgNp0 : zeroSumCount g p = 0 := by
        by_contra hne'; exact hno.1 (exists_zeroSum_of_zeroSumCount_pos (hg.trans hZ_le) (Nat.pos_of_ne_zero hne'))
      have hgN3p0 : zeroSumCount g (3 * p) = 0 := by
        by_contra hne'; exact hno.2 (exists_zeroSum_of_zeroSumCount_pos (hg.trans hZ_le) (Nat.pos_of_ne_zero hne'))
      simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one,
        hgNp0, hgN3p0, Nat.cast_zero, mul_zero, add_zero, hneg_2p, one_mul] at hTcong
      have hgN2p : 0 < zeroSumCount g (2 * p) := by
        by_contra h20; rw [Nat.eq_zero_of_not_pos h20] at hTcong; simp at hTcong
      obtain ⟨Y, hY_le_Z, hY_card, hY_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hg hgN2p
      apply hno.2
      refine ⟨Z - Y, (Multiset.sub_le_self Z Y).trans hZ_le, ?_, ?_⟩
      · rw [Multiset.card_sub hY_le_Z, hZ_card, hY_card]; omega
      · have hadd : Y.sum + (Z - Y).sum = Z.sum := by
          rw [← Multiset.sum_add, add_tsub_cancel_of_le hY_le_Z]
        rw [hY_sum, hZ_sum, zero_add] at hadd; exact hadd
    have heq1 : (1 : ZMod p) + (zeroSumCount f (2 * p) : ZMod p) +
        (zeroSumCount f (4 * p) : ZMod p) = 0 := by
      have h := olson_mod_p_congruence hp (r := 3) (n := 6 * p - 3) (by omega) f
      rw [filter_dvd_range_eq_image (K := 6) hp.pos (by omega) (by omega),
        Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
      simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one,
        hNp0, hN3p0, hN5p0, Nat.cast_zero, mul_zero, hneg_2p, hneg_4p, one_mul] at h
      linear_combination h
    have heq2 : (10 : ZMod p) + 3 * (zeroSumCount f (2 * p) : ZMod p) = 0 := by
      have h := olson_mod_p_double_count hp (r := 3) (n := 6 * p - 3) (m := 4 * p - 3)
        (by omega) (by omega) f
      rw [filter_dvd_range_eq_image (K := 4) hp.pos (by omega) (by omega),
        Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h
      simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one, one_mul,
        Nat.sub_zero, hNp0, hN3p0, Nat.cast_zero, mul_zero, hneg_2p] at h
      have hc1 : (((6 * p - 3).choose (4 * p - 3) : ℕ) : ZMod p) = 10 := by
        rw [show (6 * p - 3).choose (4 * p - 3) = (5 * p + (p - 3)).choose (3 * p + (p - 3)) by
          congr 1 <;> omega]
        rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
        have : Nat.choose 5 3 = 10 := by decide
        rw [this]; simp
      have hc2 : (((6 * p - 3 - 2 * p).choose (4 * p - 3 - 2 * p) : ℕ) : ZMod p) = 3 := by
        rw [show (6 * p - 3 - 2 * p).choose (4 * p - 3 - 2 * p) =
            (3 * p + (p - 3)).choose (1 * p + (p - 3)) by congr 1 <;> omega]
        rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
        have : Nat.choose 3 1 = 3 := by decide
        rw [this]; simp
      rw [hc1, hc2] at h
      linear_combination h
    have heq3 : (5 : ZMod p) + 3 * (zeroSumCount f (2 * p) : ZMod p) +
        (zeroSumCount f (4 * p) : ZMod p) = 0 := by
      have h := olson_mod_p_double_count hp (r := 3) (n := 6 * p - 3) (m := 5 * p - 3)
        (by omega) (by omega) f
      rw [filter_dvd_range_eq_image (K := 5) hp.pos (by omega) (by omega),
        Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hp.ne_zero h),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one] at h
      simp only [zero_mul, one_mul, pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one, one_mul,
        Nat.sub_zero, hNp0, hN3p0, Nat.cast_zero, mul_zero, hneg_2p, hneg_4p] at h
      have hc1 : (((6 * p - 3).choose (5 * p - 3) : ℕ) : ZMod p) = 5 := by
        rw [show (6 * p - 3).choose (5 * p - 3) = (5 * p + (p - 3)).choose (4 * p + (p - 3)) by
          congr 1 <;> omega]
        rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
        have : Nat.choose 5 4 = 5 := by decide
        rw [this]; simp
      have hc2 : (((6 * p - 3 - 2 * p).choose (5 * p - 3 - 2 * p) : ℕ) : ZMod p) = 3 := by
        rw [show (6 * p - 3 - 2 * p).choose (5 * p - 3 - 2 * p) =
            (3 * p + (p - 3)).choose (2 * p + (p - 3)) by congr 1 <;> omega]
        rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
        have : Nat.choose 3 2 = 3 := by decide
        rw [this]; simp
      have hc3 : (((6 * p - 3 - 4 * p).choose (5 * p - 3 - 4 * p) : ℕ) : ZMod p) = 1 := by
        rw [show (6 * p - 3 - 4 * p).choose (5 * p - 3 - 4 * p) =
            (1 * p + (p - 3)).choose (0 * p + (p - 3)) by congr 1 <;> omega]
        rw [choose_zmod_lucas hp (by omega) (by omega), Nat.choose_self]
        have : Nat.choose 1 0 = 1 := by decide
        rw [this]; simp
      rw [hc1, hc2, hc3, one_mul] at h
      linear_combination h
    have h8 : (8 : ZMod p) = 0 := by
      linear_combination 2 * heq2 - 3 * heq3 + 3 * heq1
    have hdvd : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h8)
    have hle8 : p ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hdvd)
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  rcases hex_p_or_3p with ⟨Z, hZ_le, hZ_card, hZ_sum⟩ | ⟨Z, hZ_le, hZ_card, hZ_sum⟩
  · refine ⟨Z, hZ_le, ?_, by omega, hZ_sum⟩
    intro h0; rw [h0] at hZ_card; simp at hZ_card; omega
  · obtain ⟨Z', hZ'_le, hZ'_card⟩ := multiset_exists_sub_of_card_le Z (by omega : 3 * p - 2 ≤ Z.card)
    have hZ'_ex : HasZeroSum Z' :=
      olson_davenport_prime_pow_le (a := 1) (q := p) (r := 3) hp (pow_one p).symm Z' (by omega)
    obtain ⟨Y, hY_le_Z', hY_ne, hY_sum⟩ := hZ'_ex
    have hY_le_Z : Y ≤ Z := hY_le_Z'.trans hZ'_le
    have hY_lt : Y.card < 3 * p := by
      have := Multiset.card_le_card hY_le_Z'; omega
    by_cases hYle : Y.card ≤ (3 * p - 1) / 2
    · exact ⟨Y, hY_le_Z.trans hZ_le, hY_ne, hYle, hY_sum⟩
    · refine ⟨Z - Y, (Multiset.sub_le_self Z Y).trans hZ_le, ?_, ?_, ?_⟩
      · intro h0
        have hc : (Z - Y).card = 0 := by rw [h0]; simp
        rw [Multiset.card_sub hY_le_Z, hZ_card] at hc; omega
      · rw [Multiset.card_sub hY_le_Z, hZ_card]
        obtain ⟨k, rfl⟩ := hodd
        omega
      · have hadd : Y.sum + (Z - Y).sum = Z.sum := by
          rw [← Multiset.sum_add, add_tsub_cancel_of_le hY_le_Z]
        rw [hY_sum, hZ_sum, zero_add] at hadd; exact hadd

end C53a
