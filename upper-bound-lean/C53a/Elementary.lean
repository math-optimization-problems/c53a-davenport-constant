module

public import C53a.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic


@[expose] public section

open Finset BigOperators

namespace C53a


theorem multiset_exists_sub_of_card_le {α : Type*} (s : Multiset α) {k : ℕ} (hk : k ≤ s.card) :
    ∃ t : Multiset α, t ≤ s ∧ t.card = k := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep s
  have hL : k ≤ L.length := by simpa using hk
  refine ⟨↑(L.take k), Multiset.coe_le.mpr (List.take_sublist k L).subperm, ?_⟩
  simp [List.length_take, min_eq_left hL]

theorem multiset_le_map_exists {α β : Type*} (f : α → β) {u : Multiset α} {v : Multiset β}
    (h : v ≤ u.map f) : ∃ t : Multiset α, t ≤ u ∧ t.map f = v := by
  induction v using Multiset.induction generalizing u with
  | empty => exact ⟨0, Multiset.zero_le u, by simp⟩
  | cons b v ih =>
    have hb : b ∈ u.map f := Multiset.mem_of_le h (Multiset.mem_cons_self b v)
    obtain ⟨a, ha_mem, rfl⟩ := Multiset.mem_map.mp hb
    classical
    have ha_le : ({a} : Multiset α) ≤ u := Multiset.singleton_le.mpr ha_mem
    have hsplit : u = a ::ₘ (u - {a}) := by
      have := add_tsub_cancel_of_le ha_le
      simpa [Multiset.singleton_add] using this.symm
    have hrem : v ≤ (u - {a}).map f := by
      rw [hsplit, Multiset.map_cons] at h
      exact (Multiset.cons_le_cons_iff (f a)).mp h
    obtain ⟨t, ht_le, ht_map⟩ := ih hrem
    refine ⟨a ::ₘ t, ?_, by simp [ht_map]⟩
    rw [hsplit]
    exact Multiset.cons_le_cons a ht_le


theorem hasZeroSum_of_card_ge_fintype_card {G : Type*} [AddCommGroup G] [Fintype G]
    (s : Multiset G) (hs : Fintype.card G ≤ s.card) : HasZeroSum s := by
  classical
  obtain ⟨L, rfl⟩ := Quotient.exists_rep s
  have hL : Fintype.card G ≤ L.length := by simpa using hs
  let pref : Fin (L.length + 1) → G := fun i => (L.take i.val).sum
  have hcard : Fintype.card G < Fintype.card (Fin (L.length + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ a b : Fin (L.length + 1), a.val < b.val → pref a = pref b →
      HasZeroSum (↑L : Multiset G) by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact this i j hlt hEq
    · exact this j i hgt hEq.symm
  intro a b hab hpref
  let sub : List G := (L.take b.val).drop a.val
  have hsub_le : (↑sub : Multiset G) ≤ (↑L : Multiset G) := by
    have h1 : sub.Sublist (L.take b.val) := List.drop_sublist a.val (L.take b.val)
    have h2 : (L.take b.val).Sublist L := List.take_sublist b.val L
    exact Multiset.coe_le.mpr (h1.trans h2).subperm
  have hsub_len : sub.length = b.val - a.val := by
    simp only [sub, List.length_drop, List.length_take]
    rw [min_eq_left (Nat.le_of_lt_succ b.isLt)]
  have hsub_ne : (↑sub : Multiset G) ≠ 0 := by
    intro h0
    have hlen0 : sub.length = 0 := by
      have := congrArg Multiset.card h0
      simpa using this
    omega
  have hsub_sum : (↑sub : Multiset G).sum = 0 := by
    have hsplit : L.take b.val = (L.take b.val).take a.val ++ (L.take b.val).drop a.val :=
      (List.take_append_drop a.val (L.take b.val)).symm
    have htake : (L.take b.val).take a.val = L.take a.val := by
      rw [List.take_take, min_eq_left (le_of_lt hab)]
    rw [htake] at hsplit
    have hsum_eq : (L.take b.val).sum = (L.take a.val).sum + sub.sum := by
      conv_lhs => rw [hsplit]
      rw [List.sum_append]
    have hpref' : (L.take a.val).sum = (L.take b.val).sum := hpref
    have : sub.sum = 0 := by
      have h1 : (L.take a.val).sum + sub.sum = (L.take a.val).sum + 0 := by
        rw [add_zero, ← hsum_eq, ← hpref']
      exact add_left_cancel h1
    simpa [Multiset.sum_coe] using this
  exact ⟨↑sub, hsub_le, hsub_ne, hsub_sum⟩

theorem hasKZeroSums_of_card_ge {G : Type*} [AddCommGroup G] [Fintype G] :
    ∀ (k : ℕ) (s : Multiset G), k * Fintype.card G ≤ s.card → HasKZeroSums s k
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | k + 1, s, hs => by
    classical
    have h1 : Fintype.card G ≤ s.card := by
      have : 1 * Fintype.card G ≤ (k + 1) * Fintype.card G :=
        Nat.mul_le_mul_right _ (Nat.succ_pos k)
      omega
    obtain ⟨s₁, hs₁_le, hs₁_card⟩ := multiset_exists_sub_of_card_le s h1
    obtain ⟨t, ht_le, ht_ne, ht_sum⟩ := hasZeroSum_of_card_ge_fintype_card s₁ (le_of_eq hs₁_card.symm)
    have ht_le_s : t ≤ s := ht_le.trans hs₁_le
    have ht_card : t.card ≤ Fintype.card G := (Multiset.card_le_card ht_le).trans_eq hs₁_card
    have hrem : k * Fintype.card G ≤ (s - t).card := by
      rw [Multiset.card_sub ht_le_s]
      have : (k + 1) * Fintype.card G = k * Fintype.card G + Fintype.card G := Nat.succ_mul _ _
      omega
    obtain ⟨ts, hts_ne, hts_sum, hts_le⟩ := hasKZeroSums_of_card_ge k (s - t) hrem
    refine ⟨Fin.cons t ts, ?_, ?_, ?_⟩
    · intro i; exact Fin.cases ht_ne hts_ne i
    · intro i; exact Fin.cases ht_sum hts_sum i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc t + ∑ i : Fin k, ts i ≤ t + (s - t) := add_le_add_right hts_le t
        _ = s := add_tsub_cancel_of_le ht_le_s

theorem davenport_set_nonempty (n : ℕ) [NeZero n] :
    {d : ℕ | ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasZeroSum s}.Nonempty :=
  ⟨Fintype.card (Fin 3 → ZMod n), fun s hs => hasZeroSum_of_card_ge_fintype_card s hs⟩

theorem davenportK_set_nonempty (k n : ℕ) [NeZero n] :
    {d : ℕ | ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasKZeroSums s k}.Nonempty :=
  ⟨k * Fintype.card (Fin 3 → ZMod n), fun s hs => hasKZeroSums_of_card_ge k s hs⟩

theorem davenport_spec {n : ℕ} (hn : 1 ≤ n) :
    ∀ s : Multiset (Fin 3 → ZMod n), davenport n ≤ s.card → HasZeroSum s := by
  have : NeZero n := ⟨by omega⟩
  exact Nat.sInf_mem (davenport_set_nonempty n)

theorem davenport_le {n d : ℕ}
    (h : ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasZeroSum s) :
    davenport n ≤ d :=
  Nat.sInf_le h

theorem davenportK_spec {k n : ℕ} (hn : 1 ≤ n) :
    ∀ s : Multiset (Fin 3 → ZMod n), davenportK k n ≤ s.card → HasKZeroSums s k := by
  have : NeZero n := ⟨by omega⟩
  exact Nat.sInf_mem (davenportK_set_nonempty k n)

theorem davenportK_le {k n d : ℕ}
    (h : ∀ s : Multiset (Fin 3 → ZMod n), d ≤ s.card → HasKZeroSums s k) :
    davenportK k n ≤ d :=
  Nat.sInf_le h


def basisVec (n : ℕ) (i : Fin 3) : Fin 3 → ZMod n :=
  fun j => if j = i then 1 else 0

theorem multiset_sum_apply_fin3 {n : ℕ} (t : Multiset (Fin 3 → ZMod n)) (j : Fin 3) :
    t.sum j = (t.map (fun x => x j)).sum := by
  induction t using Multiset.induction with
  | empty => simp
  | cons a u ih => simp [ih]

theorem davenport_lower_bound {n : ℕ} (hn : 1 ≤ n) : 3 * n - 2 ≤ davenport n := by
  by_contra hlt
  push Not at hlt
  have hle : davenport n ≤ 3 * (n - 1) := by omega
  let e0 := basisVec n 0
  let e1 := basisVec n 1
  let e2 := basisVec n 2
  let s : Multiset (Fin 3 → ZMod n) :=
    Multiset.replicate (n - 1) e0 + Multiset.replicate (n - 1) e1 + Multiset.replicate (n - 1) e2
  have hcard : s.card = 3 * (n - 1) := by
    simp only [s, Multiset.card_add, Multiset.card_replicate]
    omega
  obtain ⟨t, ht_le, ht_ne, ht_sum⟩ := davenport_spec hn s (by omega)
  classical
  have hcoord : ∀ j : Fin 3, (t.sum) j = ((t.count (basisVec n j) : ℕ) : ZMod n) := by
    intro j
    rw [multiset_sum_apply_fin3]
    have hmem_t : ∀ x ∈ t, x = e0 ∨ x = e1 ∨ x = e2 := by
      intro x hx
      have hxs : x ∈ s := Multiset.mem_of_le ht_le hx
      simp only [s, Multiset.mem_add, Multiset.mem_replicate] at hxs
      rcases hxs with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hgen : ∀ u : Multiset (Fin 3 → ZMod n),
        (∀ x ∈ u, x = e0 ∨ x = e1 ∨ x = e2) →
        (u.map (fun x => x j)).sum = ((u.count (basisVec n j) : ℕ) : ZMod n) := by
      intro u hu
      induction u using Multiset.induction with
      | empty => simp
      | cons a u ih =>
        have ha := hu a (Multiset.mem_cons_self a u)
        have hu' : ∀ x ∈ u, x = e0 ∨ x = e1 ∨ x = e2 :=
          fun x hx => hu x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.map_cons, Multiset.sum_cons, ih hu', Multiset.count_cons]
        by_cases hne : n = 1
        · subst hne; exact Subsingleton.elim _ _
        · by_cases haj : basisVec n j = a
          · subst haj
            simp [basisVec, add_comm]
          · have haj0 : a j = 0 := by
              rcases ha with rfl | rfl | rfl <;> fin_cases j <;> simp_all [e0, e1, e2, basisVec]
            simp [haj, haj0]
    exact hgen t hmem_t
  have hcnt_le : ∀ j : Fin 3, t.count (basisVec n j) ≤ n - 1 := by
    intro j
    have h1 : t.count (basisVec n j) ≤ s.count (basisVec n j) := Multiset.count_le_of_le _ ht_le
    by_cases hne : n = 1
    · subst hne
      have hs0 : s = 0 := by simp [s]
      rw [hs0] at h1
      simpa using h1
    · have : NeZero n := ⟨by omega⟩
      have h10 : (1 : ZMod n) ≠ 0 := by
        intro h
        have : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
        have : n ≤ 1 := Nat.le_of_dvd (by decide) this
        omega
      have he01 : e0 ≠ e1 := fun h => h10 (by simpa [e0, e1, basisVec] using congrFun h 0)
      have he02 : e0 ≠ e2 := fun h => h10 (by simpa [e0, e2, basisVec] using congrFun h 0)
      have he12 : e1 ≠ e2 := fun h => h10 (by simpa [e1, e2, basisVec] using congrFun h 1)
      have hs_cnt : s.count (basisVec n j) = n - 1 := by
        fin_cases j <;>
          simp [s, e0, e1, e2, Multiset.count_add, Multiset.count_replicate,
            he01, he02, he12, he01.symm, he02.symm, he12.symm]
      omega
  have hcnt_zero : ∀ j : Fin 3, t.count (basisVec n j) = 0 := by
    intro j
    have hz : ((t.count (basisVec n j) : ℕ) : ZMod n) = 0 := by
      rw [← hcoord j, ht_sum]; rfl
    have hdvd : n ∣ t.count (basisVec n j) := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hlt_n : t.count (basisVec n j) < n := by
      have := hcnt_le j; omega
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt_n
  apply ht_ne
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hxs : x ∈ s := Multiset.mem_of_le ht_le hx
  simp only [s, Multiset.mem_add, Multiset.mem_replicate] at hxs
  have hpos : 0 < t.count x := Multiset.count_pos.mpr hx
  rcases hxs with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · have h0 : t.count e0 = 0 := hcnt_zero 0; omega
  · have h1 : t.count e1 = 0 := hcnt_zero 1; omega
  · have h2 : t.count e2 = 0 := hcnt_zero 2; omega


theorem zmod_mul_lift_ker {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ∃ φ : {x : ZMod (p * m) // ZMod.castHom (dvd_mul_right p m) (ZMod p) x = 0} → ZMod m,
      (∀ a b : {x : ZMod (p * m) // ZMod.castHom (dvd_mul_right p m) (ZMod p) x = 0},
        φ ⟨a.1 + b.1, by rw [map_add, a.2, b.2, add_zero]⟩ = φ a + φ b) ∧
      (φ ⟨0, by simp⟩ = 0) ∧
      (∀ a : {x : ZMod (p * m) // ZMod.castHom (dvd_mul_right p m) (ZMod p) x = 0},
        φ a = 0 → a.1 = 0) := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero (p * m) := ⟨by positivity⟩
  refine ⟨fun a => ((a.1.val / p : ℕ) : ZMod m), ?_, ?_, ?_⟩
  · intro a b
    dsimp only
    have hdiv : ∀ c : {x : ZMod (p * m) // ZMod.castHom (dvd_mul_right p m) (ZMod p) x = 0},
        p ∣ c.1.val := by
      intro c
      have hcast : (c.1.val : ZMod p) = 0 := by
        have hc := c.2
        have : ZMod.castHom (dvd_mul_right p m) (ZMod p) (c.1.val : ZMod (p * m)) = (c.1.val : ZMod p) := by
          simp
        rw [ZMod.natCast_zmod_val] at this
        rw [← this, hc]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    obtain ⟨qa, hqa⟩ := hdiv a
    obtain ⟨qb, hqb⟩ := hdiv b
    have hval : (a.1 + b.1).val = (a.1.val + b.1.val) % (p * m) := ZMod.val_add a.1 b.1
    rw [hval, hqa, hqb, ← mul_add, Nat.mul_mod_mul_left,
      Nat.mul_div_cancel_left _ (by omega : 0 < p),
      Nat.mul_div_cancel_left _ (by omega : 0 < p),
      Nat.mul_div_cancel_left _ (by omega : 0 < p)]
    simp [ZMod.natCast_mod]
  · simp
  · intro a hzero
    have ha : p ∣ a.1.val := by
      have hcast : (a.1.val : ZMod p) = 0 := by
        have : ZMod.castHom (dvd_mul_right p m) (ZMod p) (a.1.val : ZMod (p * m)) = (a.1.val : ZMod p) := by
          simp
        rw [ZMod.natCast_zmod_val] at this
        rw [← this, a.2]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hm_dvd : m ∣ a.1.val / p := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    obtain ⟨qa, hqa⟩ := ha
    rw [hqa, Nat.mul_div_cancel_left _ (by omega : 0 < p)] at hm_dvd
    have hpm_dvd : p * m ∣ a.1.val := by
      rw [hqa]
      exact Nat.mul_dvd_mul_left p hm_dvd
    have hv0 : a.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hpm_dvd a.1.val_lt
    exact (ZMod.val_eq_zero a.1).mp hv0

theorem inductive_inequality {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    davenport (p * m) ≤ davenportK (davenport m) p := by
  apply davenport_le
  intro s hs
  let π1 : ZMod (p * m) →+ ZMod p := ZMod.castHom (dvd_mul_right p m) (ZMod p)
  let π : (Fin 3 → ZMod (p * m)) →+ (Fin 3 → ZMod p) :=
    { toFun := fun v i => π1 (v i)
      map_zero' := by ext i; simp
      map_add' := fun u v => by ext i; simp }
  let sP : Multiset (Fin 3 → ZMod p) := s.map π
  have hsP : davenportK (davenport m) p ≤ sP.card := by simpa [sP] using hs
  obtain ⟨tsP, htsP_ne, htsP_sum, htsP_le⟩ := davenportK_spec hp sP hsP
  have hlift : ∀ (k : ℕ) (u : Multiset (Fin 3 → ZMod (p * m)))
      (vs : Fin k → Multiset (Fin 3 → ZMod p)),
      (∑ i : Fin k, vs i) ≤ u.map π →
      ∃ us : Fin k → Multiset (Fin 3 → ZMod (p * m)),
        (∀ i, (us i).map π = vs i) ∧ (∑ i : Fin k, us i) ≤ u := by
    intro k
    induction k with
    | zero =>
      intro u vs _
      exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
    | succ k ih =>
      intro u vs hle
      classical
      rw [Fin.sum_univ_succ] at hle
      have h0_le : vs 0 ≤ u.map π := le_trans le_self_add hle
      obtain ⟨u0, hu0_le, hu0_map⟩ := multiset_le_map_exists π h0_le
      have hrest : (∑ i : Fin k, vs i.succ) ≤ (u - u0).map π := by
        have hadd : u0.map π + (u - u0).map π = u.map π := by
          rw [← Multiset.map_add, add_tsub_cancel_of_le hu0_le]
        rw [hu0_map] at hadd
        rw [← hadd] at hle
        exact (add_le_add_iff_left (vs 0)).mp hle
      obtain ⟨us, hus_map, hus_le⟩ := ih (u - u0) (fun i => vs i.succ) hrest
      refine ⟨Fin.cons u0 us, ?_, ?_⟩
      · intro i; exact Fin.cases hu0_map hus_map i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        calc u0 + ∑ i : Fin k, us i ≤ u0 + (u - u0) := add_le_add_right hus_le u0
          _ = u := add_tsub_cancel_of_le hu0_le
  obtain ⟨us, hus_map, hus_le⟩ := hlift (davenport m) s tsP htsP_le
  have hus_ne : ∀ i, us i ≠ 0 := by
    intro i h0
    apply htsP_ne i
    rw [← hus_map i, h0, Multiset.map_zero]
  have hus_ker : ∀ i (c : Fin 3), π1 ((us i).sum c) = 0 := by
    intro i c
    have hsum_map : π ((us i).sum) = ((us i).map π).sum := map_multiset_sum π (us i)
    have h0 : π ((us i).sum) = 0 := by rw [hsum_map, hus_map i, htsP_sum i]
    exact congrFun h0 c
  obtain ⟨φ, hφ_add, hφ_zero, hφ_inj⟩ := zmod_mul_lift_ker hp hm
  let w : Fin (davenport m) → (Fin 3 → ZMod m) :=
    fun i c => φ ⟨(us i).sum c, hus_ker i c⟩
  let sM : Multiset (Fin 3 → ZMod m) := (Finset.univ : Finset (Fin (davenport m))).val.map w
  have hsM_card : davenport m ≤ sM.card := by simp [sM]
  obtain ⟨tM, htM_le, htM_ne, htM_sum⟩ := davenport_spec hm sM hsM_card
  obtain ⟨Ival, hIval_le, hIval_map⟩ := multiset_le_map_exists w htM_le
  have hI_nodup : Ival.Nodup := Multiset.nodup_of_le hIval_le Finset.univ.nodup
  let I : Finset (Fin (davenport m)) := ⟨Ival, hI_nodup⟩
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hI0 : Ival = 0 := congrArg Finset.val hemp
    apply htM_ne
    rw [← hIval_map, hI0, Multiset.map_zero]
  have hI_sum_w : (∑ i ∈ I, w i) = 0 := by
    have : (I.val.map w).sum = ∑ i ∈ I, w i := rfl
    rw [← this, hIval_map, htM_sum]
  refine ⟨∑ i ∈ I, us i, ?_, ?_, ?_⟩
  · calc ∑ i ∈ I, us i ≤ ∑ i : Fin (davenport m), us i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ I)
      _ ≤ s := hus_le
  · obtain ⟨i0, hi0⟩ := hI_ne
    intro h0
    have hle0 : us i0 ≤ ∑ i ∈ I, us i :=
      Finset.single_le_sum (f := us) (fun _ _ => Multiset.zero_le _) hi0
    rw [h0] at hle0
    exact hus_ne i0 (le_antisymm hle0 (Multiset.zero_le _))
  · ext c
    have hsum_c : (∑ i ∈ I, us i).sum c = ∑ i ∈ I, (us i).sum c := by
      classical
      induction I using Finset.induction with
      | empty => simp
      | insert a J ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_c]
    have hker_sum : π1 (∑ i ∈ I, (us i).sum c) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => hus_ker i c
    apply hφ_inj ⟨∑ i ∈ I, (us i).sum c, hker_sum⟩
    have hφ_sum : ∀ (J : Finset (Fin (davenport m))),
        φ ⟨∑ i ∈ J, (us i).sum c, by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hus_ker i c⟩ =
        ∑ i ∈ J, w i c := by
      intro J
      classical
      induction J using Finset.induction with
      | empty => simpa using hφ_zero
      | insert a J ha ih =>
        have hkerJ : π1 (∑ i ∈ J, (us i).sum c) = 0 := by
          rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hus_ker i c
        have hstep := hφ_add ⟨(us a).sum c, hus_ker a c⟩ ⟨∑ i ∈ J, (us i).sum c, hkerJ⟩
        have hsub_eq : (⟨∑ i ∈ insert a J, (us i).sum c,
            by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hus_ker i c⟩ :
            {x : ZMod (p * m) // π1 x = 0}) =
            ⟨(us a).sum c + ∑ i ∈ J, (us i).sum c, by rw [map_add, hus_ker a c, hkerJ, add_zero]⟩ := by
          ext; exact Finset.sum_insert ha
        rw [hsub_eq, Finset.sum_insert ha, hstep, ih]
    rw [hφ_sum I]
    have := congrFun hI_sum_w c
    simpa [Finset.sum_apply] using this


theorem peel_step {G : Type*} [AddCommGroup G] {k M L B : ℕ}
    (hshort : ∀ s : Multiset G, M ≤ s.card → HasZeroSumLe L s)
    (hbase : ∀ s : Multiset G, B ≤ s.card → HasKZeroSums s k) :
    ∀ s : Multiset G, max M (B + L) ≤ s.card → HasKZeroSums s (k + 1) := by
  classical
  intro s hs
  obtain ⟨t, ht_le, ht_ne, ht_card, ht_sum⟩ := hshort s (le_trans (le_max_left _ _) hs)
  have hrem : B ≤ (s - t).card := by
    rw [Multiset.card_sub ht_le]
    have := le_trans (le_max_right _ _) hs
    omega
  obtain ⟨ts, hts_ne, hts_sum, hts_le⟩ := hbase (s - t) hrem
  refine ⟨Fin.cons t ts, ?_, ?_, ?_⟩
  · intro i; exact Fin.cases ht_ne hts_ne i
  · intro i; exact Fin.cases ht_sum hts_sum i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    calc t + ∑ i : Fin k, ts i ≤ t + (s - t) := add_le_add_right hts_le t
      _ = s := add_tsub_cancel_of_le ht_le

theorem peel_iter {G : Type*} [AddCommGroup G] {k M L B : ℕ}
    (hshort : ∀ s : Multiset G, M ≤ s.card → HasZeroSumLe L s)
    (hbase : ∀ s : Multiset G, B ≤ s.card → HasKZeroSums s k)
    (hBM : M ≤ B + L) :
    ∀ (m : ℕ) (s : Multiset G), B + m * L ≤ s.card → HasKZeroSums s (k + m)
  | 0, s, hs => hbase s (by simpa using hs)
  | m + 1, s, hs => by
    have hprev := peel_iter hshort hbase hBM m
    have hstep := peel_step hshort hprev
    have hmax : max M (B + m * L + L) = B + (m + 1) * L := by
      have h1 : B + (m + 1) * L = B + m * L + L := by ring
      rw [h1, max_eq_right (by omega)]
    rw [hmax] at hstep
    exact hstep s hs

theorem davenportK_le_of_eta_and_base {p M j₀ : ℕ}
    (heta : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasZeroSumLe p s)
    (hbase : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasKZeroSums s j₀)
    (hMj : p * j₀ ≤ M) :
    ∀ k : ℕ, j₀ ≤ k → davenportK k p ≤ p * k + (M - p * j₀) := by
  intro k hk
  apply davenportK_le
  intro s hs
  have h1 : M + (k - j₀) * p ≤ s.card := by
    have : p * k + (M - p * j₀) = M + (k - j₀) * p := by
      have : p * k = p * j₀ + (k - j₀) * p := by
        rw [mul_comm (k - j₀) p, ← mul_add, Nat.add_sub_of_le hk]
      omega
    omega
  have hres := peel_iter heta hbase (Nat.le_add_right M p) (k - j₀) s h1
  rwa [Nat.add_sub_of_le hk] at hres


theorem eta_two_le (s : Multiset (Fin 3 → ZMod 2)) (hs : 8 ≤ s.card) :
    HasZeroSumLe 2 s := by
  classical
  by_cases h0 : (0 : Fin 3 → ZMod 2) ∈ s
  · refine ⟨{0}, Multiset.singleton_le.mpr h0, Multiset.singleton_ne_zero 0, by simp, by simp⟩
  · have hcard_univ : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
    have hsub : s.toFinset ⊆ Finset.univ.erase (0 : Fin 3 → ZMod 2) := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      exact h0 (Multiset.mem_toFinset.mp hx)
    have hto_card : s.toFinset.card ≤ 7 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ] at h1
      exact h1
    have hdup : ¬ s.Nodup := by
      intro hnd
      have heq : s.toFinset.card = s.card := Multiset.toFinset_card_of_nodup hnd
      omega
    have hex : ∃ x, 2 ≤ s.count x := by
      by_contra hall
      push Not at hall
      apply hdup
      rw [Multiset.nodup_iff_count_le_one]
      intro x; exact Nat.lt_succ_iff.mp (hall x)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Multiset.replicate 2 x, Multiset.le_count_iff_replicate_le.mp hx, by simp, by simp, ?_⟩
    ext i
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Pi.mul_apply, Pi.zero_apply]
    have h20 : (2 : ZMod 2) = 0 := by decide
    change (2 : ZMod 2) * x i = 0
    rw [h20, zero_mul]

theorem davenport_two_le (s : Multiset (Fin 3 → ZMod 2)) (hs : 4 ≤ s.card) :
    HasZeroSum s := by
  classical
  by_cases hnd : s.Nodup
  · let A : Finset (Fin 3 → ZMod 2) := s.toFinset
    have hA_card : 4 ≤ A.card := by
      rw [Multiset.toFinset_card_of_nodup hnd]; exact hs
    let f : Finset (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun T => ∑ x ∈ T, x
    have hlt : (Finset.univ : Finset (Fin 3 → ZMod 2)).card < A.powerset.card := by
      rw [Finset.card_powerset]
      have h8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
      have h16 : 16 ≤ 2 ^ A.card := Nat.pow_le_pow_right (by omega : 0 < 2) hA_card
      omega
    obtain ⟨T₁, hT₁, T₂, hT₂, hne, hsum⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt (fun _ _ => Finset.mem_univ _)
    let D : Finset (Fin 3 → ZMod 2) := symmDiff T₁ T₂
    have hD_sub : D ⊆ A := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_powerset.mp hT₁ h1
      · exact Finset.mem_powerset.mp hT₂ h2
    have hD_ne : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (symmDiff_eq_bot.mp hemp)
    refine ⟨D.val, ?_, ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ D
      · have h1 : D.val.count x = 1 := Multiset.count_eq_one_of_mem D.nodup hx
        have h2 : x ∈ s := Multiset.mem_toFinset.mp (hD_sub hx)
        have h3 : 1 ≤ s.count x := Multiset.count_pos.mpr h2
        omega
      · have h0 : D.val.count x = 0 := Multiset.count_eq_zero.mpr hx
        omega
    · intro h0
      have : D = ∅ := Finset.val_eq_zero.mp h0
      exact hD_ne.ne_empty this
    · have h2 : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by
        ext i
        have hz : ∀ a : ZMod 2, a + a = 0 := by decide
        exact hz (v i)
      have hsd : (∑ x ∈ D, x) = (∑ x ∈ T₁, x) + (∑ x ∈ T₂, x) := by
        have hT1 : (∑ x ∈ T₁ \ T₂, x) + (∑ x ∈ T₁ ∩ T₂, x) = ∑ x ∈ T₁, x := by
          have := Finset.sum_sdiff (f := fun x : Fin 3 → ZMod 2 => x) (Finset.inter_subset_left (s₁ := T₁) (s₂ := T₂))
          rwa [Finset.sdiff_inter_self_left] at this
        have hT2 : (∑ x ∈ T₂ \ T₁, x) + (∑ x ∈ T₁ ∩ T₂, x) = ∑ x ∈ T₂, x := by
          have := Finset.sum_sdiff (f := fun x : Fin 3 → ZMod 2 => x) (Finset.inter_subset_right (s₁ := T₁) (s₂ := T₂))
          rwa [Finset.sdiff_inter_self_right] at this
        have hdisj : Disjoint (T₁ \ T₂) (T₂ \ T₁) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
        have hDu : D = (T₁ \ T₂) ∪ (T₂ \ T₁) := Finset.symmDiff_def T₁ T₂
        rw [hDu, Finset.sum_union hdisj, ← hT1, ← hT2]
        have hinter : (∑ x ∈ T₁ ∩ T₂, x) + (∑ x ∈ T₁ ∩ T₂, x) = 0 := h2 _
        calc (∑ x ∈ T₁ \ T₂, x) + (∑ x ∈ T₂ \ T₁, x)
            = (∑ x ∈ T₁ \ T₂, x) + (∑ x ∈ T₂ \ T₁, x) +
                ((∑ x ∈ T₁ ∩ T₂, x) + (∑ x ∈ T₁ ∩ T₂, x)) := by rw [hinter, add_zero]
          _ = ((∑ x ∈ T₁ \ T₂, x) + (∑ x ∈ T₁ ∩ T₂, x)) +
                ((∑ x ∈ T₂ \ T₁, x) + (∑ x ∈ T₁ ∩ T₂, x)) := by abel
      have hval_sum : D.val.sum = ∑ x ∈ D, x := by
        rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
      rw [hval_sum, hsd, show (∑ x ∈ T₁, x) = f T₁ from rfl, hsum, show f T₂ = ∑ x ∈ T₂, x from rfl, h2]
  · have hex : ∃ x, 2 ≤ s.count x := by
      by_contra hall; push Not at hall; apply hnd
      rw [Multiset.nodup_iff_count_le_one]; intro x; exact Nat.lt_succ_iff.mp (hall x)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Multiset.replicate 2 x, Multiset.le_count_iff_replicate_le.mp hx, by simp, ?_⟩
    ext i
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Pi.mul_apply, Pi.zero_apply]
    have h20 : (2 : ZMod 2) = 0 := by decide
    change (2 : ZMod 2) * x i = 0
    rw [h20, zero_mul]

theorem davenportK_two_base (s : Multiset (Fin 3 → ZMod 2)) (hs : 7 ≤ s.card) :
    HasKZeroSums s 2 := by
  classical
  by_cases h0 : (0 : Fin 3 → ZMod 2) ∈ s
  · have hrem : 4 ≤ (s - {0}).card := by
      rw [Multiset.card_sub (Multiset.singleton_le.mpr h0)]; simp; omega
    obtain ⟨t, ht_le, ht_ne, ht_sum⟩ := davenport_two_le (s - {0}) hrem
    refine ⟨![{0}, t], ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · simp
      · exact ht_ne
    · intro i; fin_cases i
      · simp
      · exact ht_sum
    · rw [Fin.sum_univ_two]
      calc {0} + t ≤ {0} + (s - {0}) := add_le_add_right ht_le _
        _ = s := add_tsub_cancel_of_le (Multiset.singleton_le.mpr h0)
  · by_cases hnd : s.Nodup
    · have hmem_all : ∀ x : Fin 3 → ZMod 2, x ≠ 0 → x ∈ s := by
        intro x hx
        by_contra hnx
        have hsub : s.toFinset ⊆ (Finset.univ.erase (0 : Fin 3 → ZMod 2)).erase x := by
          intro y hy
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨fun h => hnx (h ▸ Multiset.mem_toFinset.mp hy),
            fun h => h0 (h ▸ Multiset.mem_toFinset.mp hy), Finset.mem_univ y⟩
        have hcard1 := Finset.card_le_card hsub
        have hcard2 : ((Finset.univ.erase (0 : Fin 3 → ZMod 2)).erase x).card = 6 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _)]
          have : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
          omega
        have hcard3 : s.toFinset.card = s.card := Multiset.toFinset_card_of_nodup hnd
        omega
      let v1 : Fin 3 → ZMod 2 := ![1, 0, 0]
      let v2 : Fin 3 → ZMod 2 := ![0, 1, 0]
      let v3 : Fin 3 → ZMod 2 := ![1, 1, 0]
      let v4 : Fin 3 → ZMod 2 := ![0, 0, 1]
      let v5 : Fin 3 → ZMod 2 := ![1, 0, 1]
      let v6 : Fin 3 → ZMod 2 := ![0, 1, 1]
      let v7 : Fin 3 → ZMod 2 := ![1, 1, 1]
      let t1 : Multiset (Fin 3 → ZMod 2) := {v1, v2, v3}
      let t2 : Multiset (Fin 3 → ZMod 2) := {v4, v5, v6, v7}
      have ht1_sum : t1.sum = 0 := by ext i; fin_cases i <;> decide
      have ht2_sum : t2.sum = 0 := by ext i; fin_cases i <;> decide
      have htot_nd : (t1 + t2).Nodup := by decide
      have htot_le : t1 + t2 ≤ s := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ t1 + t2
        · have h1 : (t1 + t2).count x = 1 := Multiset.count_eq_one_of_mem htot_nd hx
          have hx0 : x ≠ 0 := by
            intro hxz; subst hxz
            have : (0 : Fin 3 → ZMod 2) ∉ t1 + t2 := by decide
            exact this hx
          have h2 : 1 ≤ s.count x := Multiset.count_pos.mpr (hmem_all x hx0)
          omega
        · rw [Multiset.count_eq_zero.mpr hx]; omega
      refine ⟨![t1, t2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [t1, t2]
      · intro i; fin_cases i
        · exact ht1_sum
        · exact ht2_sum
      · rw [Fin.sum_univ_two]; exact htot_le
    · have hex : ∃ x, 2 ≤ s.count x := by
        by_contra hall; push Not at hall; apply hnd
        rw [Multiset.nodup_iff_count_le_one]; intro x; exact Nat.lt_succ_iff.mp (hall x)
      obtain ⟨x, hx⟩ := hex
      let t0 : Multiset (Fin 3 → ZMod 2) := Multiset.replicate 2 x
      have ht0_le : t0 ≤ s := Multiset.le_count_iff_replicate_le.mp hx
      have ht0_sum : t0.sum = 0 := by
        ext i
        simp only [t0, Multiset.sum_replicate, nsmul_eq_mul, Pi.mul_apply, Pi.zero_apply]
        have h20 : (2 : ZMod 2) = 0 := by decide
        change (2 : ZMod 2) * x i = 0
        rw [h20, zero_mul]
      have hrem : 4 ≤ (s - t0).card := by
        rw [Multiset.card_sub ht0_le]; simp [t0]; omega
      obtain ⟨t1, ht1_le, ht1_ne, ht1_sum⟩ := davenport_two_le (s - t0) hrem
      refine ⟨![t0, t1], ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · simp [t0]
        · exact ht1_ne
      · intro i; fin_cases i
        · exact ht0_sum
        · exact ht1_sum
      · rw [Fin.sum_univ_two]
        calc t0 + t1 ≤ t0 + (s - t0) := add_le_add_right ht1_le t0
          _ = s := add_tsub_cancel_of_le ht0_le

theorem davenportK_two_le (k : ℕ) (hk : 2 ≤ k) : davenportK k 2 ≤ 2 * k + 3 := by
  apply davenportK_le
  intro s hs
  have h1 : 7 + (k - 2) * 2 ≤ s.card := by omega
  have hres := peel_iter eta_two_le davenportK_two_base (by omega : 8 ≤ 7 + 2) (k - 2) s h1
  rwa [Nat.add_sub_of_le hk] at hres


theorem primeFactors_nonempty_of_ge_two {n : ℕ} (hn : 2 ≤ n) : n.primeFactors.Nonempty :=
  ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩

theorem maxPrimeFactor_mem {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∈ n.primeFactors := by
  have hne := primeFactors_nonempty_of_ge_two hn
  unfold maxPrimeFactor
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.max'_mem _ hne

theorem maxPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFactor n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFactor_mem hn)

theorem maxPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFactor_mem hn)

theorem le_maxPrimeFactor_of_dvd {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hdvd : p ∣ n) :
    p ≤ maxPrimeFactor n := by
  have hne := primeFactors_nonempty_of_ge_two hn
  unfold maxPrimeFactor
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)

theorem maxPrimePow_dvd (n : ℕ) : maxPrimePow n ∣ n :=
  Nat.ordProj_dvd n (maxPrimeFactor n)

theorem maxPrimePow_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ maxPrimePow n :=
  Nat.pos_of_dvd_of_pos (maxPrimePow_dvd n) (by omega)

theorem maxPrimeFactor_le_maxPrimePow {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFactor n ≤ maxPrimePow n := by
  have hpos : 1 ≤ n.factorization (maxPrimeFactor n) := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ maxPrimeFactor_mem hn))
  exact Nat.le_self_pow (by omega) (maxPrimeFactor n)

theorem maxPrimePow_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ maxPrimePow n :=
  le_trans (maxPrimeFactor_prime hn).two_le (maxPrimeFactor_le_maxPrimePow hn)

theorem prime_lt_maxPrimeFactor_of_dvd_cofactor {n p : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hdvd : p ∣ n / maxPrimePow n) : p < maxPrimeFactor n := by
  have hpn : p ∣ n := dvd_trans hdvd (Nat.div_dvd_of_dvd (maxPrimePow_dvd n))
  have hle : p ≤ maxPrimeFactor n := le_maxPrimeFactor_of_dvd hn hp hpn
  refine lt_of_le_of_ne hle ?_
  intro heq
  subst heq
  have hnotdvd : ¬ (maxPrimeFactor n ∣ n / maxPrimePow n) :=
    Nat.not_dvd_ordCompl (maxPrimeFactor_prime hn) (by omega)
  exact hnotdvd hdvd

theorem maxPrimePow_mul_lt {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hlt : p < maxPrimeFactor m) :
    maxPrimeFactor (p * m) = maxPrimeFactor m ∧ maxPrimePow (p * m) = maxPrimePow m := by
  have hpm : 2 ≤ p * m := by nlinarith [hp.two_le]
  have hmax : maxPrimeFactor (p * m) = maxPrimeFactor m := by
    apply le_antisymm
    · have hpr := maxPrimeFactor_prime hpm
      have hdvd := maxPrimeFactor_dvd hpm
      rcases hpr.dvd_mul.mp hdvd with h1 | h2
      · have heq : maxPrimeFactor (p * m) = p := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h1
        omega
      · exact le_maxPrimeFactor_of_dvd hm hpr h2
    · exact le_maxPrimeFactor_of_dvd hpm (maxPrimeFactor_prime hm)
        (dvd_mul_of_dvd_right (maxPrimeFactor_dvd hm) p)
  refine ⟨hmax, ?_⟩
  simp only [maxPrimePow, hmax]
  have hne : p ≠ maxPrimeFactor m := ne_of_lt hlt
  have hfp : p.factorization (maxPrimeFactor m) = 0 := by
    rw [Nat.Prime.factorization hp, Finsupp.single_eq_of_ne hne.symm]
  rw [Nat.factorization_mul (by have := hp.two_le; omega) (by omega), Finsupp.add_apply, hfp, zero_add]

end C53a
