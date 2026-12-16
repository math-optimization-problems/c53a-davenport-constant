module

public import C53a.Defs
public import C53a.Elementary
public import C53a.Olson
public import C53a.Rank2Lift
public import C53a.LoomisWhitney
public import C53a.FejerParseval
public import Mathlib.Tactic.NormNum.Prime


@[expose] public section

namespace C53a


theorem davenportK_le_of_eta_and_base_gen {p M B j₀ : ℕ}
    (heta : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasZeroSumLe p s)
    (hbase : ∀ s : Multiset (Fin 3 → ZMod p), B ≤ s.card → HasKZeroSums s j₀)
    (hBM : M ≤ B + p) (hBj : p * j₀ ≤ B) :
    ∀ k : ℕ, j₀ ≤ k → davenportK k p ≤ p * k + (B - p * j₀) := by
  intro k hk
  apply davenportK_le
  intro s hs
  have h1 : B + (k - j₀) * p ≤ s.card := by
    have hpk : p * k = p * j₀ + (k - j₀) * p := by
      rw [mul_comm (k - j₀) p, ← mul_add, Nat.add_sub_of_le hk]
    omega
  have hres := peel_iter heta hbase hBM (k - j₀) s h1
  rwa [Nat.add_sub_of_le hk] at hres

theorem hasZeroSumLe_mono {G : Type*} [AddCommGroup G] {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    {s : Multiset G} (h : HasZeroSumLe l₁ s) : HasZeroSumLe l₂ s := by
  obtain ⟨t, ht_le, ht_ne, ht_c, ht_s⟩ := h
  exact ⟨t, ht_le, ht_ne, le_trans ht_c hl, ht_s⟩

theorem odd_of_prime_ge_three {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p := by
  rcases Nat.even_or_odd p with ⟨k, hk⟩ | hodd
  · have h2 : 2 ∣ p := ⟨k, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    omega
  · exact hodd


def sLeBound (p M : ℕ) (extras : List (ℕ × ℕ)) (L : ℕ) : ℕ :=
  let b1 := if 3 * p - 2 ≤ L then min M (3 * p - 2) else M
  let b2 := if 2 * p - 2 ≤ L then min b1 (4 * p - 2) else b1
  let b3 := if (3 * p - 1) / 2 ≤ L then min b2 (6 * p - 3) else b2
  let b4 :=
    if L ≤ 2 * p - 1 ∧ 3 * (2 * p - 1 - L) ≤ 2 * p then
      min b3 ((p + 1) * (2 * p - 2 + (2 * p - 1 - L)) + 1)
    else b3
  extras.foldl (fun acc e => if e.1 ≤ L then min acc e.2 else acc) b4

theorem hasZeroSumLe_of_foldl_min {p L : ℕ} {s : Multiset (Fin 3 → ZMod p)}
    (extras : List (ℕ × ℕ))
    (hextras : ∀ e ∈ extras, ∀ s' : Multiset (Fin 3 → ZMod p), e.2 ≤ s'.card → HasZeroSumLe e.1 s')
    (acc : ℕ) (hacc : acc ≤ s.card → HasZeroSumLe L s)
    (hs : extras.foldl (fun a e => if e.1 ≤ L then min a e.2 else a) acc ≤ s.card) :
    HasZeroSumLe L s := by
  induction extras generalizing acc with
  | nil => exact hacc hs
  | cons e rest ih =>
    apply ih (fun e' he' => hextras e' (List.mem_cons_of_mem e he')) _ _ hs
    intro hcur
    dsimp only at hcur
    by_cases hle : e.1 ≤ L
    · rw [ite_eq_left_iff.mpr (fun h => (h hle).elim)] at hcur
      rcases min_le_iff.mp hcur with h1 | h2
      · exact hacc h1
      · exact hasZeroSumLe_mono hle (hextras e List.mem_cons_self s h2)
    · rw [ite_eq_right_iff.mpr (fun h => (hle h).elim)] at hcur
      exact hacc hcur

theorem hasZeroSumLe_of_sLeBound {p M L : ℕ} {extras : List (ℕ × ℕ)}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpL : p ≤ L)
    (heta : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasZeroSumLe p s)
    (hextras : ∀ e ∈ extras, ∀ s : Multiset (Fin 3 → ZMod p), e.2 ≤ s.card → HasZeroSumLe e.1 s)
    (s : Multiset (Fin 3 → ZMod p)) (hs : sLeBound p M extras L ≤ s.card) :
    HasZeroSumLe L s := by
  have hodd : Odd p := odd_of_prime_ge_three hp hp3
  unfold sLeBound at hs
  apply hasZeroSumLe_of_foldl_min extras hextras _ _ hs
  intro hb4
  have hb3_fn : ∀ b : ℕ, (b ≤ s.card → HasZeroSumLe L s) →
      (if L ≤ 2 * p - 1 ∧ 3 * (2 * p - 1 - L) ≤ 2 * p then
        min b ((p + 1) * (2 * p - 2 + (2 * p - 1 - L)) + 1) else b) ≤ s.card →
      HasZeroSumLe L s := by
    intro b hb hcur
    by_cases hwz : L ≤ 2 * p - 1 ∧ 3 * (2 * p - 1 - L) ≤ 2 * p
    · rw [ite_eq_left_iff.mpr (fun h => (h hwz).elim)] at hcur
      rcases min_le_iff.mp hcur with h1 | h2
      · exact hb h1
      · set k := 2 * p - 1 - L
        have hL_eq : 2 * p - 1 - k = L := by omega
        have hM_eq : (2 * p - 1 + k) - 1 = 2 * p - 2 + k := by omega
        have hres := bsp_lemma22_lift (M := 2 * p - 1 + k) (l := 2 * p - 1 - k)
          hp (by omega) (by omega) (wang_zhao_short_rank2 hp hp3 hwz.2) s (by rwa [hM_eq])
        rwa [hL_eq] at hres
    · rw [ite_eq_right_iff.mpr (fun h => (hwz h).elim)] at hcur
      exact hb hcur
  apply hb3_fn _ _ hb4
  intro hb3
  have hb2_fn : ∀ b : ℕ, (b ≤ s.card → HasZeroSumLe L s) →
      (if (3 * p - 1) / 2 ≤ L then min b (6 * p - 3) else b) ≤ s.card →
      HasZeroSumLe L s := by
    intro b hb hcur
    by_cases hbsp : (3 * p - 1) / 2 ≤ L
    · rw [ite_eq_left_iff.mpr (fun h => (h hbsp).elim)] at hcur
      rcases min_le_iff.mp hcur with h1 | h2
      · exact hb h1
      · exact hasZeroSumLe_mono hbsp (bsp_lemma21_rank3 hp hp3 s h2)
    · rw [ite_eq_right_iff.mpr (fun h => (hbsp h).elim)] at hcur
      exact hb hcur
  apply hb2_fn _ _ hb3
  intro hb2
  have hb1_fn : ∀ b : ℕ, (b ≤ s.card → HasZeroSumLe L s) →
      (if 2 * p - 2 ≤ L then min b (4 * p - 2) else b) ≤ s.card →
      HasZeroSumLe L s := by
    intro b hb hcur
    by_cases hol : 2 * p - 2 ≤ L
    · rw [ite_eq_left_iff.mpr (fun h => (h hol).elim)] at hcur
      rcases min_le_iff.mp hcur with h1 | h2
      · exact hb h1
      · exact hasZeroSumLe_mono hol (olson_sLe_2p_sub_2_rank3 hp hp3 s h2)
    · rw [ite_eq_right_iff.mpr (fun h => (hol h).elim)] at hcur
      exact hb hcur
  apply hb1_fn _ _ hb2
  intro hb1
  by_cases hdav : 3 * p - 2 ≤ L
  · rw [ite_eq_left_iff.mpr (fun h => (h hdav).elim)] at hb1
    rcases min_le_iff.mp hb1 with h1 | h2
    · exact hasZeroSumLe_mono hpL (heta s h1)
    · obtain ⟨s', hs'_le, hs'_card⟩ := multiset_exists_sub_of_card_le s h2
      obtain ⟨t, ht_le, ht_ne, ht_sum⟩ :=
        olson_davenport_prime_pow_le (a := 1) (q := p) (r := 3) hp (pow_one p).symm s' (by omega)
      have ht_card : t.card ≤ L := le_trans (Multiset.card_le_card ht_le) (by omega)
      exact ⟨t, ht_le.trans hs'_le, ht_ne, ht_card, ht_sum⟩
  · rw [ite_eq_right_iff.mpr (fun h => (hdav h).elim)] at hb1
    exact hasZeroSumLe_mono hpL (heta s hb1)

def rleStep (p M : ℕ) (extras : List (ℕ × ℕ)) (B : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.1 = 0 then B else max (sLeBound p M extras e.2) (B + e.2) + (e.1 - 1) * e.2

def rleBase (p M : ℕ) (extras : List (ℕ × ℕ)) (rle : List (ℕ × ℕ)) : ℕ :=
  rle.foldl (rleStep p M extras) 0

def rleCount (rle : List (ℕ × ℕ)) : ℕ :=
  rle.foldl (fun k e => k + e.1) 0

theorem hasKZeroSums_of_rleBase_aux {p M : ℕ} {extras : List (ℕ × ℕ)}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (heta : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasZeroSumLe p s)
    (hextras : ∀ e ∈ extras, ∀ s : Multiset (Fin 3 → ZMod p), e.2 ≤ s.card → HasZeroSumLe e.1 s) :
    ∀ (rle : List (ℕ × ℕ)) (B k : ℕ),
      (∀ e ∈ rle, p ≤ e.2) →
      (∀ s : Multiset (Fin 3 → ZMod p), B ≤ s.card → HasKZeroSums s k) →
      ∀ s : Multiset (Fin 3 → ZMod p),
        rle.foldl (rleStep p M extras) B ≤ s.card →
        HasKZeroSums s (rle.foldl (fun acc e => acc + e.1) k)
  | [], _, _, _, hbase, s, hs => hbase s hs
  | (cnt, L) :: rest, B, k, hall, hbase, s, hs => by
    have hpL : p ≤ L := hall (cnt, L) List.mem_cons_self
    have hrest : ∀ e ∈ rest, p ≤ e.2 := fun e he => hall e (List.mem_cons_of_mem _ he)
    have hnext : ∀ s' : Multiset (Fin 3 → ZMod p),
        rleStep p M extras B (cnt, L) ≤ s'.card → HasKZeroSums s' (k + cnt) := by
      intro s' hs'
      unfold rleStep at hs'
      dsimp only at hs'
      by_cases h0 : cnt = 0
      · subst h0
        rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at hs'
        simpa using hbase s' hs'
      · rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim)] at hs'
        have hshort : ∀ u : Multiset (Fin 3 → ZMod p),
            sLeBound p M extras L ≤ u.card → HasZeroSumLe L u :=
          hasZeroSumLe_of_sLeBound hp hp3 hpL heta hextras
        have h1 : ∀ u : Multiset (Fin 3 → ZMod p),
            max (sLeBound p M extras L) (B + L) ≤ u.card → HasKZeroSums u (k + 1) :=
          peel_step hshort hbase
        have hBM : sLeBound p M extras L ≤ max (sLeBound p M extras L) (B + L) + L :=
          le_trans (le_max_left _ _) (Nat.le_add_right _ _)
        have hres := peel_iter hshort h1 hBM (cnt - 1) s' hs'
        have hk_eq : k + 1 + (cnt - 1) = k + cnt := by omega
        rwa [hk_eq] at hres
    exact hasKZeroSums_of_rleBase_aux hp hp3 heta hextras rest _ (k + cnt) hrest hnext s hs

theorem hasKZeroSums_of_rleBase {p M : ℕ} {extras rle : List (ℕ × ℕ)}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (heta : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasZeroSumLe p s)
    (hextras : ∀ e ∈ extras, ∀ s : Multiset (Fin 3 → ZMod p), e.2 ≤ s.card → HasZeroSumLe e.1 s)
    (hall : ∀ e ∈ rle, p ≤ e.2) :
    ∀ s : Multiset (Fin 3 → ZMod p),
      rleBase p M extras rle ≤ s.card → HasKZeroSums s (rleCount rle) := by
  apply hasKZeroSums_of_rleBase_aux hp hp3 heta hextras rle 0 0 hall
  intro s _
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

def rleLocalOk (p M : ℕ) (extras rle : List (ℕ × ℕ)) (q_min : ℕ) : Bool :=
  let B0 := rleBase p M extras rle
  let B := max B0 (M - p)
  let j0 := rleCount rle
  rle.all (fun e => decide (p ≤ e.2)) &&
  decide (j0 ≤ 3 * p - 2) &&
  decide (p * j0 ≤ B) &&
  decide (434 * (B - p * j0) ≤ 868 * (p - 1) + 377 * (p - 1) * q_min)

theorem prime_local_from_rle {p M q_min : ℕ} {extras rle : List (ℕ × ℕ)}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (heta : ∀ s : Multiset (Fin 3 → ZMod p), M ≤ s.card → HasZeroSumLe p s)
    (hextras : ∀ e ∈ extras, ∀ s : Multiset (Fin 3 → ZMod p), e.2 ≤ s.card → HasZeroSumLe e.1 s)
    (hqmin : ∀ q : ℕ, q.Prime → p < q → q_min ≤ q)
    (hok : rleLocalOk p M extras rle q_min = true) :
    ∃ c : ℕ,
      (∀ k : ℕ, 3 * p - 2 ≤ k → davenportK k p ≤ p * k + c) ∧
      (∀ q : ℕ, q.Prime → p < q → 434 * c ≤ 868 * (p - 1) + 377 * (p - 1) * q) := by
  simp only [rleLocalOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hall, hj0_le⟩, hBj⟩, hbound⟩ := hok
  set B := max (rleBase p M extras rle) (M - p)
  set j0 := rleCount rle
  have hbase : ∀ s : Multiset (Fin 3 → ZMod p), B ≤ s.card → HasKZeroSums s j0 := by
    intro s hs
    exact hasKZeroSums_of_rleBase hp hp3 heta hextras hall s (le_trans (le_max_left _ _) hs)
  have hBM : M ≤ B + p := by
    have : M - p ≤ B := le_max_right _ _
    omega
  refine ⟨B - p * j0, ?_, ?_⟩
  · intro k hk
    exact davenportK_le_of_eta_and_base_gen heta hbase hBM hBj k (le_trans hj0_le hk)
  · intro q hq hpq
    have hq_ge : q_min ≤ q := hqmin q hq hpq
    have hmul : 377 * (p - 1) * q_min ≤ 377 * (p - 1) * q :=
      Nat.mul_le_mul_left _ hq_ge
    omega


theorem next_prime_ge_of_check {p q_min : ℕ}
    (hcheck : (List.range (q_min - (p + 1))).all (fun i => decide (¬ (p + 1 + i).Prime)) = true) :
    ∀ q : ℕ, q.Prime → p < q → q_min ≤ q := by
  intro q hq hpq
  by_contra hlt
  have hidx : q - (p + 1) < q_min - (p + 1) := by omega
  rw [List.all_eq_true] at hcheck
  have hmem : q - (p + 1) ∈ List.range (q_min - (p + 1)) := List.mem_range.mpr hidx
  have hnot := of_decide_eq_true (hcheck (q - (p + 1)) hmem)
  have heq : p + 1 + (q - (p + 1)) = q := by omega
  rw [heq] at hnot
  exact hnot hq

theorem eta_rank3_of_rank2 {p : ℕ} (hp : p.Prime) :
    ∀ s : Multiset (Fin 3 → ZMod p), (p + 1) * (3 * p - 3) + 1 ≤ s.card → HasZeroSumLe p s := by
  have hp2 : 2 ≤ p := hp.two_le
  have hM : (3 * p - 2) - 1 = 3 * p - 3 := by omega
  intro s hs
  exact bsp_lemma22_lift (M := 3 * p - 2) (l := p) hp (by omega) (by omega)
    (eta_rank2_le hp) s (by rwa [hM])

theorem prime_local_bound_ge_101 {p : ℕ} (hp : p.Prime) (hp101 : 101 ≤ p) :
    ∃ c : ℕ,
      (∀ k : ℕ, 3 * p - 2 ≤ k → davenportK k p ≤ p * k + c) ∧
      (∀ q : ℕ, q.Prime → p < q → 434 * c ≤ 868 * (p - 1) + 377 * (p - 1) * q) := by
  have hp3 : 3 ≤ p := by omega
  have hodd : Odd p := odd_of_prime_ge_three hp hp3
  have heta : ∀ s : Multiset (Fin 3 → ZMod p), 232 * p ≤ s.card → HasZeroSumLe p s :=
    eta_fejer_infinite_tail hp hp101
  have hbase1 : ∀ s : Multiset (Fin 3 → ZMod p), 3 * p - 2 ≤ s.card → HasKZeroSums s 1 := by
    intro s hs
    obtain ⟨t, ht_le, ht_ne, ht_sum⟩ :=
      olson_davenport_prime_pow_le (a := 1) (q := p) (r := 3) hp (pow_one p).symm s (by omega)
    exact ⟨fun _ => t, fun _ => ht_ne, fun _ => ht_sum, by simpa using ht_le⟩
  have hbase2 : ∀ s : Multiset (Fin 3 → ZMod p), 5 * p - 4 ≤ s.card → HasKZeroSums s 2 := by
    have hstep := peel_step (olson_sLe_2p_sub_2_rank3 hp hp3) hbase1
    have hmax : max (4 * p - 2) (3 * p - 2 + (2 * p - 2)) = 5 * p - 4 := by omega
    rwa [hmax] at hstep
  have hbase152 : ∀ s : Multiset (Fin 3 → ZMod p), 231 * p ≤ s.card → HasKZeroSums s 152 := by
    intro s hs
    have hBM : 6 * p - 3 ≤ 5 * p - 4 + (3 * p - 1) / 2 := by omega
    have hle : 5 * p - 4 + 150 * ((3 * p - 1) / 2) ≤ s.card := by
      have : 2 * ((3 * p - 1) / 2) ≤ 3 * p - 1 := Nat.mul_div_le (3 * p - 1) 2
      omega
    exact peel_iter (bsp_lemma21_rank3 hp hp3) hbase2 hBM 150 s hle
  refine ⟨79 * p, ?_, ?_⟩
  · intro k hk
    have hres := davenportK_le_of_eta_and_base_gen heta hbase152 (by omega) (by omega) k (by omega)
    have hc : 231 * p - p * 152 = 79 * p := by omega
    rwa [hc] at hres
  · intro q hq hpq
    have hq2 : p + 2 ≤ q := by
      by_contra hlt
      have hqp : q = p + 1 := by omega
      subst hqp
      obtain ⟨r, hr⟩ := hodd
      have h2dvd : 2 ∣ p + 1 := ⟨r + 1, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2dvd
      omega
    have hZ : (434 * (79 * p) : ℤ) ≤ 868 * ((p : ℤ) - 1) + 377 * ((p : ℤ) - 1) * (q : ℤ) := by
      have hpZ : (101 : ℤ) ≤ p := by exact_mod_cast hp101
      have hqZ : (p : ℤ) + 2 ≤ q := by exact_mod_cast hq2
      nlinarith
    have hp1 : 1 ≤ p := by omega
    have hcast : ((434 * (79 * p) : ℕ) : ℤ) ≤ ((868 * (p - 1) + 377 * (p - 1) * q : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hp1]
      exact hZ
    exact_mod_cast hcast

private theorem prime_local_rank2 {p q_min : ℕ} (rle : List (ℕ × ℕ))
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hgap : (List.range (q_min - (p + 1))).all (fun i => decide (¬ (p + 1 + i).Prime)) = true)
    (hok : rleLocalOk p ((p + 1) * (3 * p - 3) + 1) [] rle q_min = true) :
    ∃ c : ℕ,
      (∀ k : ℕ, 3 * p - 2 ≤ k → davenportK k p ≤ p * k + c) ∧
      (∀ q : ℕ, q.Prime → p < q → 434 * c ≤ 868 * (p - 1) + 377 * (p - 1) * q) :=
  prime_local_from_rle hp hp3 (eta_rank3_of_rank2 hp) (fun _ h => (List.not_mem_nil h).elim)
    (next_prime_ge_of_check hgap) hok

private theorem prime_local_fejer {p m M q_min : ℕ} (rle : List (ℕ × ℕ))
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hfejer : fejerCertOk p m M = true)
    (hgap : (List.range (q_min - (p + 1))).all (fun i => decide (¬ (p + 1 + i).Prime)) = true)
    (hok : rleLocalOk p M [] rle q_min = true) :
    ∃ c : ℕ,
      (∀ k : ℕ, 3 * p - 2 ≤ k → davenportK k p ≤ p * k + c) ∧
      (∀ q : ℕ, q.Prime → p < q → 434 * c ≤ 868 * (p - 1) + 377 * (p - 1) * q) :=
  prime_local_from_rle hp hp3 (eta_fejer_of_checker hp hfejer) (fun _ h => (List.not_mem_nil h).elim)
    (next_prime_ge_of_check hgap) hok

private theorem prime_local_29 :
    ∃ c : ℕ,
      (∀ k : ℕ, 3 * 29 - 2 ≤ k → davenportK k 29 ≤ 29 * k + c) ∧
      (∀ q : ℕ, q.Prime → 29 < q → 434 * c ≤ 868 * (29 - 1) + 377 * (29 - 1) * q) := by
  have hp : Nat.Prime 29 := by decide
  have hf35 : fejerCertOkL 29 2 35 2451 = true := by rfl
  have hf40 : fejerCertOkL 29 3 40 2061 = true := by rfl
  have hextras : ∀ e ∈ ([(35, 2451), (40, 2061)] : List (ℕ × ℕ)),
      ∀ s : Multiset (Fin 3 → ZMod 29), e.2 ≤ s.card → HasZeroSumLe e.1 s := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact eta_fejer_of_checker_L hp hf35
    · exact eta_fejer_of_checker_L hp hf40
  exact prime_local_from_rle (M := 2521) (q_min := 31)
    (extras := [(35, 2451), (40, 2061)])
    (rle := [(1, 85), (1, 56), (44, 43), (4, 40), (1, 39), (5, 38), (2, 35)])
    hp (by omega) (eta_rank3_of_rank2 hp) hextras
    (next_prime_ge_of_check (p := 29) (q_min := 31) (by decide)) (by rfl)

theorem prime_local_bound {p : ℕ} (hp : p.Prime) :
    ∃ c : ℕ,
      (∀ k : ℕ, 3 * p - 2 ≤ k → davenportK k p ≤ p * k + c) ∧
      (∀ q : ℕ, q.Prime → p < q → 434 * c ≤ 868 * (p - 1) + 377 * (p - 1) * q) := by
  by_cases h101 : 101 ≤ p
  · exact prime_local_bound_ge_101 hp h101
  · have hlt : p < 101 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    ·
      refine ⟨3, fun k hk => davenportK_two_le k (by omega), fun q hq hpq => ?_⟩
      omega
    · exact prime_local_rank2 (q_min := 5) [(1, 7), (4, 4)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 7) [(1, 13), (1, 8), (6, 7), (1, 6)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 11) [(1, 19), (1, 12), (9, 10), (2, 9)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 13) [(1, 31), (1, 20), (16, 16), (1, 15), (2, 14)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 17) [(1, 37), (1, 24), (19, 19), (1, 18), (3, 17)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 19) [(1, 49), (1, 32), (26, 25), (1, 24), (4, 22)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 23) [(1, 55), (1, 36), (29, 28), (1, 27), (1, 26), (4, 25)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 29) [(1, 67), (1, 44), (36, 34), (1, 33), (1, 31), (6, 30)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_29
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 37) [(1, 91), (1, 60), (49, 46), (1, 45), (1, 44), (1, 42), (8, 41)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_rank2 (q_min := 41) [(1, 109), (1, 72), (59, 55), (1, 54), (1, 53), (1, 51), (1, 50), (9, 49)] hp (by omega) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 2) (M := 4716) (q_min := 43) [(1, 121), (1, 80), (66, 61), (1, 59), (1, 58), (1, 57), (1, 55), (4, 54)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 3) (M := 4892) (q_min := 47) [(1, 127), (1, 84), (69, 64), (1, 63), (1, 62), (1, 60), (1, 59)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 3) (M := 5324) (q_min := 53) [(1, 139), (1, 92), (72, 70)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 3) (M := 6119) (q_min := 59) [(1, 157), (1, 104), (74, 79)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 4) (M := 6836) (q_min := 61) [(1, 175), (1, 116), (74, 88)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 4) (M := 7068) (q_min := 67) [(1, 181), (1, 120), (74, 91)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 4) (M := 7873) (q_min := 71) [(1, 199), (1, 132), (75, 100)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 5) (M := 8437) (q_min := 73) [(1, 211), (1, 140), (76, 106)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 5) (M := 8659) (q_min := 79) [(1, 217), (1, 144), (76, 109)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 5) (M := 9397) (q_min := 83) [(1, 235), (1, 156), (76, 118)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 5) (M := 9933) (q_min := 89) [(1, 247), (1, 164), (76, 124)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 6) (M := 10716) (q_min := 97) [(1, 265), (1, 176), (77, 133)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exact prime_local_fejer (m := 6) (M := 11758) (q_min := 101) [(1, 289), (1, 192), (77, 145)] hp (by omega) (by rfl) (by decide) (by rfl)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)


theorem davenport_pointwise_bound :
    ∀ n : ℕ, 2 ≤ n → 434 * davenport n + 377 * maxPrimePow n + 868 ≤ 1679 * n := by
  have hind : ∀ K : ℕ, ∀ n : ℕ, 2 ≤ n → n / maxPrimePow n = K →
      434 * davenport n + 377 * maxPrimePow n + 868 ≤ 1679 * n := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro n hn hK
      have hQdvd : maxPrimePow n ∣ n := maxPrimePow_dvd n
      have hQpos : 1 ≤ maxPrimePow n := maxPrimePow_pos hn
      have hQge2 : 2 ≤ maxPrimePow n := maxPrimePow_ge_two hn
      have hn_eq : maxPrimePow n * K = n := by
        rw [← hK]; exact Nat.mul_div_cancel' hQdvd
      have hKpos : 1 ≤ K := by
        by_contra h0
        have : K = 0 := by omega
        rw [this, mul_zero] at hn_eq; omega
      by_cases hK1 : K = 1
      ·
        have hnQ : n = maxPrimePow n := by
          calc n = maxPrimePow n * K := hn_eq.symm
            _ = maxPrimePow n := by rw [hK1, mul_one]
        have hdav : davenport n ≤ 3 * n - 2 := by
          have hp := maxPrimeFactor_prime hn
          have ha : 1 ≤ n.factorization (maxPrimeFactor n) :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
              (Nat.support_factorization n ▸ maxPrimeFactor_mem hn))
          rw [hnQ]
          exact (olson_prime_power_davenport hp ha).le
        omega
      ·
        have hK2 : 2 ≤ K := by omega
        set p := K.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpK : p ∣ K := Nat.minFac_dvd K
        have hp_lt_pmax : p < maxPrimeFactor n :=
          prime_lt_maxPrimeFactor_of_dvd_cofactor hn hp (hK.symm ▸ hpK)
        set K' := K / p
        have hK_eq : p * K' = K := Nat.mul_div_cancel' hpK
        have hK'_pos : 1 ≤ K' := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hK_eq; omega
        have hK'_lt : K' < K := by
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        set m := maxPrimePow n * K'
        have hm2 : 2 ≤ m := by dsimp only [m]; nlinarith
        have hpm_eq : p * m = n := by
          calc p * m = maxPrimePow n * (p * K') := by ring
            _ = maxPrimePow n * K := by rw [hK_eq]
            _ = n := hn_eq
        have hp_lt_m : p < maxPrimeFactor m := by
          have hpmax_dvd_m : maxPrimeFactor n ∣ m :=
            dvd_mul_of_dvd_left (dvd_trans (by
              have hpos : 1 ≤ n.factorization (maxPrimeFactor n) :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
                  (Nat.support_factorization n ▸ maxPrimeFactor_mem hn))
              exact dvd_pow_self (maxPrimeFactor n) (by omega)) (dvd_refl (maxPrimePow n))) K'
          have hle := le_maxPrimeFactor_of_dvd hm2 (maxPrimeFactor_prime hn) hpmax_dvd_m
          omega
        have ⟨hpf_eq, hpp_eq⟩ := maxPrimePow_mul_lt hm2 hp hp_lt_m
        rw [hpm_eq] at hpf_eq hpp_eq
        have hm_div : m / maxPrimePow m = K' := by
          rw [← hpp_eq]
          exact Nat.mul_div_cancel_left K' (by omega)
        have hIH := ih K' hK'_lt m hm2 hm_div
        rw [← hpp_eq] at hIH
        obtain ⟨c, hc_dav, hc_ineq⟩ := prime_local_bound hp
        have hdm_ge : 3 * p - 2 ≤ davenport m := by
          have hlb := davenport_lower_bound (by omega : 1 ≤ m)
          have hpm_le : p ≤ m := by
            have := maxPrimeFactor_le_maxPrimePow hn
            nlinarith
          omega
        have hstep1 : davenport n ≤ p * davenport m + c := by
          rw [← hpm_eq]
          exact le_trans (inductive_inequality (by have := hp.two_le; omega) (by omega))
            (hc_dav (davenport m) hdm_ge)
        have hc_Q : 434 * c ≤ 868 * (p - 1) + 377 * (p - 1) * maxPrimePow n := by
          have h1 := hc_ineq (maxPrimeFactor n) (maxPrimeFactor_prime hn) hp_lt_pmax
          have h2 : maxPrimeFactor n ≤ maxPrimePow n := maxPrimeFactor_le_maxPrimePow hn
          have h3 : 377 * (p - 1) * maxPrimeFactor n ≤ 377 * (p - 1) * maxPrimePow n :=
            Nat.mul_le_mul_left _ h2
          omega
        have hp1 : 1 ≤ p := hp.one_le
        have hstep1Z : (davenport n : ℤ) ≤ (p : ℤ) * (davenport m : ℤ) + (c : ℤ) := by
          exact_mod_cast hstep1
        have hIHZ : 434 * (davenport m : ℤ) + 377 * (maxPrimePow n : ℤ) + 868 ≤ 1679 * (m : ℤ) := by
          exact_mod_cast hIH
        have hcQZ : 434 * (c : ℤ) ≤ 868 * ((p : ℤ) - 1) + 377 * ((p : ℤ) - 1) * (maxPrimePow n : ℤ) := by
          have hcast : ((434 * c : ℕ) : ℤ) ≤ ((868 * (p - 1) + 377 * (p - 1) * maxPrimePow n : ℕ) : ℤ) :=
            Int.ofNat_le.mpr hc_Q
          push_cast [Nat.cast_sub hp1] at hcast
          exact hcast
        have hpmZ : (p : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hpm_eq
        have hpZ0 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        have hfinalZ : 434 * (davenport n : ℤ) + 377 * (maxPrimePow n : ℤ) + 868 ≤ 1679 * (n : ℤ) := by
          nlinarith only [hstep1Z, hIHZ, hcQZ, hpmZ, hpZ0]
        exact_mod_cast hfinalZ
  intro n hn
  exact hind (n / maxPrimePow n) n hn rfl

theorem davenport_ratio_nat (n : ℕ) (hn : 2 ≤ n) :
    434 * (davenport n - 1) ≤ 1679 * (n - 1) := by
  have hpt := davenport_pointwise_bound n hn
  have hQ := maxPrimePow_ge_two hn
  have hlb := davenport_lower_bound (by omega : 1 ≤ n)
  omega

theorem ratio_le_bound (n : ℕ) (hn : 2 ≤ n) :
    ((davenport n : ℝ) - 1) / ((n : ℝ) - 1) ≤ (1679 : ℝ) / (434 : ℝ) := by
  have hnat := davenport_ratio_nat n hn
  have hlb := davenport_lower_bound (by omega : 1 ≤ n)
  have h1 : 1 ≤ davenport n := by omega
  have h2 : 1 ≤ n := by omega
  have hR : (434 : ℝ) * ((davenport n : ℝ) - 1) ≤ 1679 * ((n : ℝ) - 1) := by
    have hc : ((434 * (davenport n - 1) : ℕ) : ℝ) ≤ ((1679 * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hc
    exact hc
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 434)]
  linarith

theorem normalizedRatios_bddAbove : BddAbove normalizedRatios := by
  refine ⟨(1679 : ℝ) / (434 : ℝ), ?_⟩
  rintro x ⟨n, hn, rfl⟩
  exact ratio_le_bound n hn

theorem normalizedRatios_nonempty : normalizedRatios.Nonempty :=
  ⟨((davenport 2 : ℝ) - 1) / ((2 : ℝ) - 1), 2, le_refl 2, rfl⟩

theorem three_le_C_53 : (3 : ℝ) ≤ C_53 := by
  have hmem : ((davenport 2 : ℝ) - 1) / ((2 : ℝ) - 1) ∈ normalizedRatios :=
    ⟨2, le_refl 2, rfl⟩
  have hlb : 4 ≤ davenport 2 := by
    have := davenport_lower_bound (n := 2) (by omega)
    omega
  have hge3 : (3 : ℝ) ≤ ((davenport 2 : ℝ) - 1) / ((2 : ℝ) - 1) := by
    have h4 : (4 : ℝ) ≤ (davenport 2 : ℝ) := by exact_mod_cast hlb
    linarith
  exact le_trans hge3 (le_csSup normalizedRatios_bddAbove hmem)

theorem C_53_le_exact : C_53 ≤ (1679 : ℝ) / (434 : ℝ) := by
  apply csSup_le normalizedRatios_nonempty
  rintro x ⟨n, hn, rfl⟩
  exact ratio_le_bound n hn

end C53a
