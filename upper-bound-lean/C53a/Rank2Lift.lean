module

public import C53a.Olson
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic


@[expose] public section

open Finset BigOperators Polynomial

namespace C53a


noncomputable def binomPoly (p : ℕ) (t : ℕ) : Polynomial (ZMod p) :=
  C ((t.factorial : ZMod p)⁻¹) * ∏ i ∈ Finset.range t, (X - C (i : ZMod p))

theorem descFactorial_eq_prod_range (a t : ℕ) :
    (a.descFactorial t : ℕ) = ∏ i ∈ Finset.range t, (a - i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

theorem factorial_ne_zero_zmod {p t : ℕ} (hp : p.Prime) (ht : t < p) :
    (t.factorial : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ t.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hle : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
    intro n
    induction n with
    | zero => intro h; simp only [Nat.factorial_zero] at h; have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
    | succ m ih =>
      intro h
      rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos m) h1
      · exact le_trans (ih h2) (Nat.le_succ m)
  have := hle t hdvd
  omega

theorem binomPoly_eval_nat {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : t < p) (a : ℕ) :
    (binomPoly p t).eval (a : ZMod p) = (a.choose t : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne : (t.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod hp ht
  have hprod_eval : (∏ i ∈ Finset.range t, ((a : ZMod p) - (i : ZMod p))) =
      ((a.descFactorial t : ℕ) : ZMod p) := by
    by_cases hta : t ≤ a
    · rw [descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≤ a := le_trans (le_of_lt (Finset.mem_range.mp hi)) hta
      rw [Nat.cast_sub hi']
    · have ha_lt : a < t := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr ha_lt, Nat.cast_zero]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr ha_lt) (sub_self _)
  simp only [binomPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [hprod_eval, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ hfac_ne, one_mul]

theorem natDegree_prod_X_sub_C {p : ℕ} (hp : p.Prime) (t : ℕ) (f : ℕ → ZMod p) :
    (∏ i ∈ Finset.range t, (X - C (f i))).natDegree = t := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  have h1 : ∀ i ∈ Finset.range t, (X - C (f i)).natDegree = 1 :=
    fun i _ => Polynomial.natDegree_X_sub_C (f i)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem binomPoly_natDegree {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : t < p) :
    (binomPoly p t).natDegree = t ∧ (binomPoly p t).leadingCoeff = (t.factorial : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne : (t.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod hp ht
  have hinv_ne : ((t.factorial : ZMod p)⁻¹) ≠ 0 := inv_ne_zero hfac_ne
  let Q : Polynomial (ZMod p) := ∏ i ∈ Finset.range t, (X - C (i : ZMod p))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = t := natDegree_prod_X_sub_C hp t (fun i => (i : ZMod p))
  refine ⟨?_, ?_⟩
  · dsimp only [binomPoly]
    rw [Polynomial.natDegree_C_mul hinv_ne]
    exact hQ_deg
  · dsimp only [binomPoly]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQ_monic.leadingCoeff, mul_one]

theorem exists_binomPoly_combo {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ), k < p → ∀ (P : Polynomial (ZMod p)), P.natDegree ≤ k →
      ∃ c : ℕ → ZMod p, P = ∑ t ∈ Finset.range (k + 1), C (c t) * binomPoly p t := by
  intro k
  induction k with
  | zero =>
    intro _ P hdeg
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    have hP : P = C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hb0 : binomPoly p 0 = 1 := by
      simp only [binomPoly, Nat.factorial_zero, Nat.cast_one, inv_one, Finset.range_zero,
        Finset.prod_empty, mul_one, map_one]
    rw [hb0, mul_one]
    exact hP
  | succ k ih =>
    intro hkp P hdeg
    have : Fact p.Prime := ⟨hp⟩
    have ⟨hb_deg, hb_lc⟩ := binomPoly_natDegree hp hkp
    let a : ZMod p := P.coeff (k + 1) * ((k + 1).factorial : ZMod p)
    let P' : Polynomial (ZMod p) := P - C a * binomPoly p (k + 1)
    have hP'_deg : P'.natDegree ≤ k := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro d hd
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hdeq : d = k + 1
      · subst hdeq
        have hb_coeff : (binomPoly p (k + 1)).coeff (k + 1) = ((k + 1).factorial : ZMod p)⁻¹ := by
          have hlc : (binomPoly p (k + 1)).coeff (binomPoly p (k + 1)).natDegree =
              (binomPoly p (k + 1)).leadingCoeff := rfl
          rw [hb_deg] at hlc
          exact hlc.trans hb_lc
        rw [hb_coeff]
        have hfac_ne : (((k + 1).factorial : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod hp hkp
        dsimp only [a]
        rw [mul_assoc, mul_inv_cancel₀ hfac_ne, mul_one, sub_self]
      · have h1 : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (binomPoly p (k + 1)).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h1, h2, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih (by omega) P' hP'_deg
    refine ⟨fun t => if t = k + 1 then a else c t, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    have hsum_eq : (∑ t ∈ Finset.range (k + 1), C (if t = k + 1 then a else c t) * binomPoly p t) =
        ∑ t ∈ Finset.range (k + 1), C (c t) * binomPoly p t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ k + 1 := ne_of_lt (Finset.mem_range.mp ht)
      rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
    rw [hsum_eq, ← hc]
    dsimp only [P']
    ring

theorem wang_zhao_short_rank2 {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 3 * k ≤ 2 * p)
    (s : Multiset (Fin 2 → ZMod p)) (hs : 2 * p - 1 + k ≤ s.card) :
    HasZeroSumLe (2 * p - 1 - k) s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hkp : k < p := by omega
  let n := 2 * p - 1 + k
  obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
  by_contra hno
  have hshort0 : ∀ j, 1 ≤ j → j ≤ 2 * p - 1 - k → zeroSumCount f j = 0 := by
    intro j hj1 hj2
    by_contra hne
    obtain ⟨t, ht_le, ht_card, ht_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne)
    apply hno
    refine ⟨t, ht_le, ?_, by omega, ht_sum⟩
    intro h0; rw [h0] at ht_card; simp at ht_card; omega
  have hlong0 : ∀ j, 2 * p ≤ j → j ≤ n → zeroSumCount f j = 0 := by
    intro j hj1 hj2
    by_contra hne
    obtain ⟨Z, hZ_le, hZ_card, hZ_sum⟩ := exists_zeroSum_of_zeroSumCount_pos hf (Nat.pos_of_ne_zero hne)
    obtain ⟨Z', hZ'_le, hZ'_card⟩ := multiset_exists_sub_of_card_le Z (by omega : 2 * p - 1 ≤ Z.card)
    have hZ'_ex : HasZeroSum Z' :=
      olson_davenport_prime_pow_le (a := 1) (q := p) (r := 2) hp (pow_one p).symm Z' (by omega)
    obtain ⟨Y, hY_le_Z', hY_ne, hY_sum⟩ := hZ'_ex
    have hY_le_Z : Y ≤ Z := hY_le_Z'.trans hZ'_le
    have hY_gt : 2 * p - k ≤ Y.card := by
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
    have hZY_gt : 2 * p - k ≤ (Z - Y).card := by
      by_contra hlt; apply hno
      exact ⟨Z - Y, (Multiset.sub_le_self Z Y).trans hZ_le, hZY_ne, by omega, hZY_sum⟩
    rw [Multiset.card_sub hY_le_Z, hZ_card] at hZY_gt
    omega
  have hcong_t : ∀ t ∈ Finset.range (k + 1),
      ((n.choose t : ℕ) : ZMod p) +
        ∑ j ∈ Finset.Icc (2 * p - k) (2 * p - 1),
          ((-1 : ZMod p) ^ j) * ((((n - j).choose t : ℕ) : ZMod p) * (zeroSumCount f j : ZMod p)) = 0 := by
    intro t ht
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hdc := olson_by_card_double_count hp (r := 2) (n := n) (m := n - t)
      (by omega) (by omega) f
    let S_keep : Finset ℕ := insert 0 (Finset.Icc (2 * p - k) (2 * p - 1))
    have hsub : S_keep ⊆ Finset.range (n - t + 1) := by
      intro j hj
      simp only [S_keep, Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    have hzero_out : ∀ j ∈ Finset.range (n - t + 1), j ∉ S_keep →
        ((-1 : ZMod p) ^ j) * (((n - j).choose (n - t - j) : ZMod p) * (zeroSumCount f j : ZMod p)) = 0 := by
      intro j hj hnj
      simp only [S_keep, Finset.mem_insert, Finset.mem_Icc, not_or, not_and_or, not_le] at hnj
      rw [Finset.mem_range] at hj
      have hz : zeroSumCount f j = 0 := by
        by_cases h1 : j ≤ 2 * p - 1 - k
        · exact hshort0 j (by omega) h1
        · exact hlong0 j (by omega) (by omega)
      rw [hz, Nat.cast_zero, mul_zero, mul_zero]
    rw [← Finset.sum_subset hsub hzero_out] at hdc
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hdc
    simp only [pow_zero, zeroSumCount_zero, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at hdc
    have hc0 : n.choose (n - t) = n.choose t := Nat.choose_symm (by omega)
    rw [hc0] at hdc
    rw [← hdc]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hsym : (n - j).choose (n - t - j) = (n - j).choose t := by
      have : n - t - j = (n - j) - t := by omega
      rw [this]
      exact Nat.choose_symm (by omega)
    rw [hsym]
  let P : Polynomial (ZMod p) := ∏ i ∈ Finset.range k, (X - C ((k + i : ℕ) : ZMod p))
  have hP_deg : P.natDegree ≤ k :=
    le_of_eq (natDegree_prod_X_sub_C hp k (fun i => ((k + i : ℕ) : ZMod p)))
  obtain ⟨c, hc⟩ := exists_binomPoly_combo hp k hkp P hP_deg
  have hcomb : (∑ t ∈ Finset.range (k + 1), c t *
      (((n.choose t : ℕ) : ZMod p) +
        ∑ j ∈ Finset.Icc (2 * p - k) (2 * p - 1),
          ((-1 : ZMod p) ^ j) * ((((n - j).choose t : ℕ) : ZMod p) * (zeroSumCount f j : ZMod p)))) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hcong_t t ht, mul_zero]
  have heval_sum : ∀ a : ℕ,
      (∑ t ∈ Finset.range (k + 1), c t * ((a.choose t : ℕ) : ZMod p)) = P.eval (a : ZMod p) := by
    intro a
    rw [hc]
    change _ = (Polynomial.evalRingHom (a : ZMod p)) (∑ t ∈ Finset.range (k + 1), C (c t) * binomPoly p t)
    rw [map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htp : t < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hkp
    change c t * ((a.choose t : ℕ) : ZMod p) = (C (c t) * binomPoly p t).eval (a : ZMod p)
    rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat hp htp a]
  have hrearr : P.eval (n : ZMod p) +
      ∑ j ∈ Finset.Icc (2 * p - k) (2 * p - 1),
        ((-1 : ZMod p) ^ j) * (P.eval ((n - j : ℕ) : ZMod p) * (zeroSumCount f j : ZMod p)) = 0 := by
    rw [← hcomb]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact (heval_sum n).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← heval_sum (n - j), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
  have hroots : ∀ j ∈ Finset.Icc (2 * p - k) (2 * p - 1), P.eval ((n - j : ℕ) : ZMod p) = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    dsimp only [P]
    rw [Polynomial.eval_prod]
    let idx := 2 * p - 1 - j
    have hidx : idx ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    refine Finset.prod_eq_zero hidx ?_
    have hnj : n - j = k + idx := by omega
    rw [hnj, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hsum0 : (∑ j ∈ Finset.Icc (2 * p - k) (2 * p - 1),
      ((-1 : ZMod p) ^ j) * (P.eval ((n - j : ℕ) : ZMod p) * (zeroSumCount f j : ZMod p))) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hroots j hj, zero_mul, mul_zero]
  rw [hsum0, add_zero] at hrearr
  have hPn_ne : P.eval (n : ZMod p) ≠ 0 := by
    dsimp only [P]
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hsub : ((n : ℕ) : ZMod p) - ((k + i : ℕ) : ZMod p) = ((2 * p - 1 - i : ℕ) : ZMod p) := by
      have hle : k + i ≤ n := by omega
      rw [← Nat.cast_sub hle]
      congr 1; omega
    rw [hsub]
    intro h0
    have hdvd : p ∣ (2 * p - 1 - i) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    obtain ⟨q, hq⟩ := hdvd
    have hlt1 : p < 2 * p - 1 - i := by omega
    have hlt2 : 2 * p - 1 - i < 2 * p := by omega
    have hq1 : 1 < q := by nlinarith
    have hq2 : q < 2 := by nlinarith
    omega
  exact hPn_ne hrearr


def dot3 {p : ℕ} (u v : Fin 3 → ZMod p) : ZMod p :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem dot3_add_right {p : ℕ} (u v w : Fin 3 → ZMod p) :
    dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply]; ring

theorem dot3_zero_right {p : ℕ} (u : Fin 3 → ZMod p) : dot3 u 0 = 0 := by
  simp [dot3]

theorem dot3_comm {p : ℕ} (u v : Fin 3 → ZMod p) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

theorem dot3_smul_right {p : ℕ} (c : ZMod p) (u v : Fin 3 → ZMod p) :
    dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

theorem dot3_multiset_sum_eq_const {p : ℕ} (ξ : Fin 3 → ZMod p) (j : ZMod p)
    (u : Multiset (Fin 3 → ZMod p)) (hu : ∀ v ∈ u, dot3 ξ v = j) :
    dot3 ξ u.sum = (u.card : ZMod p) * j := by
  induction u using Multiset.induction with
  | empty => simp [dot3]
  | cons a u ih =>
    rw [Multiset.sum_cons, dot3_add_right, hu a (Multiset.mem_cons_self a u),
      ih (fun v hv => hu v (Multiset.mem_cons_of_mem hv)), Multiset.card_cons, Nat.cast_succ]
    ring

def dropCoord {p : ℕ} (c : Fin 3) : (Fin 3 → ZMod p) →+ (Fin 2 → ZMod p) :=
  { toFun := fun v j => v (c.succAbove j)
    map_zero' := by ext j; simp
    map_add' := fun u v => by ext j; simp }

theorem dropCoord_injective_on_ker {p : ℕ} (hp : p.Prime) {ξ : Fin 3 → ZMod p}
    {c : Fin 3} (hξc : ξ c ≠ 0) {v : Fin 3 → ZMod p}
    (hdot : dot3 ξ v = 0) (hdrop : dropCoord c v = 0) : v = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hother : ∀ j : Fin 3, j ≠ c → v j = 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hdrop k
  have hvc : v c = 0 := by
    have hmul : ξ c * v c = 0 := by
      fin_cases c
      · have h1 := hother 1 (by decide)
        have h2 := hother 2 (by decide)
        simpa [dot3, h1, h2] using hdot
      · have h0 := hother 0 (by decide)
        have h2 := hother 2 (by decide)
        simpa [dot3, h0, h2] using hdot
      · have h0 := hother 0 (by decide)
        have h1 := hother 1 (by decide)
        simpa [dot3, h0, h1] using hdot
    exact (mul_eq_zero.mp hmul).resolve_left hξc
  ext j
  by_cases hj : j = c
  · subst hj; exact hvc
  · exact hother j hj

noncomputable def liftOrtho {p : ℕ} (c : Fin 3) (v : Fin 3 → ZMod p) (w : Fin 2 → ZMod p) :
    Fin 3 → ZMod p :=
  match c with
  | ⟨0, _⟩ => ![-(w 0 * v 1 + w 1 * v 2) * (v 0)⁻¹, w 0, w 1]
  | ⟨1, _⟩ => ![w 0, -(w 0 * v 0 + w 1 * v 2) * (v 1)⁻¹, w 1]
  | ⟨2, _⟩ => ![w 0, w 1, -(w 0 * v 0 + w 1 * v 1) * (v 2)⁻¹]

theorem liftOrtho_spec {p : ℕ} (hp : p.Prime) (c : Fin 3) {v : Fin 3 → ZMod p}
    (hvc : v c ≠ 0) (w : Fin 2 → ZMod p) :
    dot3 (liftOrtho c v w) v = 0 ∧ dropCoord c (liftOrtho c v w) = w := by
  have : Fact p.Prime := ⟨hp⟩
  fin_cases c
  · constructor
    · simp only [dot3, liftOrtho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h0 : v 0 ≠ 0 := hvc
      field_simp [h0]; ring
    · ext k; fin_cases k <;> simp [dropCoord, liftOrtho, Fin.succAbove]
  · constructor
    · simp only [dot3, liftOrtho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : v 1 ≠ 0 := hvc
      field_simp [h1]; ring
    · ext k; fin_cases k <;> simp [dropCoord, liftOrtho, Fin.succAbove]
  · constructor
    · simp only [dot3, liftOrtho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h2 : v 2 ≠ 0 := hvc
      field_simp [h2]; ring
    · ext k; fin_cases k <;> simp [dropCoord, liftOrtho, Fin.succAbove]

theorem card_orthogonal_nonzero {p : ℕ} [NeZero p] (hp : p.Prime) {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    ((Finset.univ.erase (0 : Fin 3 → ZMod p)).filter (fun ξ => dot3 ξ v = 0)).card = p ^ 2 - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hex : ∃ c : Fin 3, v c ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨c, hvc⟩ := hex
  have hall_card : (Finset.univ.filter (fun ξ : Fin 3 → ZMod p => dot3 ξ v = 0)).card = p ^ 2 := by
    have hcard2 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by
      simp [Fintype.card_pi, ZMod.card]
    rw [← hcard2]
    refine Finset.card_bij (fun ξ _ => dropCoord c ξ) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      have h1 : dot3 v (ξ₁ - ξ₂) = 0 := by
        rw [sub_eq_add_neg, dot3_add_right]
        have hd1 : dot3 v ξ₁ = 0 := by rw [dot3_comm]; exact (Finset.mem_filter.mp hξ₁).2
        have hd2 : dot3 v (-ξ₂) = 0 := by
          have := (Finset.mem_filter.mp hξ₂).2
          rw [dot3_comm] at this
          simp only [dot3, Pi.neg_apply, mul_neg] at this ⊢
          linear_combination -this
        rw [hd1, hd2, add_zero]
      have hdrop : dropCoord c (ξ₁ - ξ₂) = 0 := by rw [map_sub, heq, sub_self]
      exact sub_eq_zero.mp (dropCoord_injective_on_ker hp hvc h1 hdrop)
    · intro w _
      have ⟨hd, hdrop⟩ := liftOrtho_spec hp c hvc w
      exact ⟨liftOrtho c v w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hdrop⟩
  have h0_mem : (0 : Fin 3 → ZMod p) ∈ Finset.univ.filter (fun ξ : Fin 3 → ZMod p => dot3 ξ v = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩
  have herase : ((Finset.univ.erase (0 : Fin 3 → ZMod p)).filter (fun ξ => dot3 ξ v = 0)) =
      (Finset.univ.filter (fun ξ : Fin 3 → ZMod p => dot3 ξ v = 0)).erase 0 := by
    ext ξ; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  rw [herase, Finset.card_erase_of_mem h0_mem, hall_card]

theorem bsp_lemma22_lift {p l M : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (_hM : 1 ≤ M)
    (hrank2 : ∀ s : Multiset (Fin 2 → ZMod p), M ≤ s.card → HasZeroSumLe l s)
    (s : Multiset (Fin 3 → ZMod p)) (hs : (p + 1) * (M - 1) + 1 ≤ s.card) :
    HasZeroSumLe l s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  by_cases h0 : (0 : Fin 3 → ZMod p) ∈ s
  · exact ⟨{0}, Multiset.singleton_le.mpr h0, Multiset.singleton_ne_zero 0, by simp [hl], by simp⟩
  · let N := (p + 1) * (M - 1) + 1
    obtain ⟨f, hf⟩ := multiset_indexed_sub s hs
    have hf_ne : ∀ i : Fin N, f i ≠ 0 := by
      intro i hfi
      apply h0
      have hmem : f i ∈ Finset.univ.val.map f :=
        Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [hfi] at hmem
      exact Multiset.mem_of_le hf hmem
    let Ξ := (Finset.univ : Finset (Fin 3 → ZMod p)).erase 0
    have hΞ_card : Ξ.card = p ^ 3 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp [Fintype.card_pi, ZMod.card]
    have hsum : (∑ ξ ∈ Ξ, (Finset.univ.filter (fun i : Fin N => dot3 ξ (f i) = 0)).card) =
        N * (p ^ 2 - 1) := by
      have h1 : ∀ ξ ∈ Ξ, (Finset.univ.filter (fun i : Fin N => dot3 ξ (f i) = 0)).card =
          ∑ i : Fin N, if dot3 ξ (f i) = 0 then 1 else 0 := fun _ _ => by
        rw [Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ i : Fin N, (∑ ξ ∈ Ξ, if dot3 ξ (f i) = 0 then 1 else 0) = p ^ 2 - 1 := by
        intro i
        rw [← Finset.card_filter]
        exact card_orthogonal_nonzero hp (hf_ne i)
      simp [h2]
    have hex_ξ : ∃ ξ ∈ Ξ, M ≤ (Finset.univ.filter (fun i : Fin N => dot3 ξ (f i) = 0)).card := by
      by_contra hall
      push Not at hall
      have hle : (∑ ξ ∈ Ξ, (Finset.univ.filter (fun i : Fin N => dot3 ξ (f i) = 0)).card) ≤
          Ξ.card * (M - 1) := by
        calc ∑ ξ ∈ Ξ, (Finset.univ.filter (fun i : Fin N => dot3 ξ (f i) = 0)).card
            ≤ ∑ _ξ ∈ Ξ, (M - 1) := Finset.sum_le_sum fun ξ hξ => Nat.le_pred_of_lt (hall ξ hξ)
          _ = Ξ.card * (M - 1) := by simp
      rw [hsum, hΞ_card] at hle
      have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
      have hp3_pos : 1 ≤ p ^ 3 := by nlinarith
      let m1 : ℕ := M - 1
      have hle' : ((p + 1) * m1 + 1) * (p ^ 2 - 1) ≤ (p ^ 3 - 1) * m1 := hle
      have hleZ : ((((p + 1) * m1 + 1) * (p ^ 2 - 1) : ℕ) : ℤ) ≤ (((p ^ 3 - 1) * m1 : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hle'
      push_cast [Nat.cast_sub hp2_pos, Nat.cast_sub hp3_pos] at hleZ
      have hm0 : (0 : ℤ) ≤ (m1 : ℤ) := Int.natCast_nonneg m1
      have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      have hp_pos : (0 : ℤ) ≤ (p : ℤ) * ((p : ℤ) - 1) := by nlinarith
      nlinarith [mul_nonneg hm0 hp_pos]
    obtain ⟨ξ, hξ_mem, hξ_card⟩ := hex_ξ
    have hξ_ne : ξ ≠ 0 := (Finset.mem_erase.mp hξ_mem).1
    obtain ⟨c, hξc⟩ : ∃ c : Fin 3, ξ c ≠ 0 := by
      by_contra hall; push Not at hall; exact hξ_ne (funext hall)
    let Iξ : Finset (Fin N) := Finset.univ.filter (fun i => dot3 ξ (f i) = 0)
    let sξ : Multiset (Fin 3 → ZMod p) := Iξ.val.map f
    let s2 : Multiset (Fin 2 → ZMod p) := sξ.map (dropCoord c)
    have hs2_card : M ≤ s2.card := by simpa [s2, sξ] using hξ_card
    obtain ⟨t2, ht2_le, ht2_ne, ht2_card, ht2_sum⟩ := hrank2 s2 hs2_card
    obtain ⟨t, ht_le_sξ, ht_map⟩ := multiset_le_map_exists (dropCoord c) ht2_le
    have hmem_t : ∀ v ∈ t, dot3 ξ v = 0 := by
      intro v hv
      have hv' := Multiset.mem_of_le ht_le_sξ hv
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hv'
      have hi' : i ∈ Iξ := hi
      exact (Finset.mem_filter.mp hi').2
    have ht_dot : dot3 ξ t.sum = 0 := by
      rw [dot3_multiset_sum_eq_const ξ 0 t hmem_t, mul_zero]
    have ht_drop : dropCoord c t.sum = 0 := by
      rw [map_multiset_sum (dropCoord c) t, ht_map, ht2_sum]
    have ht_sum : t.sum = 0 := dropCoord_injective_on_ker hp hξc ht_dot ht_drop
    have hsξ_le : sξ ≤ s := (submultiset_of_indexed_subset hf Iξ).1
    refine ⟨t, ht_le_sξ.trans hsξ_le, ?_, ?_, ht_sum⟩
    · intro h0'; apply ht2_ne; rw [← ht_map, h0', Multiset.map_zero]
    · have : t.card = t2.card := by rw [← ht_map, Multiset.card_map]
      omega


theorem plane_counts_of_no_short_zeroSum {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {s : Multiset (Fin 3 → ZMod p)} (hno : ¬ HasZeroSumLe p s)
    {ξ : Fin 3 → ZMod p} (hξ : ξ ≠ 0) :
    (s.filter (fun v => dot3 ξ v = 0)).card ≤ 3 * p - 3 ∧
    (∀ j : ZMod p, (s.filter (fun v => dot3 ξ v = j)).card ≤ 4 * p - 3) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hξc⟩ : ∃ c : Fin 3, ξ c ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ (funext hall)
  constructor
  · by_contra hgt
    push Not at hgt
    have hs0_card : 3 * p - 2 ≤ (s.filter (fun v => dot3 ξ v = 0)).card := by omega
    obtain ⟨t2, ht2_le, ht2_ne, ht2_card, ht2_sum⟩ :=
      eta_rank2_le hp ((s.filter (fun v => dot3 ξ v = 0)).map (dropCoord c)) (by simpa using hs0_card)
    obtain ⟨t, ht_le, ht_map⟩ := multiset_le_map_exists (dropCoord c) ht2_le
    have hmem : ∀ v ∈ t, dot3 ξ v = 0 := fun v hv =>
      (Multiset.mem_filter.mp (Multiset.mem_of_le ht_le hv)).2
    have ht_dot : dot3 ξ t.sum = 0 := by
      rw [dot3_multiset_sum_eq_const ξ 0 t hmem, mul_zero]
    have ht_sum : t.sum = 0 :=
      dropCoord_injective_on_ker hp hξc ht_dot (by rw [map_multiset_sum, ht_map, ht2_sum])
    apply hno
    refine ⟨t, ht_le.trans (Multiset.filter_le _ s), ?_, ?_, ht_sum⟩
    · intro h0; apply ht2_ne; rw [← ht_map, h0, Multiset.map_zero]
    · have : t.card = t2.card := by rw [← ht_map, Multiset.card_map]
      omega
  · intro j
    by_contra hgt
    push Not at hgt
    have hsj_card : 4 * p - 2 ≤ (s.filter (fun v => dot3 ξ v = j)).card := by omega
    obtain ⟨t2, ht2_le, ht2_card, ht2_sum⟩ :=
      ronyai_s_rank2_le hp hp3 ((s.filter (fun v => dot3 ξ v = j)).map (dropCoord c)) (by simpa using hsj_card)
    obtain ⟨t, ht_le, ht_map⟩ := multiset_le_map_exists (dropCoord c) ht2_le
    have ht_card : t.card = p := by rw [← Multiset.card_map (dropCoord c) t, ht_map, ht2_card]
    have hmem : ∀ v ∈ t, dot3 ξ v = j := fun v hv =>
      (Multiset.mem_filter.mp (Multiset.mem_of_le ht_le hv)).2
    have ht_dot : dot3 ξ t.sum = 0 := by
      rw [dot3_multiset_sum_eq_const ξ j t hmem, ht_card, ZMod.natCast_self p, zero_mul]
    have ht_sum : t.sum = 0 :=
      dropCoord_injective_on_ker hp hξc ht_dot (by rw [map_multiset_sum, ht_map, ht2_sum])
    apply hno
    refine ⟨t, ht_le.trans (Multiset.filter_le _ s), ?_, by omega, ht_sum⟩
    intro h0; rw [h0] at ht_card; simp at ht_card; omega

end C53a
