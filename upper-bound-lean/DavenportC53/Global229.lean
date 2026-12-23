module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson
public import DavenportC53.FreezeSchmid
public import DavenportC53.DoubleDavenport
public import DavenportC53.HanZhang
public import DavenportC53.SmallPrimes
public import DavenportC53.Telescoping
public import DavenportC53.ReiherSq
public import DavenportC53.TwoPack
public import DavenportC53.SteinitzTwoPack
public import DavenportC53.SmallPrimeFive40
public import DavenportC53.J5MatroidReserve

@[expose] public section

open scoped BigOperators


namespace DavenportC53


theorem kDavenport_thirteen_linear_69 :
    ∀ k : ℕ, 10 ≤ k → kDavenport k (Fin 3 → ZMod 13) ≤ 13 * k + 69 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hD7 : kDavenport 7 (Fin 3 → ZMod 13) ≤ 151 := by
    have h := kDavenport_bsp_iter 13 (by omega) 5; norm_num at h; exact h
  have hs18 : sLeConstant 18 (Fin 3 → ZMod 13) ≤ 165 := by
    have h := sLeConstant_steinitz_le 13 5 (by omega) (by omega); norm_num at h; exact h
  have hD8 : kDavenport 8 (Fin 3 → ZMod 13) ≤ 169 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 13) (k := 7) (L := 18) (B := 165)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs18
    exact h.trans (by omega)
  have hs16 : sLeConstant 16 (Fin 3 → ZMod 13) ≤ 181 := by
    have h := sLeConstant_steinitz_le 13 3 (by omega) (by omega); norm_num at h; exact h
  have hD9 : kDavenport 9 (Fin 3 → ZMod 13) ≤ 185 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 13) (k := 8) (L := 16) (B := 181)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs16
    exact h.trans (by omega)
  have hs14 : sLeConstant 14 (Fin 3 → ZMod 13) ≤ 197 := by
    have h := sLeConstant_steinitz_le 13 1 (by omega) (by omega); norm_num at h; exact h
  have hD10 : kDavenport 10 (Fin 3 → ZMod 13) ≤ 199 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 13) (k := 9) (L := 14) (B := 197)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs14
    exact h.trans (by omega)
  have hη : sLeConstant 13 (Fin 3 → ZMod 13) ≤ 211 := by
    have h := sLeConstant_steinitz_le 13 0 (by omega) (by omega); norm_num at h; exact h
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 13) (k₀ := 10) (p := 13) (A := 69) (B := 211)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD10 hη (by omega)

theorem kDavenport_seventeen_linear_94 :
    ∀ k : ℕ, 11 ≤ k → kDavenport k (Fin 3 → ZMod 17) ≤ 17 * k + 94 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hD7 : kDavenport 7 (Fin 3 → ZMod 17) ≤ 199 := by
    have h := kDavenport_bsp_iter 17 (by omega) 5; norm_num at h; exact h
  have hs24 : sLeConstant 24 (Fin 3 → ZMod 17) ≤ 221 := by
    have h := sLeConstant_steinitz_le 17 7 (by omega) (by omega); norm_num at h; exact h
  have hD8 : kDavenport 8 (Fin 3 → ZMod 17) ≤ 223 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 7) (L := 24) (B := 221)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs24
    exact h.trans (by omega)
  have hs21 : sLeConstant 21 (Fin 3 → ZMod 17) ≤ 245 := by
    have h := sLeConstant_steinitz_le 17 4 (by omega) (by omega); norm_num at h; exact h
  have hD9 : kDavenport 9 (Fin 3 → ZMod 17) ≤ 244 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 8) (L := 21) (B := 245)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs21
    exact h.trans (by omega)
  have hs19 : sLeConstant 19 (Fin 3 → ZMod 17) ≤ 261 := by
    have h := sLeConstant_steinitz_le 17 2 (by omega) (by omega); norm_num at h; exact h
  have hD10 : kDavenport 10 (Fin 3 → ZMod 17) ≤ 263 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 9) (L := 19) (B := 261)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs19
    exact h.trans (by omega)
  have hs18 : sLeConstant 18 (Fin 3 → ZMod 17) ≤ 270 := by
    have h := sLeConstant_steinitz_le 17 1 (by omega) (by omega); norm_num at h; exact h
  have hD11 : kDavenport 11 (Fin 3 → ZMod 17) ≤ 281 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 10) (L := 18) (B := 270)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs18
    exact h.trans (by omega)
  have hη : sLeConstant 17 (Fin 3 → ZMod 17) ≤ 287 := by
    have h := sLeConstant_steinitz_le 17 0 (by omega) (by omega); norm_num at h; exact h
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 17) (k₀ := 11) (p := 17) (A := 94) (B := 287)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD11 hη (by omega)


private lemma dav3_universal_peel_step (r m' : ℕ) (hr : r.Prime) (hm' : 5 ≤ m') :
    (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + (355 / 54 : ℝ) * ((r : ℝ) - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases h2 : r = 2
  · subst h2
    have h := dav3_mul_le_of_linear (r := 2) (m := m') (A := 3) (kmin := 2) (by omega) (by omega)
      (by omega) kDavenport_two_linear
    have hr_cast : (dav3 (2 * m') : ℝ) ≤ 2 * (dav3 m' : ℝ) + 3 := by exact_mod_cast h
    linarith
  by_cases h3 : r = 3
  · subst h3
    have h := dav3_mul_le_of_linear (r := 3) (m := m') (A := 6) (kmin := 3) (by omega) (by omega)
      (by omega) kDavenport_three_linear
    have hr_cast : (dav3 (3 * m') : ℝ) ≤ 3 * (dav3 m' : ℝ) + 6 := by exact_mod_cast h
    linarith
  by_cases h5 : r = 5
  · subst h5
    have h := dav3_mul_le_of_linear (r := 5) (m := m') (A := 15) (kmin := 1) (by omega) (by omega)
      (by omega) kDavenport_five_linear_15
    have hr_cast : (dav3 (5 * m') : ℝ) ≤ 5 * (dav3 m' : ℝ) + 15 := by exact_mod_cast h
    linarith
  by_cases h7 : r = 7
  · subst h7
    have h := dav3_mul_le_of_linear (r := 7) (m := m') (A := 29) (kmin := 8) (by omega) (by omega)
      (by omega) kDavenport_seven_linear_29
    have hr_cast : (dav3 (7 * m') : ℝ) ≤ 7 * (dav3 m' : ℝ) + 29 := by exact_mod_cast h
    linarith
  by_cases h11 : r = 11
  · subst h11
    have h := dav3_mul_le_of_linear (r := 11) (m := m') (A := 52) (kmin := 10) (by omega) (by omega)
      (by omega) kDavenport_eleven_linear_52
    have hr_cast : (dav3 (11 * m') : ℝ) ≤ 11 * (dav3 m' : ℝ) + 52 := by exact_mod_cast h
    linarith
  by_cases h13 : r = 13
  · subst h13
    have h := dav3_mul_le_of_linear (r := 13) (m := m') (A := 69) (kmin := 10) (by omega) (by omega)
      (by omega) kDavenport_thirteen_linear_69
    have hr_cast : (dav3 (13 * m') : ℝ) ≤ 13 * (dav3 m' : ℝ) + 69 := by exact_mod_cast h
    linarith
  by_cases h17 : r = 17
  · subst h17
    have h := dav3_mul_le_of_linear (r := 17) (m := m') (A := 94) (kmin := 11) (by omega) (by omega)
      (by omega) kDavenport_seventeen_linear_94
    have hr_cast : (dav3 (17 * m') : ℝ) ≤ 17 * (dav3 m' : ℝ) + 94 := by exact_mod_cast h
    linarith
  have hr7 : 7 ≤ r := by
    have := hr.two_le
    have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
    have hne6 : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
    omega
  have h := dav3_mul_le_of_linear (r := r) (m := m') (A := (355 * r - 507) / 54) (kmin := 12)
    (by omega) (by omega) (by omega) (kDavenport_universal_phase2 r hr7)
  have hA_le : (((355 * r - 507) / 54 : ℕ) : ℝ) ≤ (355 / 54 : ℝ) * ((r : ℝ) - 1) := by
    have hnat : 54 * ((355 * r - 507) / 54) ≤ 355 * (r - 1) := by omega
    have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    have hreal : (54 : ℝ) * (((355 * r - 507) / 54 : ℕ) : ℝ) ≤ 355 * ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hr_sub] at hreal; linarith
  have hcast : (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + (((355 * r - 507) / 54 : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

private lemma normalizedDavenport_le_of_primePow_ge_23 {n p a : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (ha : 1 ≤ a) (hQ23 : 23 ≤ p ^ a) (hdvd : p ^ a ∣ n) :
    Constant53.normalizedDavenport n hn ≤ 229 / 71 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hdvd with ⟨M, rfl⟩
  have hM1 : 1 ≤ M := by
    by_contra h0; push Not at h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hn; omega
  have hss := single_stage_bound (p := p) (a := a) (M := M) ha hM1 (C := 355 / 54) (by norm_num)
    (fun r hr _ m' hm' => dav3_universal_peel_step r m' hr (by omega)) hn
  have hQ23r : (23 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hQ23
  have hdiv : (355 / 54 - 2 : ℝ) / ((p ^ a : ℕ) : ℝ) ≤ (355 / 54 - 2 : ℝ) / 23 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ23r
  linarith

def cVal53 : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 5 => 7
  | 7 => 17
  | 11 => 32
  | 13 => 45
  | 17 => 62
  | _ => 0

def peelSmallExcess : List ℕ → ℕ
  | [] => 0
  | p :: ps => p * peelSmallExcess ps + cVal53 p

private lemma dav3_peelSmallExcess (Q : ℕ) (hQ : 5 ≤ Q) (hQdav : dav3 Q = 3 * Q - 2) :
    ∀ ps : List ℕ, (∀ p ∈ ps, p ∈ [2, 3, 5, 7, 11, 13, 17]) →
      dav3 (Q * ps.prod) ≤ 3 * (Q * ps.prod) - 2 + peelSmallExcess ps := by
  intro ps
  induction ps with
  | nil => intro _; simp [peelSmallExcess, hQdav]
  | cons p ps ih =>
    intro hps
    have hp_mem : p ∈ [2, 3, 5, 7, 11, 13, 17] := hps p (by simp)
    have hps_tail : ∀ q ∈ ps, q ∈ [2, 3, 5, 7, 11, 13, 17] := fun q hq => hps q (by simp [hq])
    have ih_le := ih hps_tail
    have hprod_pos : 1 ≤ ps.prod := by
      have haux : ∀ l : List ℕ, (∀ q ∈ l, q ∈ [2, 3, 5, 7, 11, 13, 17]) → 1 ≤ l.prod := by
        intro l; induction l with
        | nil => intro _; simp
        | cons q qs ihq =>
          intro hl
          have hq := hl q (by simp)
          have hq2 : 1 ≤ q := by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hqs := ihq (fun x hx => hl x (by simp [hx]))
          simp only [List.prod_cons]; nlinarith
      exact haux ps hps_tail
    set m := Q * ps.prod
    have hm5 : 5 ≤ m := by dsimp only [m]; nlinarith
    have hmul_eq : Q * (p :: ps).prod = p * m := by simp only [List.prod_cons, m]; ring
    rw [hmul_eq, peelSmallExcess]
    have hstep : dav3 (p * m) ≤ p * dav3 m + (cVal53 p + 2 * (p - 1)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dav3_mul_le_of_linear (r := 2) (m := m) (A := 3) (kmin := 2) (by omega) (by omega) (by omega) kDavenport_two_linear
      · exact dav3_mul_le_of_linear (r := 3) (m := m) (A := 6) (kmin := 3) (by omega) (by omega) (by omega) kDavenport_three_linear
      · exact dav3_mul_le_of_linear (r := 5) (m := m) (A := 15) (kmin := 1) (by omega) (by omega) (by omega) kDavenport_five_linear_15
      · exact dav3_mul_le_of_linear (r := 7) (m := m) (A := 29) (kmin := 8) (by omega) (by omega) (by omega) kDavenport_seven_linear_29
      · exact dav3_mul_le_of_linear (r := 11) (m := m) (A := 52) (kmin := 10) (by omega) (by omega) (by omega) kDavenport_eleven_linear_52
      · exact dav3_mul_le_of_linear (r := 13) (m := m) (A := 69) (kmin := 10) (by omega) (by omega) (by omega) kDavenport_thirteen_linear_69
      · exact dav3_mul_le_of_linear (r := 17) (m := m) (A := 94) (kmin := 11) (by omega) (by omega) (by omega) kDavenport_seventeen_linear_94
    have hp2 : 2 ≤ p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h1 : p * dav3 m ≤ p * (3 * m - 2 + peelSmallExcess ps) := Nat.mul_le_mul_left p ih_le
    have h2 : p * (3 * m - 2 + peelSmallExcess ps) + (cVal53 p + 2 * (p - 1)) =
        3 * (p * m) - 2 + (p * peelSmallExcess ps + cVal53 p) := by
      zify [show 2 ≤ 3 * m by omega, show 2 ≤ 3 * (p * m) by nlinarith, show 1 ≤ p by omega]; ring
    omega

def smallRemList (a b c5 c7 c11 c13 c17 : ℕ) : List ℕ :=
  List.replicate c17 17 ++ List.replicate c13 13 ++ List.replicate c11 11 ++ List.replicate c7 7 ++
  List.replicate c5 5 ++ List.replicate b 3 ++ List.replicate a 2

def checkAll945Divisors : Bool :=
  (List.range 5).all fun a =>
    (List.range 3).all fun b =>
      ([0, 1]).all fun c5 =>
        ([0, 1]).all fun c7 =>
          ([0, 1]).all fun c11 =>
            ([0, 1]).all fun c13 =>
              ([0, 1]).all fun c17 =>
                ([0, 1]).all fun c19 =>
                  let (Q, ps) :=
                    if c19 == 1 then (19, smallRemList a b c5 c7 c11 c13 c17)
                    else if c17 == 1 then (17, smallRemList a b c5 c7 c11 c13 0)
                    else if c13 == 1 then (13, smallRemList a b c5 c7 c11 0 0)
                    else if c11 == 1 then (11, smallRemList a b c5 c7 0 0 0)
                    else if c7 == 1 then (7, smallRemList a b c5 0 0 0 0)
                    else if c5 == 1 then (5, smallRemList a b 0 0 0 0 0)
                    else (1, [])
                  if Q == 1 then true
                  else
                    let n := Q * ps.prod
                    let e := peelSmallExcess ps
                    71 * (3 * n - 3 + e) ≤ 229 * (n - 1)

theorem checkAll945Divisors_ok : checkAll945Divisors = true := by decide

private lemma dav3_two_pow_mul_three_pow (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 2) (hge2 : 2 ≤ 2 ^ a * 3 ^ b) :
    Constant53.normalizedDavenport (2 ^ a * 3 ^ b) hge2 ≤ 229 / 71 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpeel2 : ∀ (k m : ℕ), 2 ≤ m → dav3 m = 3 * m - 2 →
      dav3 (2 ^ k * m) ≤ 3 * (2 ^ k * m) - 2 + (2 ^ k - 1) := by
    intro k; induction k with
    | zero => intro m _ hm; simpa using hm.le
    | succ k ih =>
      intro m hm2 hmd
      have hm1 := ih m hm2 hmd
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have hkm : 2 ≤ 2 ^ k * m := by nlinarith
      have hstep := dav3_mul_le_of_linear (r := 2) (m := 2 ^ k * m) (A := 3) (kmin := 2)
        (by omega) (by omega) (by omega) kDavenport_two_linear
      have heq : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1 : 2 * dav3 (2 ^ k * m) ≤ 2 * (3 * (2 ^ k * m) - 2 + (2 ^ k - 1)) := Nat.mul_le_mul_left 2 hm1
      rw [heq, hpow]; omega
  have hpeel3 : ∀ (k m : ℕ), 2 ≤ m → dav3 m = 3 * m - 2 →
      dav3 (3 ^ k * m) ≤ 3 * (3 ^ k * m) - 2 + (3 ^ k - 1) := by
    intro k; induction k with
    | zero => intro m _ hm; simpa using hm.le
    | succ k ih =>
      intro m hm2 hmd
      have hm1 := ih m hm2 hmd
      have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
      have hkm : 2 ≤ 3 ^ k * m := by nlinarith
      have hstep := dav3_mul_le_of_linear (r := 3) (m := 3 ^ k * m) (A := 6) (kmin := 3)
        (by omega) (by omega) (by omega) kDavenport_three_linear
      have heq : 3 ^ (k + 1) * m = 3 * (3 ^ k * m) := by ring
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      have h1 : 3 * dav3 (3 ^ k * m) ≤ 3 * (3 * (3 ^ k * m) - 2 + (3 ^ k - 1)) := Nat.mul_le_mul_left 3 hm1
      rw [heq, hpow]; omega
  have hD : 71 * (dav3 (2 ^ a * 3 ^ b) - 1) ≤ 229 * (2 ^ a * 3 ^ b - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; rw [pow_zero, one_mul, dav3_eq_prime_pow 3 b]
      have : 2 ≤ 3 ^ b := by simpa using hge2
      omega
    by_cases hb0 : b = 0
    · subst hb0; rw [pow_zero, mul_one, dav3_eq_prime_pow 2 a]
      have : 2 ≤ 2 ^ a := by simpa using hge2
      omega
    have h2a2 : 2 ≤ 2 ^ a := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have h3b2 : 2 ≤ 3 ^ b := calc 2 ≤ 3 := by omega
      _ = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases hle : 2 ^ a ≤ 3 ^ b
    · have h1 := hpeel2 a (3 ^ b) h3b2 (dav3_eq_prime_pow 3 b)
      have h71 : 71 * (3 * (2 ^ a * 3 ^ b) - 2 + (2 ^ a - 1) - 1) ≤ 229 * (2 ^ a * 3 ^ b - 1) := by
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        interval_cases a <;> interval_cases b <;> norm_num at hle <;> norm_num
      omega
    · have h1 := hpeel3 b (2 ^ a) h2a2 (dav3_eq_prime_pow 2 a)
      rw [mul_comm (3 ^ b) (2 ^ a)] at h1
      have h71 : 71 * (3 * (2 ^ a * 3 ^ b) - 2 + (3 ^ b - 1) - 1) ≤ 229 * (2 ^ a * 3 ^ b - 1) := by
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        interval_cases a <;> interval_cases b <;> norm_num at hle <;> norm_num
      omega
  unfold Constant53.normalizedDavenport
  have : NeZero (2 ^ a * 3 ^ b) := ⟨by omega⟩
  rw [← dav3_eq (2 ^ a * 3 ^ b)]
  have hn1 : (0 : ℝ) < ((2 ^ a * 3 ^ b : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 ^ a * 3 ^ b : ℕ) : ℝ) := by exact_mod_cast hge2
    linarith
  rw [div_le_iff₀ hn1]
  have hd_ge1 : 1 ≤ dav3 (2 ^ a * 3 ^ b) := (by omega : 1 ≤ 3 * (2 ^ a * 3 ^ b) - 2).trans (dav3_ge (by omega))
  have hreal : (71 : ℝ) * ((dav3 (2 ^ a * 3 ^ b) - 1 : ℕ) : ℝ) ≤
      (229 : ℝ) * ((2 ^ a * 3 ^ b - 1 : ℕ) : ℝ) := by exact_mod_cast hD
  rw [Nat.cast_sub hd_ge1, Nat.cast_sub (by omega : 1 ≤ 2 ^ a * 3 ^ b)] at hreal
  push_cast at hreal ⊢; linarith

private lemma factor_or_primePow_ge_23 (n : ℕ) (hn : 2 ≤ n) :
    (∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ 23 ≤ p ^ a ∧ p ^ a ∣ n) ∨
    (∃ a b c5 c7 c11 c13 c17 c19 : ℕ,
      a ≤ 4 ∧ b ≤ 2 ∧ c5 ≤ 1 ∧ c7 ≤ 1 ∧ c11 ≤ 1 ∧ c13 ≤ 1 ∧ c17 ≤ 1 ∧ c19 ≤ 1 ∧
      n = 2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17 * 19 ^ c19) := by
  by_cases hex : ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ 23 ≤ p ^ a ∧ p ^ a ∣ n
  · exact Or.inl hex
  right
  push Not at hex
  have hn0 : n ≠ 0 := by omega
  let a := n.factorization 2
  let b := n.factorization 3
  let c5 := n.factorization 5
  let c7 := n.factorization 7
  let c11 := n.factorization 11
  let c13 := n.factorization 13
  let c17 := n.factorization 17
  let c19 := n.factorization 19
  have hpp_lt : ∀ p : ℕ, p.Prime → p ^ n.factorization p < 23 := by
    intro p hp
    by_cases h0 : n.factorization p = 0
    · simp [h0]
    · by_contra hge; push Not at hge
      exact hex p (n.factorization p) hp (by omega) hge (Nat.ordProj_dvd n p)
  have ha : a ≤ 4 := by
    have h := hpp_lt 2 Nat.prime_two
    by_contra hgt; push Not at hgt
    change 2 ^ a < 23 at h
    have : 32 ≤ 2 ^ a := calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb : b ≤ 2 := by
    have h := hpp_lt 3 Nat.prime_three
    by_contra hgt; push Not at hgt
    change 3 ^ b < 23 at h
    have : 27 ≤ 3 ^ b := calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc5 : c5 ≤ 1 := by
    have h := hpp_lt 5 Nat.prime_five
    by_contra hgt; push Not at hgt
    change 5 ^ c5 < 23 at h
    have : 25 ≤ 5 ^ c5 := calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ c5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc7 : c7 ≤ 1 := by
    have h := hpp_lt 7 (by decide)
    by_contra hgt; push Not at hgt
    change 7 ^ c7 < 23 at h
    have : 49 ≤ 7 ^ c7 := calc 49 = 7 ^ 2 := by norm_num
      _ ≤ 7 ^ c7 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc11 : c11 ≤ 1 := by
    have h := hpp_lt 11 (by decide)
    by_contra hgt; push Not at hgt
    change 11 ^ c11 < 23 at h
    have : 121 ≤ 11 ^ c11 := calc 121 = 11 ^ 2 := by norm_num
      _ ≤ 11 ^ c11 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc13 : c13 ≤ 1 := by
    have h := hpp_lt 13 (by decide)
    by_contra hgt; push Not at hgt
    change 13 ^ c13 < 23 at h
    have : 169 ≤ 13 ^ c13 := calc 169 = 13 ^ 2 := by norm_num
      _ ≤ 13 ^ c13 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc17 : c17 ≤ 1 := by
    have h := hpp_lt 17 (by decide)
    by_contra hgt; push Not at hgt
    change 17 ^ c17 < 23 at h
    have : 289 ≤ 17 ^ c17 := calc 289 = 17 ^ 2 := by norm_num
      _ ≤ 17 ^ c17 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc19 : c19 ≤ 1 := by
    have h := hpp_lt 19 (by decide)
    by_contra hgt; push Not at hgt
    change 19 ^ c19 < 23 at h
    have : 361 ≤ 19 ^ c19 := calc 361 = 19 ^ 2 := by norm_num
      _ ≤ 19 ^ c19 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsupp : n.factorization.support ⊆ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_lt23 : p < 23 := by
      by_contra hge; push Not at hge
      exact hex p 1 hp_prime le_rfl (by simpa using hge) (by simpa using hp_dvd)
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      have h2 := hp_prime.two_le
      interval_cases p <;> first | decide | (exfalso; exact absurd hp_prime (by norm_num))
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨a, b, c5, c7, c11, c13, c17, c19, ha, hb, hc5, hc7, hc11, hc13, hc17, hc19, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _)] at hprod
  rw [← hprod]
  simp [Finset.prod_insert, a, b, c5, c7, c11, c13, c17, c19, mul_assoc]

theorem normalizedDavenport_le_229_div_71 (n : ℕ) (hn : 2 ≤ n) :
    Constant53.normalizedDavenport n hn ≤ 229 / 71 := by
  rcases factor_or_primePow_ge_23 n hn with
    ⟨p, a, hp, ha, hQ23, hdvd⟩ |
    ⟨a, b, c5, c7, c11, c13, c17, c19, ha, hb, hc5, hc7, hc11, hc13, hc17, hc19, rfl⟩
  · exact normalizedDavenport_le_of_primePow_ge_23 hn hp ha hQ23 hdvd
  · by_cases hsmall : c5 = 0 ∧ c7 = 0 ∧ c11 = 0 ∧ c13 = 0 ∧ c17 = 0 ∧ c19 = 0
    · rcases hsmall with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hEq : 2 ^ a * 3 ^ b * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 * 17 ^ 0 * 19 ^ 0 = 2 ^ a * 3 ^ b := by ring
      simpa [hEq] using dav3_two_pow_mul_three_pow a b ha hb (by omega)
    · have hchk := checkAll945Divisors_ok
      unfold checkAll945Divisors at hchk
      simp only [List.all_eq_true, List.mem_range] at hchk
      have hc_mem : ∀ c : ℕ, c ≤ 1 → c ∈ ([0, 1] : List ℕ) := fun c hc => by
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> simp
      have hrow := hchk a (by omega) b (by omega) c5 (hc_mem c5 hc5) c7 (hc_mem c7 hc7)
        c11 (hc_mem c11 hc11) c13 (hc_mem c13 hc13) c17 (hc_mem c17 hc17) c19 (hc_mem c19 hc19)
      have hrem_prod : ∀ a' b' d5 d7 d11 d13 d17 : ℕ,
          (smallRemList a' b' d5 d7 d11 d13 d17).prod =
            2 ^ a' * 3 ^ b' * 5 ^ d5 * 7 ^ d7 * 11 ^ d11 * 13 ^ d13 * 17 ^ d17 := fun a' b' d5 d7 d11 d13 d17 => by
        simp [smallRemList, List.prod_append, List.prod_replicate]; ring
      have hrem_mem : ∀ a' b' d5 d7 d11 d13 d17 : ℕ,
          ∀ p ∈ smallRemList a' b' d5 d7 d11 d13 d17, p ∈ [2, 3, 5, 7, 11, 13, 17] :=
        fun a' b' d5 d7 d11 d13 d17 p hp => by
          simp only [smallRemList, List.mem_append, List.mem_replicate] at hp
          rcases hp with ((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp
      have finish_Q : ∀ (Q : ℕ) (ps : List ℕ), 5 ≤ Q → dav3 Q = 3 * Q - 2 →
          (∀ p ∈ ps, p ∈ [2, 3, 5, 7, 11, 13, 17]) →
          Q * ps.prod = 2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17 * 19 ^ c19 →
          71 * (3 * (Q * ps.prod) - 3 + peelSmallExcess ps) ≤ 229 * (Q * ps.prod - 1) →
          Constant53.normalizedDavenport
            (2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17 * 19 ^ c19) hn ≤ 229 / 71 := by
        intro Q ps hQ5 hQdav hps hneq h71
        set m := 2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17 * 19 ^ c19
        have hD := dav3_peelSmallExcess Q hQ5 hQdav ps hps
        rw [hneq] at hD h71
        have hD71 : 71 * (dav3 m - 1) ≤ 229 * (m - 1) := by omega
        unfold Constant53.normalizedDavenport
        have : NeZero m := ⟨by omega⟩
        rw [← dav3_eq m]
        have hn1 : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
          linarith
        rw [div_le_iff₀ hn1]
        have hd1 : 1 ≤ dav3 m := (by omega : 1 ≤ 3 * m - 2).trans (dav3_ge (by omega))
        have hreal : (71 : ℝ) * ((dav3 m - 1 : ℕ) : ℝ) ≤ (229 : ℝ) * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast hD71
        rw [Nat.cast_sub hd1, Nat.cast_sub (by omega : 1 ≤ m)] at hreal
        push_cast at hreal; linarith
      have hQ19_dav : dav3 19 = 3 * 19 - 2 := by
        have : Fact (Nat.Prime 19) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 19 1
      have hQ17_dav : dav3 17 = 3 * 17 - 2 := by
        have : Fact (Nat.Prime 17) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 17 1
      have hQ13_dav : dav3 13 = 3 * 13 - 2 := by
        have : Fact (Nat.Prime 13) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 13 1
      have hQ11_dav : dav3 11 = 3 * 11 - 2 := by
        have : Fact (Nat.Prime 11) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 11 1
      have hQ7_dav : dav3 7 = 3 * 7 - 2 := by
        have : Fact (Nat.Prime 7) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 7 1
      have hQ5_dav : dav3 5 = 3 * 5 - 2 := by
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        simpa using dav3_eq_prime_pow 5 1
      by_cases h19 : c19 = 1
      · subst h19; simp only [beq_self_eq_true, ↓reduceIte, show (19 == 1) = false by decide,
          Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 19 (smallRemList a b c5 c7 c11 c13 c17) (by omega) hQ19_dav
          (hrem_mem _ _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h19_0 : c19 = 0 := by omega
      subst h19_0
      by_cases h17 : c17 = 1
      · subst h17; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (17 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 17 (smallRemList a b c5 c7 c11 c13 0) (by omega) hQ17_dav
          (hrem_mem _ _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h17_0 : c17 = 0 := by omega
      subst h17_0
      by_cases h13 : c13 = 1
      · subst h13; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (13 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 13 (smallRemList a b c5 c7 c11 0 0) (by omega) hQ13_dav
          (hrem_mem _ _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h13_0 : c13 = 0 := by omega
      subst h13_0
      by_cases h11 : c11 = 1
      · subst h11; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (11 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 11 (smallRemList a b c5 c7 0 0 0) (by omega) hQ11_dav
          (hrem_mem _ _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h11_0 : c11 = 0 := by omega
      subst h11_0
      by_cases h7 : c7 = 1
      · subst h7; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (7 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 7 (smallRemList a b c5 0 0 0 0) (by omega) hQ7_dav
          (hrem_mem _ _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h7_0 : c7 = 0 := by omega
      subst h7_0
      have h5 : c5 = 1 := by omega
      subst h5; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
        show (5 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
      exact finish_Q 5 (smallRemList a b 0 0 0 0 0) (by omega) hQ5_dav
        (hrem_mem _ _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow

theorem C53_ge_three : (3 : ℝ) ≤ Constant53.C53 := by
  have hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = Constant53.normalizedDavenport n hn} := by
    refine ⟨229 / 71, ?_⟩
    rintro r ⟨n, hn, rfl⟩
    exact normalizedDavenport_le_229_div_71 n hn
  have hmem : Constant53.normalizedDavenport 2 le_rfl ∈
      {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = Constant53.normalizedDavenport n hn} :=
    ⟨2, le_rfl, rfl⟩
  have h2 : (3 : ℝ) ≤ Constant53.normalizedDavenport 2 le_rfl := by
    unfold Constant53.normalizedDavenport
    have hge := davenportConstant_ge_three_mul_sub_two 2
    have hge_r : (4 : ℝ) ≤ (Constant53.davenportConstant (Fin 3 → ZMod 2) : ℝ) := by exact_mod_cast hge
    norm_num; linarith
  exact h2.trans (le_csSup hbdd hmem)

theorem C53_le_229_div_71 : Constant53.C53 ≤ 229 / 71 := by
  unfold Constant53.C53
  apply csSup_le
  · exact ⟨Constant53.normalizedDavenport 2 le_rfl, 2, le_rfl, rfl⟩
  · rintro r ⟨n, hn, rfl⟩
    exact normalizedDavenport_le_229_div_71 n hn

theorem C53_lt_461_div_142 : Constant53.C53 < 461 / 142 :=
  lt_of_le_of_lt C53_le_229_div_71 (by norm_num)

theorem C53_le_four : Constant53.C53 ≤ 4 :=
  C53_le_229_div_71.trans (by norm_num)

end DavenportC53
