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
public import DavenportC53.ReiherSq
public import DavenportC53.SmallPrimes

@[expose] public section

open scoped BigOperators


namespace DavenportC53

section PureNatCertFive

def ch2_5 (n : ℕ) : ℕ := n * (n - 1) / 2
def ch3_5 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) / 6
def ch4_5 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) / 24
def ch5_5 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120
def ch6_5 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720

private lemma ch2_5_eq (n : ℕ) (hn : n ≤ 16) : ch2_5 n = n.choose 2 := by interval_cases n <;> decide
private lemma ch3_5_eq (n : ℕ) (hn : n ≤ 16) : ch3_5 n = n.choose 3 := by interval_cases n <;> decide
private lemma ch4_5_eq (n : ℕ) (hn : n ≤ 16) : ch4_5 n = n.choose 4 := by interval_cases n <;> decide
private lemma ch5_5_eq (n : ℕ) (hn : n ≤ 16) : ch5_5 n = n.choose 5 := by interval_cases n <;> decide
private lemma ch6_5_eq (n : ℕ) (hn : n ≤ 16) : ch6_5 n = n.choose 6 := by interval_cases n <;> decide

def z1Form5 (n0 _n1 _n2 _n3 _n4 : ℕ) : ℕ := n0

def z2Form5 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  ch2_5 n0 + n1 * n4 + n2 * n3

def z3Form5 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  ch3_5 n0 + n0 * n1 * n4 + n0 * n2 * n3 +
  ch2_5 n1 * n3 + n1 * ch2_5 n2 + n2 * ch2_5 n4 + ch2_5 n3 * n4

def z4Form5 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  ch4_5 n0 + ch2_5 n0 * n1 * n4 + ch2_5 n0 * n2 * n3 +
  n0 * ch2_5 n1 * n3 + n0 * n1 * ch2_5 n2 + n0 * n2 * ch2_5 n4 + n0 * ch2_5 n3 * n4 +
  ch3_5 n1 * n2 + ch2_5 n1 * ch2_5 n4 + n1 * n2 * n3 * n4 + n1 * ch3_5 n3 +
  ch3_5 n2 * n4 + ch2_5 n2 * ch2_5 n3 + n3 * ch3_5 n4

def z5Form5 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  ch5_5 n0 + ch5_5 n1 + ch5_5 n2 + ch5_5 n3 + ch5_5 n4 +
  ch3_5 n0 * (n1 * n4 + n2 * n3) +
  ch2_5 n0 * (ch2_5 n1 * n3 + n1 * ch2_5 n2 + n2 * ch2_5 n4 + ch2_5 n3 * n4) +
  n0 * (ch3_5 n1 * n2 + ch2_5 n1 * ch2_5 n4 + n1 * n2 * n3 * n4 + n1 * ch3_5 n3 +
        ch3_5 n2 * n4 + ch2_5 n2 * ch2_5 n3 + n3 * ch3_5 n4) +
  ch3_5 n1 * n3 * n4 + ch2_5 n1 * n2 * ch2_5 n3 + ch2_5 n1 * ch2_5 n2 * n4 +
  n1 * ch3_5 n2 * n3 + n1 * n2 * ch3_5 n4 + n1 * ch2_5 n3 * ch2_5 n4 +
  ch2_5 n2 * n3 * ch2_5 n4 + n2 * ch3_5 n3 * n4

def z6Form5 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  ch4_5 n3 * ch2_5 n4 + n2 * ch2_5 n3 * ch3_5 n4 + ch2_5 n2 * ch4_5 n4 +
  ch3_5 n2 * ch3_5 n3 + ch4_5 n2 * n3 * n4 + n1 * n3 * ch4_5 n4 +
  n1 * n2 * ch4_5 n3 + n1 * ch2_5 n2 * ch2_5 n3 * n4 + n1 * ch3_5 n2 * ch2_5 n4 +
  ch2_5 n1 * ch3_5 n3 * n4 + ch2_5 n1 * n2 * n3 * ch2_5 n4 + ch2_5 n1 * ch4_5 n2 +
  ch3_5 n1 * ch3_5 n4 + ch3_5 n1 * ch2_5 n2 * n3 + ch4_5 n1 * ch2_5 n3 +
  ch4_5 n1 * n2 * n4 + n0 * ch5_5 n4 + n0 * ch5_5 n3 +
  n0 * n2 * ch3_5 n3 * n4 + n0 * ch2_5 n2 * n3 * ch2_5 n4 + n0 * ch5_5 n2 +
  n0 * n1 * ch2_5 n3 * ch2_5 n4 + n0 * n1 * n2 * ch3_5 n4 + n0 * n1 * ch3_5 n2 * n3 +
  n0 * ch2_5 n1 * n2 * ch2_5 n3 + n0 * ch2_5 n1 * ch2_5 n2 * n4 + n0 * ch3_5 n1 * n3 * n4 +
  n0 * ch5_5 n1 + ch2_5 n0 * n3 * ch3_5 n4 + ch2_5 n0 * ch2_5 n2 * ch2_5 n3 +
  ch2_5 n0 * ch3_5 n2 * n4 + ch2_5 n0 * n1 * ch3_5 n3 + ch2_5 n0 * n1 * n2 * n3 * n4 +
  ch2_5 n0 * ch2_5 n1 * ch2_5 n4 + ch2_5 n0 * ch3_5 n1 * n2 + ch3_5 n0 * ch2_5 n3 * n4 +
  ch3_5 n0 * n2 * ch2_5 n4 + ch3_5 n0 * n1 * ch2_5 n2 + ch3_5 n0 * ch2_5 n1 * n3 +
  ch4_5 n0 * n2 * n3 + ch4_5 n0 * n1 * n4 + ch6_5 n0

def p5Score45 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  1000 * z1Form5 n0 n1 n2 n3 n4 +
  86 * z2Form5 n0 n1 n2 n3 n4 +
  16 * z3Form5 n0 n1 n2 n3 n4 +
  4 * z4Form5 n0 n1 n2 n3 n4 +
  z5Form5 n0 n1 n2 n3 n4 +
  97 * (n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3 + n4 * n4)

def p5Score40 (n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  5000 * z1Form5 n0 n1 n2 n3 n4 +
  410 * z2Form5 n0 n1 n2 n3 n4 +
  48 * z3Form5 n0 n1 n2 n3 n4 +
  17 * z4Form5 n0 n1 n2 n3 n4 +
  4 * z5Form5 n0 n1 n2 n3 n4 +
  z6Form5 n0 n1 n2 n3 n4 +
  401 * (n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3 + n4 * n4)

private lemma p5Score45_rot2 (n0 n1 n2 n3 n4 : ℕ) :
    p5Score45 n0 n1 n2 n3 n4 = p5Score45 n0 n2 n4 n1 n3 := by
  unfold p5Score45 z1Form5 z2Form5 z3Form5 z4Form5 z5Form5; ring

private lemma p5Score40_rot2 (n0 n1 n2 n3 n4 : ℕ) :
    p5Score40 n0 n1 n2 n3 n4 = p5Score40 n0 n2 n4 n1 n3 := by
  unfold p5Score40 z1Form5 z2Form5 z3Form5 z4Form5 z5Form5 z6Form5; ring

def allNatLe5 (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | k + 1 => if p (k + 1) then allNatLe5 p k else false

private lemma allNatLe5_sound {p : ℕ → Bool} : ∀ {hi : ℕ}, allNatLe5 p hi = true →
    ∀ k, k ≤ hi → p k = true
  | 0, h, k, hk => by
    have : k = 0 := by omega
    subst this; exact h
  | hi + 1, h, k, hk => by
    unfold allNatLe5 at h
    cases hp : p (hi + 1) with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ↓reduceIte] at h
      by_cases htop : k = hi + 1
      · subst htop; exact hp
      · exact allNatLe5_sound h k (by omega)

def allNatRange5 (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => p lo
  | len + 1 => if p (lo + len + 1) then allNatRange5 p lo len else false

private lemma allNatRange5_sound {p : ℕ → Bool} {lo : ℕ} :
    ∀ {len : ℕ}, allNatRange5 p lo len = true → ∀ k, lo ≤ k → k ≤ lo + len → p k = true
  | 0, h, k, hlo, hhi => by
    have : k = lo := by omega
    subst this; exact h
  | len + 1, h, k, hlo, hhi => by
    unfold allNatRange5 at h
    cases hp : p (lo + len + 1) with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ↓reduceIte] at h
      by_cases htop : k = lo + len + 1
      · subst htop; exact hp
      · exact allNatRange5_sound h k hlo (by omega)


def checkP5Tuple45 (n0 n1 n2 n3 : ℕ) : Bool :=
  let s := n0 + n1 + n2 + n3
  if s ≤ 45 then
    let n4 := 45 - s
    if n1 ≤ n4 && n4 ≤ 16 then decide (472887 ≤ p5Score45 n0 n1 n2 n3 n4)
    else true
  else true

def checkP5Slice45 (n0 n1 : ℕ) : Bool :=
  let rem0 := 45 - n0
  if 4 * n1 ≤ rem0 && rem0 - n1 ≤ 48 then
    allNatRange5 (fun n2 =>
      let rem2 := rem0 - n1 - n2
      if rem2 ≤ 32 then
        allNatRange5 (fun n3 => checkP5Tuple45 n0 n1 n2 n3) n1 (16 - n1)
      else true) n1 (16 - n1)
  else true

def checkP5N0_45 (n0 : ℕ) : Bool :=
  allNatLe5 (fun n1 => checkP5Slice45 n0 n1) 11

private lemma chk45_0 : checkP5N0_45 0 = true := by rfl
private lemma chk45_1 : checkP5N0_45 1 = true := by rfl
private lemma chk45_2 : checkP5N0_45 2 = true := by rfl
private lemma chk45_3 : checkP5N0_45 3 = true := by rfl
private lemma chk45_4 : checkP5N0_45 4 = true := by rfl
private lemma chk45_5 : checkP5N0_45 5 = true := by rfl
private lemma chk45_6 : checkP5N0_45 6 = true := by rfl
private lemma chk45_7 : checkP5N0_45 7 = true := by rfl
private lemma chk45_8 : checkP5N0_45 8 = true := by rfl
private lemma chk45_9 : checkP5N0_45 9 = true := by rfl
private lemma chk45_10 : checkP5N0_45 10 = true := by rfl
private lemma chk45_11 : checkP5N0_45 11 = true := by rfl
private lemma chk45_12 : checkP5N0_45 12 = true := by rfl

private lemma chk45_all (n0 : ℕ) (h0 : n0 ≤ 12) : checkP5N0_45 n0 = true := by
  interval_cases n0
  · exact chk45_0
  · exact chk45_1
  · exact chk45_2
  · exact chk45_3
  · exact chk45_4
  · exact chk45_5
  · exact chk45_6
  · exact chk45_7
  · exact chk45_8
  · exact chk45_9
  · exact chk45_10
  · exact chk45_11
  · exact chk45_12

private theorem p5Score45_ge {n0 n1 n2 n3 n4 : ℕ}
    (hsum : n0 + n1 + n2 + n3 + n4 = 45)
    (h0 : n0 ≤ 12) (h1 : n1 ≤ 16) (h2 : n2 ≤ 16) (h3 : n3 ≤ 16) (h4 : n4 ≤ 16) :
    472887 ≤ p5Score45 n0 n1 n2 n3 n4 := by
  have hcanon : ∀ a b c d : ℕ, n0 + a + b + c + d = 45 →
      a ≤ 16 → b ≤ 16 → c ≤ 16 → d ≤ 16 →
      a ≤ b → a ≤ c → a ≤ d →
      472887 ≤ p5Score45 n0 a b c d := by
    intro a b c d hs ha hb hc hd hab hac had
    have ha11 : a ≤ 11 := by omega
    have hchk1 := allNatLe5_sound (chk45_all n0 h0) a ha11
    unfold checkP5Slice45 at hchk1
    have hcond1 : 4 * a ≤ 45 - n0 ∧ 45 - n0 - a ≤ 48 := by omega
    simp only [hcond1.1, hcond1.2, decide_true, Bool.and_self, ↓reduceIte] at hchk1
    have hchk2 := allNatRange5_sound hchk1 b hab (by omega)
    have hcond2 : 45 - n0 - a - b ≤ 32 := by omega
    simp only [hcond2, ↓reduceIte] at hchk2
    have hchk3 := allNatRange5_sound hchk2 c hac (by omega)
    have hs45 : n0 + a + b + c ≤ 45 := by omega
    have hd_eq : 45 - (n0 + a + b + c) = d := by omega
    unfold checkP5Tuple45 at hchk3
    simp only [hs45, ↓reduceIte, hd_eq, had, hd, decide_true, Bool.and_self] at hchk3
    exact of_decide_eq_true hchk3
  by_cases hm1 : n1 ≤ n2 ∧ n1 ≤ n3 ∧ n1 ≤ n4
  · exact hcanon n1 n2 n3 n4 hsum h1 h2 h3 h4 hm1.1 hm1.2.1 hm1.2.2
  · by_cases hm2 : n2 ≤ n1 ∧ n2 ≤ n3 ∧ n2 ≤ n4
    · rw [p5Score45_rot2 n0 n1 n2 n3 n4]
      exact hcanon n2 n4 n1 n3 (by omega) h2 h4 h1 h3 hm2.2.2 hm2.1 hm2.2.1
    · by_cases hm4 : n4 ≤ n1 ∧ n4 ≤ n2 ∧ n4 ≤ n3
      · rw [p5Score45_rot2 n0 n1 n2 n3 n4, p5Score45_rot2 n0 n2 n4 n1 n3]
        exact hcanon n4 n3 n2 n1 (by omega) h4 h3 h2 h1 hm4.2.2 hm4.2.1 hm4.1
      · have hm3 : n3 ≤ n1 ∧ n3 ≤ n2 ∧ n3 ≤ n4 := by omega
        rw [p5Score45_rot2 n0 n1 n2 n3 n4, p5Score45_rot2 n0 n2 n4 n1 n3, p5Score45_rot2 n0 n4 n3 n2 n1]
        exact hcanon n3 n1 n4 n2 (by omega) h3 h1 h4 h2 hm3.1 hm3.2.2 hm3.2.1


def checkP5Tuple40 (n0 n1 n2 n3 : ℕ) : Bool :=
  let s := n0 + n1 + n2 + n3
  if s ≤ 40 then
    let n4 := 40 - s
    if n1 ≤ n4 && n4 ≤ 16 then decide (1924242 ≤ p5Score40 n0 n1 n2 n3 n4)
    else true
  else true

def checkP5Slice40 (n0 n1 : ℕ) : Bool :=
  let rem0 := 40 - n0
  if 4 * n1 ≤ rem0 && rem0 - n1 ≤ 48 then
    allNatRange5 (fun n2 =>
      let rem2 := rem0 - n1 - n2
      if rem2 ≤ 32 then
        allNatRange5 (fun n3 => checkP5Tuple40 n0 n1 n2 n3) n1 (16 - n1)
      else true) n1 (16 - n1)
  else true

def checkP5N0_40 (n0 : ℕ) : Bool :=
  allNatLe5 (fun n1 => checkP5Slice40 n0 n1) 10

private lemma chk40_0 : checkP5N0_40 0 = true := by rfl
private lemma chk40_1 : checkP5N0_40 1 = true := by rfl
private lemma chk40_2 : checkP5N0_40 2 = true := by rfl
private lemma chk40_3 : checkP5N0_40 3 = true := by rfl
private lemma chk40_4 : checkP5N0_40 4 = true := by rfl
private lemma chk40_5 : checkP5N0_40 5 = true := by rfl
private lemma chk40_6 : checkP5N0_40 6 = true := by rfl
private lemma chk40_7 : checkP5N0_40 7 = true := by rfl
private lemma chk40_8 : checkP5N0_40 8 = true := by rfl
private lemma chk40_9 : checkP5N0_40 9 = true := by rfl
private lemma chk40_10 : checkP5N0_40 10 = true := by rfl
private lemma chk40_11 : checkP5N0_40 11 = true := by rfl
private lemma chk40_12 : checkP5N0_40 12 = true := by rfl

private lemma chk40_all (n0 : ℕ) (h0 : n0 ≤ 12) : checkP5N0_40 n0 = true := by
  interval_cases n0
  · exact chk40_0
  · exact chk40_1
  · exact chk40_2
  · exact chk40_3
  · exact chk40_4
  · exact chk40_5
  · exact chk40_6
  · exact chk40_7
  · exact chk40_8
  · exact chk40_9
  · exact chk40_10
  · exact chk40_11
  · exact chk40_12

private theorem p5Score40_ge {n0 n1 n2 n3 n4 : ℕ}
    (hsum : n0 + n1 + n2 + n3 + n4 = 40)
    (h0 : n0 ≤ 12) (h1 : n1 ≤ 16) (h2 : n2 ≤ 16) (h3 : n3 ≤ 16) (h4 : n4 ≤ 16) :
    1924242 ≤ p5Score40 n0 n1 n2 n3 n4 := by
  have hcanon : ∀ a b c d : ℕ, n0 + a + b + c + d = 40 →
      a ≤ 16 → b ≤ 16 → c ≤ 16 → d ≤ 16 →
      a ≤ b → a ≤ c → a ≤ d →
      1924242 ≤ p5Score40 n0 a b c d := by
    intro a b c d hs ha hb hc hd hab hac had
    have ha10 : a ≤ 10 := by omega
    have hchk1 := allNatLe5_sound (chk40_all n0 h0) a ha10
    unfold checkP5Slice40 at hchk1
    have hcond1 : 4 * a ≤ 40 - n0 ∧ 40 - n0 - a ≤ 48 := by omega
    simp only [hcond1.1, hcond1.2, decide_true, Bool.and_self, ↓reduceIte] at hchk1
    have hchk2 := allNatRange5_sound hchk1 b hab (by omega)
    have hcond2 : 40 - n0 - a - b ≤ 32 := by omega
    simp only [hcond2, ↓reduceIte] at hchk2
    have hchk3 := allNatRange5_sound hchk2 c hac (by omega)
    have hs40 : n0 + a + b + c ≤ 40 := by omega
    have hd_eq : 40 - (n0 + a + b + c) = d := by omega
    unfold checkP5Tuple40 at hchk3
    simp only [hs40, ↓reduceIte, hd_eq, had, hd, decide_true, Bool.and_self] at hchk3
    exact of_decide_eq_true hchk3
  by_cases hm1 : n1 ≤ n2 ∧ n1 ≤ n3 ∧ n1 ≤ n4
  · exact hcanon n1 n2 n3 n4 hsum h1 h2 h3 h4 hm1.1 hm1.2.1 hm1.2.2
  · by_cases hm2 : n2 ≤ n1 ∧ n2 ≤ n3 ∧ n2 ≤ n4
    · rw [p5Score40_rot2 n0 n1 n2 n3 n4]
      exact hcanon n2 n4 n1 n3 (by omega) h2 h4 h1 h3 hm2.2.2 hm2.1 hm2.2.1
    · by_cases hm4 : n4 ≤ n1 ∧ n4 ≤ n2 ∧ n4 ≤ n3
      · rw [p5Score40_rot2 n0 n1 n2 n3 n4, p5Score40_rot2 n0 n2 n4 n1 n3]
        exact hcanon n4 n3 n2 n1 (by omega) h4 h3 h2 h1 hm4.2.2 hm4.2.1 hm4.1
      · have hm3 : n3 ≤ n1 ∧ n3 ≤ n2 ∧ n3 ≤ n4 := by omega
        rw [p5Score40_rot2 n0 n1 n2 n3 n4, p5Score40_rot2 n0 n2 n4 n1 n3, p5Score40_rot2 n0 n4 n3 n2 n1]
        exact hcanon n3 n1 n4 n2 (by omega) h3 h1 h4 h2 hm3.1 hm3.2.2 hm3.2.1

end PureNatCertFive


section ProjFuncsFive

private def dot5 (v x : Fin 3 → ZMod 5) : ZMod 5 :=
  ∑ r : Fin 3, v r * x r

private lemma dot5_zero (v : Fin 3 → ZMod 5) : dot5 v 0 = 0 := by simp [dot5]

private lemma dot5_add (v x y : Fin 3 → ZMod 5) : dot5 v (x + y) = dot5 v x + dot5 v y := by
  simp [dot5, mul_add, Finset.sum_add_distrib]

private lemma dot5_sub (v x y : Fin 3 → ZMod 5) : dot5 v (x - y) = dot5 v x - dot5 v y := by
  simp [dot5, mul_sub, Finset.sum_sub_distrib]

private def pf5A : Finset (Fin 3 → ZMod 5) :=
  (Finset.univ : Finset (ZMod 5 × ZMod 5)).image fun bc => ![1, bc.1, bc.2]

private def pf5B : Finset (Fin 3 → ZMod 5) :=
  (Finset.univ : Finset (ZMod 5)).image fun c => ![0, 1, c]

private def pf5C : Finset (Fin 3 → ZMod 5) :=
  {![(0 : ZMod 5), 0, 1]}

private def projFuncs5 : Finset (Fin 3 → ZMod 5) := pf5A ∪ pf5B ∪ pf5C

private lemma pf5A_inj : Function.Injective (fun bc : ZMod 5 × ZMod 5 => ![(1 : ZMod 5), bc.1, bc.2]) := by
  intro ⟨b1, c1⟩ ⟨b2, c2⟩ h
  exact Prod.ext (by simpa using congrFun h 1) (by simpa using congrFun h 2)

private lemma pf5B_inj : Function.Injective (fun c : ZMod 5 => ![(0 : ZMod 5), 1, c]) := by
  intro c1 c2 h; simpa using congrFun h 2

private lemma pf5_disj_AB : Disjoint pf5A pf5B := by
  rw [Finset.disjoint_left]; intro v hvA hvB
  rcases Finset.mem_image.mp hvA with ⟨bc, _, rfl⟩
  rcases Finset.mem_image.mp hvB with ⟨c, _, heq⟩
  have h0 := congrFun heq 0; simp at h0; exact absurd h0 (by decide)

private lemma pf5_disj_ABC : Disjoint (pf5A ∪ pf5B) pf5C := by
  rw [Finset.disjoint_left]; intro v hvAB hvC
  rw [pf5C, Finset.mem_singleton] at hvC; subst hvC
  rcases Finset.mem_union.mp hvAB with hvA | hvB
  · rcases Finset.mem_image.mp hvA with ⟨bc, _, heq⟩
    have h0 := congrFun heq 0; simp at h0; exact absurd h0 (by decide)
  · rcases Finset.mem_image.mp hvB with ⟨c, _, heq⟩
    have h1 := congrFun heq 1; simp at h1; exact absurd h1 (by decide)

private lemma card_projFuncs5 : projFuncs5.card = 31 := by
  unfold projFuncs5
  rw [Finset.card_union_of_disjoint pf5_disj_ABC, Finset.card_union_of_disjoint pf5_disj_AB]
  have hA : pf5A.card = 25 := by rw [pf5A, Finset.card_image_of_injective _ pf5A_inj]; decide
  have hB : pf5B.card = 5 := by rw [pf5B, Finset.card_image_of_injective _ pf5B_inj]; decide
  have hC : pf5C.card = 1 := Finset.card_singleton _
  omega

private lemma projFuncs5_ne_zero : ∀ v ∈ projFuncs5, v ≠ 0 := by
  intro v hv h0
  rcases Finset.mem_union.mp hv with hvAB | hvC
  · rcases Finset.mem_union.mp hvAB with hvA | hvB
    · rcases Finset.mem_image.mp hvA with ⟨bc, _, rfl⟩
      have h := congrFun h0 0; simp at h; exact absurd h (by decide)
    · rcases Finset.mem_image.mp hvB with ⟨c, _, rfl⟩
      have h := congrFun h0 1; simp at h; exact absurd h (by decide)
  · rw [pf5C, Finset.mem_singleton] at hvC; subst hvC
    have h := congrFun h0 2; simp at h; exact absurd h (by decide)

private lemma projFuncs5_incidence (x : Fin 3 → ZMod 5) (hx : x ≠ 0) :
    (projFuncs5.filter fun v => dot5 v x = 0).card = 6 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  unfold projFuncs5
  rw [Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) pf5_disj_ABC),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) pf5_disj_AB)]
  have hdot : ∀ a b c : ZMod 5, dot5 ![a, b, c] x = a * x 0 + b * x 1 + c * x 2 := fun a b c => by
    unfold dot5; rw [Fin.sum_univ_three]; simp
  have hcardA : (pf5A.filter fun v => dot5 v x = 0).card =
      ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun bc => x 0 + bc.1 * x 1 + bc.2 * x 2 = 0).card := by
    rw [pf5A, Finset.filter_image, Finset.card_image_of_injective _ pf5A_inj]
    congr 1; ext ⟨b, c⟩; simp [hdot]
  have hcardB : (pf5B.filter fun v => dot5 v x = 0).card =
      ((Finset.univ : Finset (ZMod 5)).filter fun c => x 1 + c * x 2 = 0).card := by
    rw [pf5B, Finset.filter_image, Finset.card_image_of_injective _ pf5B_inj]
    congr 1; ext c; simp [hdot]
  have hcardC : (pf5C.filter fun v => dot5 v x = 0).card = if x 2 = 0 then 1 else 0 := by
    rw [pf5C, Finset.filter_singleton]
    simp only [hdot, zero_mul, one_mul, zero_add]
    split_ifs <;> simp
  rw [hcardA, hcardB, hcardC]
  by_cases hx2 : x 2 = 0
  · simp only [hx2, mul_zero, add_zero, ↓reduceIte]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by intro h0; apply hx; ext i; fin_cases i <;> assumption
      have hA0 : ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun bc => x 0 + bc.1 * 0 = 0).card = 0 := by
        simp [hx0]
      have hB5 : ((Finset.univ : Finset (ZMod 5)).filter fun _ => (0 : ZMod 5) = 0).card = 5 := by simp
      rw [hx1, hA0, hB5]
    · have hB0 : ((Finset.univ : Finset (ZMod 5)).filter fun _ => x 1 = 0).card = 0 := by simp [hx1]
      have hA5 : ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun bc => x 0 + bc.1 * x 1 = 0).card = 5 := by
        let b₀ : ZMod 5 := -(x 0) * (x 1)⁻¹
        have heq : ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun bc => x 0 + bc.1 * x 1 = 0) =
            (Finset.univ : Finset (ZMod 5)).image (fun c => (b₀, c)) := by
          ext ⟨b, c⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
            exists_eq_right]
          constructor
          · intro h
            have hmul : b * x 1 = -(x 0) := eq_neg_of_add_eq_zero_right h
            calc b₀ = -(x 0) * (x 1)⁻¹ := rfl
              _ = (b * x 1) * (x 1)⁻¹ := by rw [hmul]
              _ = b := by rw [mul_assoc, mul_inv_cancel₀ hx1, mul_one]
          · rintro rfl; dsimp only [b₀]; rw [mul_assoc, inv_mul_cancel₀ hx1, mul_one, add_neg_cancel]
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; decide
      rw [hA5, hB0]
  · simp only [hx2, ↓reduceIte]
    have hA5 : ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun bc => x 0 + bc.1 * x 1 + bc.2 * x 2 = 0).card = 5 := by
      let c_of : ZMod 5 → ZMod 5 := fun b => -(x 0 + b * x 1) * (x 2)⁻¹
      have heq : ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun bc => x 0 + bc.1 * x 1 + bc.2 * x 2 = 0) =
          (Finset.univ : Finset (ZMod 5)).image (fun b => (b, c_of b)) := by
        ext ⟨b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; refine ⟨b, rfl, ?_⟩
          have hmul : c * x 2 = -(x 0 + b * x 1) := eq_neg_of_add_eq_zero_right h
          calc c_of b = -(x 0 + b * x 1) * (x 2)⁻¹ := rfl
            _ = (c * x 2) * (x 2)⁻¹ := by rw [hmul]
            _ = c := by rw [mul_assoc, mul_inv_cancel₀ hx2, mul_one]
        · rintro ⟨b', rfl, rfl⟩; dsimp only [c_of]; rw [mul_assoc, inv_mul_cancel₀ hx2, mul_one, add_neg_cancel]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; decide
    have hB1 : ((Finset.univ : Finset (ZMod 5)).filter fun c => x 1 + c * x 2 = 0).card = 1 := by
      let c₀ : ZMod 5 := -(x 1) * (x 2)⁻¹
      have heq : ((Finset.univ : Finset (ZMod 5)).filter fun c => x 1 + c * x 2 = 0) = {c₀} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; have hmul : c * x 2 = -(x 1) := eq_neg_of_add_eq_zero_right h
          calc c = (c * x 2) * (x 2)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hx2, mul_one]
            _ = c₀ := by rw [hmul]
        · rintro rfl; dsimp only [c₀]; rw [mul_assoc, inv_mul_cancel₀ hx2, mul_one, add_neg_cancel]
      rw [heq, Finset.card_singleton]
    rw [hA5, hB1]

end ProjFuncsFive


section FiberCompositions

private def comps1List : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 0, 0, 0)]

private def comps2List : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 1, 1, 0), (0, 1, 0, 0, 1), (2, 0, 0, 0, 0)]

private def comps3List : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 0, 0, 0, 0), (1, 1, 0, 0, 1), (1, 0, 1, 1, 0),
   (0, 2, 0, 1, 0), (0, 1, 2, 0, 0), (0, 0, 1, 0, 2), (0, 0, 0, 2, 1)]

private def comps4List : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4, 0, 0, 0, 0), (2, 1, 0, 0, 1), (2, 0, 1, 1, 0),
   (1, 2, 0, 1, 0), (1, 1, 2, 0, 0), (1, 0, 1, 0, 2), (1, 0, 0, 2, 1),
   (0, 3, 1, 0, 0), (0, 2, 0, 0, 2), (0, 1, 1, 1, 1), (0, 1, 0, 3, 0),
   (0, 0, 3, 0, 1), (0, 0, 2, 2, 0), (0, 0, 0, 1, 3)]

private def comps5List : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(5, 0, 0, 0, 0), (0, 5, 0, 0, 0), (0, 0, 5, 0, 0), (0, 0, 0, 5, 0), (0, 0, 0, 0, 5),
   (3, 1, 0, 0, 1), (3, 0, 1, 1, 0),
   (2, 2, 0, 1, 0), (2, 1, 2, 0, 0), (2, 0, 1, 0, 2), (2, 0, 0, 2, 1),
   (1, 3, 1, 0, 0), (1, 2, 0, 0, 2), (1, 1, 1, 1, 1), (1, 1, 0, 3, 0),
   (1, 0, 3, 0, 1), (1, 0, 2, 2, 0), (1, 0, 0, 1, 3),
   (0, 3, 0, 1, 1), (0, 2, 1, 2, 0), (0, 2, 2, 0, 1),
   (0, 1, 3, 1, 0), (0, 1, 1, 0, 3), (0, 1, 0, 2, 2),
   (0, 0, 2, 1, 2), (0, 0, 1, 3, 1)]

private def comps6List : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 4, 2), (0, 0, 1, 2, 3), (0, 0, 2, 0, 4), (0, 0, 3, 3, 0), (0, 0, 4, 1, 1),
   (0, 1, 0, 1, 4), (0, 1, 1, 4, 0), (0, 1, 2, 2, 1), (0, 1, 3, 0, 2), (0, 2, 0, 3, 1),
   (0, 2, 1, 1, 2), (0, 2, 4, 0, 0), (0, 3, 0, 0, 3), (0, 3, 2, 1, 0), (0, 4, 0, 2, 0),
   (0, 4, 1, 0, 1), (1, 0, 0, 0, 5), (1, 0, 0, 5, 0), (1, 0, 1, 3, 1), (1, 0, 2, 1, 2),
   (1, 0, 5, 0, 0), (1, 1, 0, 2, 2), (1, 1, 1, 0, 3), (1, 1, 3, 1, 0), (1, 2, 1, 2, 0),
   (1, 2, 2, 0, 1), (1, 3, 0, 1, 1), (1, 5, 0, 0, 0), (2, 0, 0, 1, 3), (2, 0, 2, 2, 0),
   (2, 0, 3, 0, 1), (2, 1, 0, 3, 0), (2, 1, 1, 1, 1), (2, 2, 0, 0, 2), (2, 3, 1, 0, 0),
   (3, 0, 0, 2, 1), (3, 0, 1, 0, 2), (3, 1, 2, 0, 0), (3, 2, 0, 1, 0), (4, 0, 1, 1, 0),
   (4, 1, 0, 0, 1), (6, 0, 0, 0, 0)]

private def checkCompMemList (k : ℕ) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  allNatLe5 (fun a0 =>
    allNatLe5 (fun a1 =>
      allNatLe5 (fun a2 =>
        allNatLe5 (fun a3 =>
          if a0 + a1 + a2 + a3 ≤ k then
            let a4 := k - (a0 + a1 + a2 + a3)
            if (a1 + 2 * a2 + 3 * a3 + 4 * a4) % 5 == 0 then
              decide ((a0, a1, a2, a3, a4) ∈ cs)
            else true
          else true) k) k) k) k

private def checkCompSoundList (k : ℕ) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  cs.all fun a =>
    (a.1 + a.2.1 + a.2.2.1 + a.2.2.2.1 + a.2.2.2.2 == k) &&
    ((a.2.1 + 2 * a.2.2.1 + 3 * a.2.2.2.1 + 4 * a.2.2.2.2) % 5 == 0)

private lemma chkComp1_mem : checkCompMemList 1 comps1List = true := by rfl
private lemma chkComp2_mem : checkCompMemList 2 comps2List = true := by rfl
private lemma chkComp3_mem : checkCompMemList 3 comps3List = true := by rfl
private lemma chkComp4_mem : checkCompMemList 4 comps4List = true := by rfl
private lemma chkComp5_mem : checkCompMemList 5 comps5List = true := by rfl
private lemma chkComp6_mem : checkCompMemList 6 comps6List = true := by rfl

private lemma chkComp1_snd : checkCompSoundList 1 comps1List = true := by rfl
private lemma chkComp2_snd : checkCompSoundList 2 comps2List = true := by rfl
private lemma chkComp3_snd : checkCompSoundList 3 comps3List = true := by rfl
private lemma chkComp4_snd : checkCompSoundList 4 comps4List = true := by rfl
private lemma chkComp5_snd : checkCompSoundList 5 comps5List = true := by rfl
private lemma chkComp6_snd : checkCompSoundList 6 comps6List = true := by rfl

private lemma nodup_comps1 : comps1List.Nodup := by decide
private lemma nodup_comps2 : comps2List.Nodup := by decide
private lemma nodup_comps3 : comps3List.Nodup := by decide
private lemma nodup_comps4 : comps4List.Nodup := by decide
private lemma nodup_comps5 : comps5List.Nodup := by decide
private lemma nodup_comps6 : comps6List.Nodup := by decide

private lemma zmod5_lin_eq_zero_iff (a1 a2 a3 a4 : ℕ) :
    ((a1 : ZMod 5) * 1 + (a2 : ZMod 5) * 2 + (a3 : ZMod 5) * 3 + (a4 : ZMod 5) * 4 = 0) ↔
      (a1 + 2 * a2 + 3 * a3 + 4 * a4) % 5 = 0 := by
  have hcast : (a1 : ZMod 5) * 1 + (a2 : ZMod 5) * 2 + (a3 : ZMod 5) * 3 + (a4 : ZMod 5) * 4 =
      ((a1 + 2 * a2 + 3 * a3 + 4 * a4 : ℕ) : ZMod 5) := by push_cast; ring
  rw [hcast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma mem_toFinset_comps_iff {k : ℕ} {cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hmem : checkCompMemList k cs = true) (hsnd : checkCompSoundList k cs = true)
    (a0 a1 a2 a3 a4 : ℕ) :
    (a0, a1, a2, a3, a4) ∈ cs.toFinset ↔
      a0 + a1 + a2 + a3 + a4 = k ∧
      ((a1 : ZMod 5) * 1 + (a2 : ZMod 5) * 2 + (a3 : ZMod 5) * 3 + (a4 : ZMod 5) * 4 = 0) := by
  rw [List.mem_toFinset]
  constructor
  · intro hin
    unfold checkCompSoundList at hsnd
    rw [List.all_eq_true] at hsnd
    have h := hsnd _ hin
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, (zmod5_lin_eq_zero_iff a1 a2 a3 a4).mpr h.2⟩
  · rintro ⟨hsum, hmod⟩
    have h0 := allNatLe5_sound hmem a0 (by omega)
    have h1 := allNatLe5_sound h0 a1 (by omega)
    have h2 := allNatLe5_sound h1 a2 (by omega)
    have h3 := allNatLe5_sound h2 a3 (by omega)
    have hle : a0 + a1 + a2 + a3 ≤ k := by omega
    have ha4 : k - (a0 + a1 + a2 + a3) = a4 := by omega
    have hrem : (a1 + 2 * a2 + 3 * a3 + 4 * a4) % 5 = 0 := (zmod5_lin_eq_zero_iff a1 a2 a3 a4).mp hmod
    simp only [hle, ↓reduceIte, ha4, hrem, beq_self_eq_true] at h3
    exact of_decide_eq_true h3

private lemma sum_zmod5 {M : Type*} [AddCommMonoid M] (h : ZMod 5 → M) :
    (∑ c : ZMod 5, h c) = h 0 + h 1 + h 2 + h 3 + h 4 := by
  let h' : Fin 5 → M := fun c => h c
  change (∑ c : Fin 5, h' c) = h' 0 + h' 1 + h' 2 + h' 3 + h' 4
  exact Fin.sum_univ_five h'

private lemma card_subsets_with_fiber_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ZMod 5) (a0 a1 a2 a3 a4 : ℕ) :
    let F := fun c : ZMod 5 => Finset.univ.filter fun i : ι => g i = c
    ((Finset.univ : Finset (Finset ι)).filter fun T =>
      (T ∩ F 0).card = a0 ∧ (T ∩ F 1).card = a1 ∧ (T ∩ F 2).card = a2 ∧
      (T ∩ F 3).card = a3 ∧ (T ∩ F 4).card = a4).card =
      (F 0).card.choose a0 * (F 1).card.choose a1 * (F 2).card.choose a2 *
      (F 3).card.choose a3 * (F 4).card.choose a4 := by
  intro F
  let P :=
    ((((F 0).powersetCard a0 ×ˢ (F 1).powersetCard a1) ×ˢ (F 2).powersetCard a2) ×ˢ
      (F 3).powersetCard a3) ×ˢ (F 4).powersetCard a4
  have hcardP : P.card = (F 0).card.choose a0 * (F 1).card.choose a1 * (F 2).card.choose a2 *
      (F 3).card.choose a3 * (F 4).card.choose a4 := by
    simp [P, Finset.card_product, Finset.card_powersetCard]
  rw [← hcardP]
  have hF_disj : ∀ c₁ c₂ : ZMod 5, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂) := fun c₁ c₂ hne => by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hF_cover : ∀ i : ι, i ∈ F 0 ∨ i ∈ F 1 ∨ i ∈ F 2 ∨ i ∈ F 3 ∨ i ∈ F 4 := fun i => by
    have hy : g i = 0 ∨ g i = 1 ∨ g i = 2 ∨ g i = 3 ∨ g i = 4 := by
      generalize g i = y; fin_cases y
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hy with h | h | h | h | h <;> simp [F, h]
  refine Finset.card_bij
    (fun T _ => ((((T ∩ F 0, T ∩ F 1), T ∩ F 2), T ∩ F 3), T ∩ F 4))
    (fun T hT => ?_) (fun T₁ _ T₂ _ hEq => ?_) (fun p hp => ?_)
  · rcases (Finset.mem_filter.mp hT).2 with ⟨h0, h1, h2, h3, h4⟩
    simp only [P, Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨⟨⟨⟨Finset.inter_subset_right, h0⟩, ⟨Finset.inter_subset_right, h1⟩⟩,
      ⟨Finset.inter_subset_right, h2⟩⟩, ⟨Finset.inter_subset_right, h3⟩⟩,
      ⟨Finset.inter_subset_right, h4⟩⟩
  · simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    ext i
    rcases hF_cover i with hi | hi | hi | hi | hi
    · have := congrArg (fun S : Finset ι => i ∈ S) h0; simpa [hi] using this
    · have := congrArg (fun S : Finset ι => i ∈ S) h1; simpa [hi] using this
    · have := congrArg (fun S : Finset ι => i ∈ S) h2; simpa [hi] using this
    · have := congrArg (fun S : Finset ι => i ∈ S) h3; simpa [hi] using this
    · have := congrArg (fun S : Finset ι => i ∈ S) h4; simpa [hi] using this
  · rcases p with ⟨⟨⟨⟨S0, S1⟩, S2⟩, S3⟩, S4⟩
    simp only [P, Finset.mem_product, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨⟨⟨hS0, hc0⟩, ⟨hS1, hc1⟩⟩, ⟨hS2, hc2⟩⟩, ⟨hS3, hc3⟩⟩, ⟨hS4, hc4⟩⟩
    let T := S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4
    have hT0 : T ∩ F 0 = S0 := by
      ext i; simp only [T, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((hi | hi) | hi) | hi) | hi), hF0⟩
        · exact hi
        · exact (Finset.disjoint_left.mp (hF_disj 1 0 (by decide)) (hS1 hi) hF0).elim
        · exact (Finset.disjoint_left.mp (hF_disj 2 0 (by decide)) (hS2 hi) hF0).elim
        · exact (Finset.disjoint_left.mp (hF_disj 3 0 (by decide)) (hS3 hi) hF0).elim
        · exact (Finset.disjoint_left.mp (hF_disj 4 0 (by decide)) (hS4 hi) hF0).elim
      · intro hi; exact ⟨Or.inl (Or.inl (Or.inl (Or.inl hi))), hS0 hi⟩
    have hT1 : T ∩ F 1 = S1 := by
      ext i; simp only [T, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((hi | hi) | hi) | hi) | hi), hF1⟩
        · exact (Finset.disjoint_left.mp (hF_disj 0 1 (by decide)) (hS0 hi) hF1).elim
        · exact hi
        · exact (Finset.disjoint_left.mp (hF_disj 2 1 (by decide)) (hS2 hi) hF1).elim
        · exact (Finset.disjoint_left.mp (hF_disj 3 1 (by decide)) (hS3 hi) hF1).elim
        · exact (Finset.disjoint_left.mp (hF_disj 4 1 (by decide)) (hS4 hi) hF1).elim
      · intro hi; exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hi))), hS1 hi⟩
    have hT2 : T ∩ F 2 = S2 := by
      ext i; simp only [T, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((hi | hi) | hi) | hi) | hi), hF2⟩
        · exact (Finset.disjoint_left.mp (hF_disj 0 2 (by decide)) (hS0 hi) hF2).elim
        · exact (Finset.disjoint_left.mp (hF_disj 1 2 (by decide)) (hS1 hi) hF2).elim
        · exact hi
        · exact (Finset.disjoint_left.mp (hF_disj 3 2 (by decide)) (hS3 hi) hF2).elim
        · exact (Finset.disjoint_left.mp (hF_disj 4 2 (by decide)) (hS4 hi) hF2).elim
      · intro hi; exact ⟨Or.inl (Or.inl (Or.inr hi)), hS2 hi⟩
    have hT3 : T ∩ F 3 = S3 := by
      ext i; simp only [T, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((hi | hi) | hi) | hi) | hi), hF3⟩
        · exact (Finset.disjoint_left.mp (hF_disj 0 3 (by decide)) (hS0 hi) hF3).elim
        · exact (Finset.disjoint_left.mp (hF_disj 1 3 (by decide)) (hS1 hi) hF3).elim
        · exact (Finset.disjoint_left.mp (hF_disj 2 3 (by decide)) (hS2 hi) hF3).elim
        · exact hi
        · exact (Finset.disjoint_left.mp (hF_disj 4 3 (by decide)) (hS4 hi) hF3).elim
      · intro hi; exact ⟨Or.inl (Or.inr hi), hS3 hi⟩
    have hT4 : T ∩ F 4 = S4 := by
      ext i; simp only [T, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((hi | hi) | hi) | hi) | hi), hF4⟩
        · exact (Finset.disjoint_left.mp (hF_disj 0 4 (by decide)) (hS0 hi) hF4).elim
        · exact (Finset.disjoint_left.mp (hF_disj 1 4 (by decide)) (hS1 hi) hF4).elim
        · exact (Finset.disjoint_left.mp (hF_disj 2 4 (by decide)) (hS2 hi) hF4).elim
        · exact (Finset.disjoint_left.mp (hF_disj 3 4 (by decide)) (hS3 hi) hF4).elim
        · exact hi
      · intro hi; exact ⟨Or.inr hi, hS4 hi⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hT0, hT1, hT2, hT3, hT4]; exact ⟨hc0, hc1, hc2, hc3, hc4⟩⟩, ?_⟩
    simp [hT0, hT1, hT2, hT3, hT4]

private lemma card_and_sum_of_fibers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ZMod 5) (T : Finset ι) :
    let F := fun c : ZMod 5 => Finset.univ.filter fun i : ι => g i = c
    T.card = (T ∩ F 0).card + (T ∩ F 1).card + (T ∩ F 2).card + (T ∩ F 3).card + (T ∩ F 4).card ∧
    (∑ i ∈ T, g i) =
      ((T ∩ F 1).card : ZMod 5) * 1 + ((T ∩ F 2).card : ZMod 5) * 2 +
      ((T ∩ F 3).card : ZMod 5) * 3 + ((T ∩ F 4).card : ZMod 5) * 4 := by
  intro F
  have hpart : T = (Finset.univ : Finset (ZMod 5)).biUnion (fun c => T ∩ F c) := by ext i; simp [F]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod 5)) : Set (ZMod 5)) (fun c => T ∩ F c) := by
    intro c₁ _ c₂ _ hne; change Disjoint (T ∩ F c₁) (T ∩ F c₂); rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hne ((Finset.mem_filter.mp (Finset.mem_inter.mp hi1).2).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).2).2)
  have hcard : T.card = ∑ c : ZMod 5, (T ∩ F c).card := by
    conv_lhs => rw [hpart]; exact Finset.card_biUnion hdisj
  have hsum : (∑ i ∈ T, g i) = ∑ c : ZMod 5, ((T ∩ F c).card : ZMod 5) * c := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : ∀ i ∈ T ∩ F c, g i = c := fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  exact ⟨by rw [hcard, sum_zmod5], by rw [hsum, sum_zmod5]; ring⟩

private lemma card_zeroSum_all_eq_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ZMod 5)
    (h0 : (Finset.univ.filter fun i : ι => g i = 0).card ≤ 16)
    (h1 : (Finset.univ.filter fun i : ι => g i = 1).card ≤ 16)
    (h2 : (Finset.univ.filter fun i : ι => g i = 2).card ≤ 16)
    (h3 : (Finset.univ.filter fun i : ι => g i = 3).card ≤ 16)
    (h4 : (Finset.univ.filter fun i : ι => g i = 4).card ≤ 16) :
    let n0 := (Finset.univ.filter fun i : ι => g i = 0).card
    let n1 := (Finset.univ.filter fun i : ι => g i = 1).card
    let n2 := (Finset.univ.filter fun i : ι => g i = 2).card
    let n3 := (Finset.univ.filter fun i : ι => g i = 3).card
    let n4 := (Finset.univ.filter fun i : ι => g i = 4).card
    (((Finset.univ : Finset ι).powersetCard 1).filter fun T => (∑ i ∈ T, g i) = 0).card = z1Form5 n0 n1 n2 n3 n4 ∧
    (((Finset.univ : Finset ι).powersetCard 2).filter fun T => (∑ i ∈ T, g i) = 0).card = z2Form5 n0 n1 n2 n3 n4 ∧
    (((Finset.univ : Finset ι).powersetCard 3).filter fun T => (∑ i ∈ T, g i) = 0).card = z3Form5 n0 n1 n2 n3 n4 ∧
    (((Finset.univ : Finset ι).powersetCard 4).filter fun T => (∑ i ∈ T, g i) = 0).card = z4Form5 n0 n1 n2 n3 n4 ∧
    (((Finset.univ : Finset ι).powersetCard 5).filter fun T => (∑ i ∈ T, g i) = 0).card = z5Form5 n0 n1 n2 n3 n4 ∧
    (((Finset.univ : Finset ι).powersetCard 6).filter fun T => (∑ i ∈ T, g i) = 0).card = z6Form5 n0 n1 n2 n3 n4 := by
  intro n0 n1 n2 n3 n4
  let F := fun c : ZMod 5 => Finset.univ.filter fun i : ι => g i = c
  let prof : Finset ι → ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun T => ((T ∩ F 0).card, (T ∩ F 1).card, (T ∩ F 2).card, (T ∩ F 3).card, (T ∩ F 4).card)
  have hgen : ∀ (k : ℕ) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      cs.Nodup → checkCompMemList k cs = true → checkCompSoundList k cs = true →
      (((Finset.univ : Finset ι).powersetCard k).filter fun T => (∑ i ∈ T, g i) = 0).card =
        (cs.map fun a => n0.choose a.1 * n1.choose a.2.1 * n2.choose a.2.2.1 *
          n3.choose a.2.2.2.1 * n4.choose a.2.2.2.2).sum := by
    intro k cs hnd hmem hsnd
    let S := ((Finset.univ : Finset ι).powersetCard k).filter fun T => (∑ i ∈ T, g i) = 0
    have hmaps : ∀ T ∈ S, prof T ∈ cs.toFinset := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTk, hTsum⟩
      have hcsT := card_and_sum_of_fibers g T
      exact (mem_toFinset_comps_iff hmem hsnd _ _ _ _ _).mpr
        ⟨hcsT.1.symm.trans (Finset.mem_powersetCard.mp hTk).2, hcsT.2.symm.trans hTsum⟩
    have hsum_eq : ∑ a ∈ cs.toFinset, (S.filter fun T => prof T = a).card =
        ∑ a ∈ cs.toFinset, n0.choose a.1 * n1.choose a.2.1 * n2.choose a.2.2.1 *
          n3.choose a.2.2.2.1 * n4.choose a.2.2.2.2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases a with ⟨a0, a1, a2, a3, a4⟩
      have ha_spec := (mem_toFinset_comps_iff hmem hsnd a0 a1 a2 a3 a4).mp ha
      have hfilt : S.filter (fun T => prof T = (a0, a1, a2, a3, a4)) =
          (Finset.univ : Finset (Finset ι)).filter fun T =>
            (T ∩ F 0).card = a0 ∧ (T ∩ F 1).card = a1 ∧ (T ∩ F 2).card = a2 ∧
            (T ∩ F 3).card = a3 ∧ (T ∩ F 4).card = a4 := by
        ext T
        simp only [S, prof, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; have hcsT := card_and_sum_of_fibers g T
          exact ⟨⟨by rw [hcsT.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; exact ha_spec.1,
            by rw [hcsT.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; exact ha_spec.2⟩, h⟩
      rw [hfilt]
      exact card_subsets_with_fiber_profile g a0 a1 a2 a3 a4
    rw [Finset.card_eq_sum_card_fiberwise hmaps, hsum_eq, List.sum_toFinset _ hnd]
  have hc2 : n0.choose 2 = ch2_5 n0 ∧ n1.choose 2 = ch2_5 n1 ∧ n2.choose 2 = ch2_5 n2 ∧
      n3.choose 2 = ch2_5 n3 ∧ n4.choose 2 = ch2_5 n4 :=
    ⟨(ch2_5_eq n0 h0).symm, (ch2_5_eq n1 h1).symm, (ch2_5_eq n2 h2).symm,
     (ch2_5_eq n3 h3).symm, (ch2_5_eq n4 h4).symm⟩
  have hc3 : n0.choose 3 = ch3_5 n0 ∧ n1.choose 3 = ch3_5 n1 ∧ n2.choose 3 = ch3_5 n2 ∧
      n3.choose 3 = ch3_5 n3 ∧ n4.choose 3 = ch3_5 n4 :=
    ⟨(ch3_5_eq n0 h0).symm, (ch3_5_eq n1 h1).symm, (ch3_5_eq n2 h2).symm,
     (ch3_5_eq n3 h3).symm, (ch3_5_eq n4 h4).symm⟩
  have hc4 : n0.choose 4 = ch4_5 n0 ∧ n1.choose 4 = ch4_5 n1 ∧ n2.choose 4 = ch4_5 n2 ∧
      n3.choose 4 = ch4_5 n3 ∧ n4.choose 4 = ch4_5 n4 :=
    ⟨(ch4_5_eq n0 h0).symm, (ch4_5_eq n1 h1).symm, (ch4_5_eq n2 h2).symm,
     (ch4_5_eq n3 h3).symm, (ch4_5_eq n4 h4).symm⟩
  have hc5 : n0.choose 5 = ch5_5 n0 ∧ n1.choose 5 = ch5_5 n1 ∧ n2.choose 5 = ch5_5 n2 ∧
      n3.choose 5 = ch5_5 n3 ∧ n4.choose 5 = ch5_5 n4 :=
    ⟨(ch5_5_eq n0 h0).symm, (ch5_5_eq n1 h1).symm, (ch5_5_eq n2 h2).symm,
     (ch5_5_eq n3 h3).symm, (ch5_5_eq n4 h4).symm⟩
  have hc6 : n0.choose 6 = ch6_5 n0 := (ch6_5_eq n0 h0).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgen 1 comps1List nodup_comps1 chkComp1_mem chkComp1_snd]
    simp [comps1List, z1Form5]
  · rw [hgen 2 comps2List nodup_comps2 chkComp2_mem chkComp2_snd]
    simp only [comps2List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.choose_zero_right, Nat.choose_one_right, hc2.1, mul_one, one_mul]
    unfold z2Form5; ring
  · rw [hgen 3 comps3List nodup_comps3 chkComp3_mem chkComp3_snd]
    simp only [comps3List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.choose_zero_right, Nat.choose_one_right, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1, hc2.2.2.2.2,
      hc3.1, mul_one, one_mul]
    unfold z3Form5; ring
  · rw [hgen 4 comps4List nodup_comps4 chkComp4_mem chkComp4_snd]
    simp only [comps4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.choose_zero_right, Nat.choose_one_right, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1,
      hc2.2.2.2.2, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2, hc4.1, mul_one, one_mul]
    unfold z4Form5; ring
  · rw [hgen 5 comps5List nodup_comps5 chkComp5_mem chkComp5_snd]
    simp only [comps5List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.choose_zero_right, Nat.choose_one_right, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1,
      hc2.2.2.2.2, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2,
      hc5.1, hc5.2.1, hc5.2.2.1, hc5.2.2.2.1, hc5.2.2.2.2, mul_one, one_mul]
    unfold z5Form5; ring
  · rw [hgen 6 comps6List nodup_comps6 chkComp6_mem chkComp6_snd]
    simp only [comps6List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.choose_zero_right, Nat.choose_one_right, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1,
      hc2.2.2.2.2, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2,
      hc4.1, hc4.2.1, hc4.2.2.1, hc4.2.2.2.1, hc4.2.2.2.2,
      hc5.2.1, hc5.2.2.1, hc5.2.2.2.1, hc5.2.2.2.2, hc6, mul_one, one_mul]
    unfold z6Form5; ring

end FiberCompositions


section MainPrimeFive

private lemma fiber_caps_of_no_zeroSum {N L : ℕ} (hL5 : 5 ≤ L)
    (S : Fin N → Fin 3 → ZMod 5) (hno : ¬ HasBoundedZeroSum L S) :
    (∀ x : Fin 3 → ZMod 5, (Finset.univ.filter fun i : Fin N => S i = x).card ≤ 4) ∧
    (∀ v ∈ projFuncs5, (Finset.univ.filter fun i : Fin N => dot5 v (S i) = 0).card ≤ 12) ∧
    (∀ v ∈ projFuncs5, ∀ c : ZMod 5, (Finset.univ.filter fun i : Fin N => dot5 v (S i) = c).card ≤ 16) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_contra hgt
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (Finset.univ.filter fun i : Fin N => S i = x).card by omega)
    apply hno
    refine ⟨I, Finset.card_pos.mp (by omega), by omega, ?_⟩
    have hconst : ∑ i ∈ I, S i = ∑ _i ∈ I, x := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp (hIsub hi)).2
    rw [hconst, Finset.sum_const, hIcard]
    have h50 : (5 : ZMod 5) = 0 := rfl
    ext r; simp [nsmul_eq_mul, h50]
  · intro v hv
    by_contra hgt
    set U := Finset.univ.filter fun i : Fin N => dot5 v (S i) = 0
    have hU : 13 ≤ U.card := by omega
    let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let emb : Fin U.card ↪ Fin N := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
    obtain ⟨J, hJne, hJcard, hJsum⟩ :=
      hasBoundedZeroSum_of_linear_plane 5 (fun i : Fin U.card => S (e i).val) v (projFuncs5_ne_zero v hv)
        (fun i => (Finset.mem_filter.mp (e i).property).2) (by omega)
    exact hno ⟨J.map emb, hJne.map, by rw [Finset.card_map]; omega, by rwa [Finset.sum_map]⟩
  · intro v hv c
    by_contra hgt
    set U := Finset.univ.filter fun i : Fin N => dot5 v (S i) = c
    have hU : 17 ≤ U.card := by omega
    let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let emb : Fin U.card ↪ Fin N := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
    obtain ⟨J, hJcard, hJsum⟩ :=
      hasExactZeroSum_of_affine_plane 5 (fun i : Fin U.card => S (e i).val) v (projFuncs5_ne_zero v hv) c
        (fun i => (Finset.mem_filter.mp (e i).property).2) (by omega)
    exact hno ⟨J.map emb, Finset.card_pos.mp (by rw [Finset.card_map]; omega), by rw [Finset.card_map]; omega,
      by rwa [Finset.sum_map]⟩

private lemma double_count_Zk {N L : ℕ} (S : Fin N → Fin 3 → ZMod 5) (hno : ¬ HasBoundedZeroSum L S)
    {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    ∑ v ∈ projFuncs5,
      (((Finset.univ : Finset (Fin N)).powersetCard k).filter fun T => (∑ i ∈ T, dot5 v (S i)) = 0).card =
      6 * N.choose k := by
  have hdot_sum : ∀ v (T : Finset (Fin N)), (∑ i ∈ T, dot5 v (S i)) = dot5 v (∑ i ∈ T, S i) := by
    intro v T
    induction T using Finset.induction with
    | empty => simp [dot5_zero]
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot5_add, ih]
  have hne0 : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (∑ i ∈ T, S i) ≠ 0 := by
    intro T hT hsum0
    have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2
    exact hno ⟨T, Finset.card_pos.mp (by omega), by omega, hsum0⟩
  calc ∑ v ∈ projFuncs5,
        (((Finset.univ : Finset (Fin N)).powersetCard k).filter fun T => (∑ i ∈ T, dot5 v (S i)) = 0).card
      = ∑ v ∈ projFuncs5, ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          if dot5 v (∑ i ∈ T, S i) = 0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun T _ => by rw [hdot_sum v T]
    _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          (projFuncs5.filter fun v => dot5 v (∑ i ∈ T, S i) = 0).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => (Finset.card_filter _ _).symm
    _ = ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, 6 :=
        Finset.sum_congr rfl fun T hT => projFuncs5_incidence _ (hne0 T hT)
    _ = 6 * N.choose k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]

private lemma parseval_sum_eq_aux {N : ℕ} (S : Fin N → Fin 3 → ZMod 5)
    (P : Finset (Fin 3 → ZMod 5)) (hPcard : P.card = 31)
    (hPinc : ∀ x : Fin 3 → ZMod 5, x ≠ 0 → (P.filter fun v => dot5 v x = 0).card = 6) :
    let fib : (Fin 3 → ZMod 5) → ZMod 5 → ℕ :=
      fun v c => (Finset.univ.filter fun i : Fin N => dot5 v (S i) = c).card
    (∑ v ∈ P, (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
        fib v 3 * fib v 3 + fib v 4 * fib v 4)) =
      25 * (∑ x ∈ (Finset.univ : Finset (Fin N)).image S,
        ((Finset.univ.filter fun i : Fin N => S i = x).card) ^ 2) + 6 * (N * N) := by
  intro fib
  have hsq_eq : ∀ v : Fin 3 → ZMod 5,
      fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
      fib v 3 * fib v 3 + fib v 4 * fib v 4 =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij => dot5 v (S ij.1 - S ij.2) = 0).card := by
    intro v
    rw [← sum_zmod5 (fun c => fib v c * fib v c)]
    have hprod : ∀ c : ZMod 5, fib v c * fib v c =
        ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
          dot5 v (S ij.1) = c ∧ dot5 v (S ij.2) = c).card := by
      intro c
      let Fc := Finset.univ.filter fun i : Fin N => dot5 v (S i) = c
      have heq : Fc ×ˢ Fc = (Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
          dot5 v (S ij.1) = c ∧ dot5 v (S ij.2) = c := by ext ⟨i, j⟩; simp [Fc]
      rw [← heq, Finset.card_product]
    simp_rw [hprod]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, h1, h2⟩; rw [dot5_sub, h1, h2, sub_self]
      · intro h0; rw [dot5_sub, sub_eq_zero] at h0; exact ⟨dot5 v (S i), rfl, h0.symm⟩
    · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  simp_rw [hsq_eq]
  have hswap : (∑ v ∈ P, ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
      dot5 v (S ij.1 - S ij.2) = 0).card) =
      ∑ ij : Fin N × Fin N, (P.filter fun v => dot5 v (S ij.1 - S ij.2) = 0).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hfilt_zero : (P.filter fun v => dot5 v 0 = 0) = P := by
    ext v; simp [dot5_zero]
  have hterm : ∀ ij : Fin N × Fin N,
      (P.filter fun v => dot5 v (S ij.1 - S ij.2) = 0).card =
        (if S ij.1 = S ij.2 then 25 else 0) + 6 := by
    intro ⟨i, j⟩
    by_cases heq : S i = S j
    · simp only [heq, sub_self, ↓reduceIte, hfilt_zero, hPcard]
    · simp only [heq, ↓reduceIte, zero_add]; exact hPinc _ (sub_ne_zero.mpr heq)
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · have hsplit : (∑ ij : Fin N × Fin N, if S ij.1 = S ij.2 then 25 else 0) =
        25 * ∑ i : Fin N, (Finset.univ.filter fun j : Fin N => S j = S i).card := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : S i = S j <;> simp [h, eq_comm]
    rw [hsplit]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := S) (t := (Finset.univ : Finset (Fin N)).image S)
      (fun i _ => Finset.mem_image_of_mem S (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∑ i ∈ Finset.univ.filter fun i : Fin N => S i = x,
        (Finset.univ.filter fun j : Fin N => S j = S i).card =
        ∑ _i ∈ Finset.univ.filter fun i : Fin N => S i = x,
          (Finset.univ.filter fun j : Fin N => S j = x).card :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, sq]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma parseval_sum_eq {N : ℕ} (S : Fin N → Fin 3 → ZMod 5) :
    let fib : (Fin 3 → ZMod 5) → ZMod 5 → ℕ :=
      fun v c => (Finset.univ.filter fun i : Fin N => dot5 v (S i) = c).card
    (∑ v ∈ projFuncs5, (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
        fib v 3 * fib v 3 + fib v 4 * fib v 4)) =
      25 * (∑ x ∈ (Finset.univ : Finset (Fin N)).image S,
        ((Finset.univ.filter fun i : Fin N => S i = x).card) ^ 2) + 6 * (N * N) :=
  parseval_sum_eq_aux S projFuncs5 card_projFuncs5 projFuncs5_incidence

private lemma sum_sq_le_177_of_sum_45 {α : Type*} [DecidableEq α] (s : Finset α) (m : α → ℕ)
    (hsum : ∑ x ∈ s, m x = 45) (hle4 : ∀ x ∈ s, m x ≤ 4) :
    ∑ x ∈ s, (m x) ^ 2 ≤ 177 := by
  have hex : ∃ x₀ ∈ s, 1 ≤ m x₀ ∧ m x₀ ≤ 3 := by
    by_contra hall; push Not at hall
    have hdvd4 : 4 ∣ ∑ x ∈ s, m x := by
      refine Finset.dvd_sum fun x hx => ?_
      have h4 := hle4 x hx
      have hnot := hall x hx
      have h04 : m x = 0 ∨ m x = 4 := by omega
      rcases h04 with h | h
      · rw [h]; decide
      · rw [h]
    rw [hsum] at hdvd4
    exact absurd hdvd4 (by decide)
  obtain ⟨x₀, hx₀, hm1, hm3⟩ := hex
  have hterm : ∀ x ∈ s, (m x) ^ 2 ≤ 4 * m x := fun x hx => by
    have := hle4 x hx; nlinarith
  have hx₀_save : (m x₀) ^ 2 + 3 ≤ 4 * m x₀ := by nlinarith
  have hrest : ∑ x ∈ s.erase x₀, (m x) ^ 2 ≤ ∑ x ∈ s.erase x₀, 4 * m x :=
    Finset.sum_le_sum fun x hx => hterm x (Finset.mem_of_mem_erase hx)
  have h1 := Finset.add_sum_erase s (fun x => (m x) ^ 2) hx₀
  have h2 := Finset.add_sum_erase s (fun x => 4 * m x) hx₀
  have hmul : ∑ x ∈ s, 4 * m x = 4 * 45 := by rw [← Finset.mul_sum, hsum]
  omega

theorem etaConstant_five_le_45 : etaConstant 5 (Fin 3 → ZMod 5) ≤ 45 := by
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  obtain ⟨hmult, hfib0, hfibc⟩ := fiber_caps_of_no_zeroSum (L := 5) le_rfl S hno
  let fib : (Fin 3 → ZMod 5) → ZMod 5 → ℕ :=
    fun v c => (Finset.univ.filter fun i : Fin 45 => dot5 v (S i) = c).card
  let Zk : (Fin 3 → ZMod 5) → ℕ → ℕ :=
    fun v k => (((Finset.univ : Finset (Fin 45)).powersetCard k).filter fun T =>
      (∑ i ∈ T, dot5 v (S i)) = 0).card
  have hfib_sum : ∀ v, fib v 0 + fib v 1 + fib v 2 + fib v 3 + fib v 4 = 45 := fun v => by
    have hcs := (card_and_sum_of_fibers (fun i : Fin 45 => dot5 v (S i)) Finset.univ).1
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hcs
    exact hcs.symm
  have hlb : 31 * 472887 ≤
      ∑ v ∈ projFuncs5, (1000 * Zk v 1 + 86 * Zk v 2 + 16 * Zk v 3 + 4 * Zk v 4 + Zk v 5 +
        97 * (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
          fib v 3 * fib v 3 + fib v 4 * fib v 4)) := by
    calc 31 * 472887 = ∑ _v ∈ projFuncs5, 472887 := by rw [Finset.sum_const, card_projFuncs5]; rfl
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
        have hz := card_zeroSum_all_eq_form (fun i : Fin 45 => dot5 v (S i))
          (hfibc v hv 0) (hfibc v hv 1) (hfibc v hv 2) (hfibc v hv 3) (hfibc v hv 4)
        dsimp only [Zk, fib]
        rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1]
        exact p5Score45_ge (hfib_sum v) (hfib0 v hv) (hfibc v hv 1) (hfibc v hv 2)
          (hfibc v hv 3) (hfibc v hv 4)
  have hS2 : ∑ v ∈ projFuncs5, (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
      fib v 3 * fib v 3 + fib v 4 * fib v 4) ≤ 16575 := by
    rw [parseval_sum_eq S]
    have hsum45 : ∑ x ∈ (Finset.univ : Finset (Fin 45)).image S,
        (Finset.univ.filter fun i : Fin 45 => S i = x).card = 45 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := S) (s := (Finset.univ : Finset (Fin 45)))
        (t := (Finset.univ : Finset (Fin 45)).image S) (fun i _ => Finset.mem_image_of_mem S (Finset.mem_univ i))
      simpa using h.symm
    have h177 := sum_sq_le_177_of_sum_45 ((Finset.univ : Finset (Fin 45)).image S)
      (fun x => (Finset.univ.filter fun i : Fin 45 => S i = x).card) hsum45 (fun x _ => hmult x)
    omega
  have hsplit : (∑ v ∈ projFuncs5, (1000 * Zk v 1 + 86 * Zk v 2 + 16 * Zk v 3 + 4 * Zk v 4 + Zk v 5 +
      97 * (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
        fib v 3 * fib v 3 + fib v 4 * fib v 4))) =
      1000 * (∑ v ∈ projFuncs5, Zk v 1) + 86 * (∑ v ∈ projFuncs5, Zk v 2) +
      16 * (∑ v ∈ projFuncs5, Zk v 3) + 4 * (∑ v ∈ projFuncs5, Zk v 4) +
      (∑ v ∈ projFuncs5, Zk v 5) +
      97 * (∑ v ∈ projFuncs5, (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
        fib v 3 * fib v 3 + fib v 4 * fib v 4)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, double_count_Zk S hno (k := 1) (by omega) (by omega),
      double_count_Zk S hno (k := 2) (by omega) (by omega),
      double_count_Zk S hno (k := 3) (by omega) (by omega),
      double_count_Zk S hno (k := 4) (by omega) (by omega),
      double_count_Zk S hno (k := 5) (by omega) (by omega)] at hlb
  have hc1 : (45 : ℕ).choose 1 = 45 := by decide
  have hc2 : (45 : ℕ).choose 2 = 990 := by decide
  have hc3 : (45 : ℕ).choose 3 = 14190 := by decide
  have hc4 : (45 : ℕ).choose 4 = 148995 := by decide
  have hc5 : (45 : ℕ).choose 5 = 1221759 := by decide
  rw [hc1, hc2, hc3, hc4, hc5] at hlb
  omega

theorem sLeConstant_five_6_le_40 : sLeConstant 6 (Fin 3 → ZMod 5) ≤ 40 := by
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  obtain ⟨hmult, hfib0, hfibc⟩ := fiber_caps_of_no_zeroSum (L := 6) (by omega) S hno
  let fib : (Fin 3 → ZMod 5) → ZMod 5 → ℕ :=
    fun v c => (Finset.univ.filter fun i : Fin 40 => dot5 v (S i) = c).card
  let Zk : (Fin 3 → ZMod 5) → ℕ → ℕ :=
    fun v k => (((Finset.univ : Finset (Fin 40)).powersetCard k).filter fun T =>
      (∑ i ∈ T, dot5 v (S i)) = 0).card
  have hfib_sum : ∀ v, fib v 0 + fib v 1 + fib v 2 + fib v 3 + fib v 4 = 40 := fun v => by
    have hcs := (card_and_sum_of_fibers (fun i : Fin 40 => dot5 v (S i)) Finset.univ).1
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hcs
    exact hcs.symm
  have hlb : 31 * 1924242 ≤
      ∑ v ∈ projFuncs5, (5000 * Zk v 1 + 410 * Zk v 2 + 48 * Zk v 3 + 17 * Zk v 4 + 4 * Zk v 5 + Zk v 6 +
        401 * (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
          fib v 3 * fib v 3 + fib v 4 * fib v 4)) := by
    calc 31 * 1924242 = ∑ _v ∈ projFuncs5, 1924242 := by rw [Finset.sum_const, card_projFuncs5]; rfl
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
        have hz := card_zeroSum_all_eq_form (fun i : Fin 40 => dot5 v (S i))
          (hfibc v hv 0) (hfibc v hv 1) (hfibc v hv 2) (hfibc v hv 3) (hfibc v hv 4)
        dsimp only [Zk, fib]
        rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2]
        exact p5Score40_ge (hfib_sum v) (hfib0 v hv) (hfibc v hv 1) (hfibc v hv 2)
          (hfibc v hv 3) (hfibc v hv 4)
  have hS2 : ∑ v ∈ projFuncs5, (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
      fib v 3 * fib v 3 + fib v 4 * fib v 4) ≤ 13600 := by
    rw [parseval_sum_eq S]
    have hsum40 : ∑ x ∈ (Finset.univ : Finset (Fin 40)).image S,
        (Finset.univ.filter fun i : Fin 40 => S i = x).card = 40 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := S) (s := (Finset.univ : Finset (Fin 40)))
        (t := (Finset.univ : Finset (Fin 40)).image S) (fun i _ => Finset.mem_image_of_mem S (Finset.mem_univ i))
      simpa using h.symm
    have h160 : ∑ x ∈ (Finset.univ : Finset (Fin 40)).image S,
        ((Finset.univ.filter fun i : Fin 40 => S i = x).card) ^ 2 ≤ 160 := by
      calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin 40)).image S,
              4 * (Finset.univ.filter fun i : Fin 40 => S i = x).card :=
            Finset.sum_le_sum fun x _ => by have := hmult x; nlinarith
        _ = 4 * 40 := by rw [← Finset.mul_sum, hsum40]
        _ = 160 := by norm_num
    omega
  have hsplit : (∑ v ∈ projFuncs5, (5000 * Zk v 1 + 410 * Zk v 2 + 48 * Zk v 3 + 17 * Zk v 4 + 4 * Zk v 5 + Zk v 6 +
      401 * (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
        fib v 3 * fib v 3 + fib v 4 * fib v 4))) =
      5000 * (∑ v ∈ projFuncs5, Zk v 1) + 410 * (∑ v ∈ projFuncs5, Zk v 2) +
      48 * (∑ v ∈ projFuncs5, Zk v 3) + 17 * (∑ v ∈ projFuncs5, Zk v 4) +
      4 * (∑ v ∈ projFuncs5, Zk v 5) + (∑ v ∈ projFuncs5, Zk v 6) +
      401 * (∑ v ∈ projFuncs5, (fib v 0 * fib v 0 + fib v 1 * fib v 1 + fib v 2 * fib v 2 +
        fib v 3 * fib v 3 + fib v 4 * fib v 4)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, double_count_Zk S hno (k := 1) (by omega) (by omega),
      double_count_Zk S hno (k := 2) (by omega) (by omega),
      double_count_Zk S hno (k := 3) (by omega) (by omega),
      double_count_Zk S hno (k := 4) (by omega) (by omega),
      double_count_Zk S hno (k := 5) (by omega) (by omega),
      double_count_Zk S hno (k := 6) (by omega) (by omega)] at hlb
  have hc1 : (40 : ℕ).choose 1 = 40 := by decide
  have hc2 : (40 : ℕ).choose 2 = 780 := by decide
  have hc3 : (40 : ℕ).choose 3 = 9880 := by decide
  have hc4 : (40 : ℕ).choose 4 = 91390 := by decide
  have hc5 : (40 : ℕ).choose 5 = 658008 := by decide
  have hc6 : (40 : ℕ).choose 6 = 3838380 := by decide
  rw [hc1, hc2, hc3, hc4, hc5, hc6] at hlb
  omega

theorem kDavenport_five_linear_15 :
    ∀ k : ℕ, 1 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + 15 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hD1 : kDavenport 1 (Fin 3 → ZMod 5) ≤ 13 := by
    rw [← davenportConstant_eq_kDavenport_one, davenportConstant_prime 5]
  have hD2 : kDavenport 2 (Fin 3 → ZMod 5) ≤ 20 := by
    have h := kDavenport_two_le 5 (by omega); norm_num at h; exact h
  have hD3 : kDavenport 3 (Fin 3 → ZMod 5) ≤ 27 := by
    have h := kDavenport_bsp_iter 5 (by omega) 1; norm_num at h; exact h
  have hD4 : kDavenport 4 (Fin 3 → ZMod 5) ≤ 34 := by
    have h := kDavenport_bsp_iter 5 (by omega) 2; norm_num at h; exact h
  have hD5 : kDavenport 5 (Fin 3 → ZMod 5) ≤ 40 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 5) (k := 4) (L := 6) (B := 40)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_five_6_le_40
    exact h.trans (by omega)
  have hge5 : ∀ k : ℕ, 5 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + 15 :=
    kDavenport_linear_of_base (G := Fin 3 → ZMod 5) (k₀ := 5) (p := 5) (A := 15) (B := 45)
      (sLeConstant_set_nonempty_zmod_cube le_rfl) hD5 etaConstant_five_le_45 (by omega)
  intro k hk
  by_cases h5 : 5 ≤ k
  · exact hge5 k h5
  · interval_cases k <;> omega

end MainPrimeFive

end DavenportC53
