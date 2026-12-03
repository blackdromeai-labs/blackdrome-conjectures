/-
Copyright 2026 Blackdrome AI Labs.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Blackdrome.Statements.OEIS_A295481_1

open Nat

lemma red (q m c d : ℕ) (hd : c * d = 72) :
    c * m / q = c * (m / q) + (72 * (m % q) / q) / d := by
  rcases Nat.eq_zero_or_pos q with h | hq
  · subst h; simp
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h1 : (72 * (m % q) / q) / d = c * (m % q) / q := by
    rw [Nat.div_div_eq_div_mul, ← hd, show c * d * (m % q) = d * (c * (m % q)) by ring, mul_comm q d]
    exact Nat.mul_div_mul_left _ _ hd0
  rw [h1]
  conv_lhs => rw [← Nat.div_add_mod m q]
  rw [show c * (q * (m / q) + m % q) = c * (m % q) + q * (c * (m / q)) by ring,
    Nat.add_mul_div_left _ _ hq, add_comm]

lemma tabEven : ∀ k < 72, k/6 + k/8 + k/9 + k/36 ≤ k/3 + k/18 + k/24 := by decide

lemma tabOdd : ∀ k < 72, k/6 + k/9 + k/36 + k/4 + k/24 ≤ k/3 + k/18 + k/12 + k/8 := by decide

lemma floorEven (q m : ℕ) :
    12*m/q + 9*m/q + 8*m/q + 2*m/q ≤ 24*m/q + 4*m/q + 3*m/q := by
  rcases Nat.eq_zero_or_pos q with h | hq
  · subst h; simp
  have hk : 72 * (m % q) / q < 72 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hq) (by norm_num)
  rw [red q m 12 6 rfl, red q m 9 8 rfl, red q m 8 9 rfl, red q m 2 36 rfl,
    red q m 24 3 rfl, red q m 4 18 rfl, red q m 3 24 rfl]
  generalize 72 * (m % q) / q = k at hk ⊢
  generalize m / q = t
  have h := tabEven k hk
  generalize k / 36 = a36 at h ⊢
  generalize k / 24 = a24 at h ⊢
  generalize k / 18 = a18 at h ⊢
  generalize k / 3 = a3 at h ⊢
  generalize k / 6 = a6 at h ⊢
  generalize k / 8 = a8 at h ⊢
  generalize k / 9 = a9 at h ⊢
  omega

lemma floorOdd (q m : ℕ) :
    12*m/q + 8*m/q + 2*m/q + 18*m/q + 3*m/q ≤ 24*m/q + 4*m/q + 6*m/q + 9*m/q := by
  rcases Nat.eq_zero_or_pos q with h | hq
  · subst h; simp
  have hk : 72 * (m % q) / q < 72 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hq) (by norm_num)
  rw [red q m 12 6 rfl, red q m 8 9 rfl, red q m 2 36 rfl, red q m 18 4 rfl, red q m 3 24 rfl,
    red q m 24 3 rfl, red q m 4 18 rfl, red q m 6 12 rfl, red q m 9 8 rfl]
  generalize 72 * (m % q) / q = k at hk ⊢
  generalize m / q = t
  have h := tabOdd k hk
  generalize k / 36 = a36 at h ⊢
  generalize k / 24 = a24 at h ⊢
  generalize k / 18 = a18 at h ⊢
  generalize k / 12 = a12 at h ⊢
  generalize k / 3 = a3 at h ⊢
  generalize k / 4 = a4 at h ⊢
  generalize k / 6 = a6 at h ⊢
  generalize k / 8 = a8 at h ⊢
  generalize k / 9 = a9 at h ⊢
  omega

lemma dvdEven (m : ℕ) :
    (12*m)! * (9*m)! * (8*m)! * (2*m)! ∣ (24*m)! * (4*m)! * (3*m)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have := Fact.mk hp
  simp only [Nat.factorization_def _ hp]
  repeat rw [padicValNat.mul (by positivity) (by positivity)]
  set b := Nat.log p (24*m) + 1 with hb
  have key : ∀ k, k ≤ 24*m → padicValNat p k ! = ∑ i ∈ Finset.Ico 1 b, k / p^i := by
    intro k hk
    exact padicValNat_factorial (Nat.lt_succ_of_le (Nat.log_mono_right hk))
  rw [key (12*m) (by omega), key (9*m) (by omega), key (8*m) (by omega), key (2*m) (by omega),
    key (24*m) (by omega), key (4*m) (by omega), key (3*m) (by omega)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => floorEven (p^i) m

lemma dvdOdd (m : ℕ) :
    (12*m+6)! * (8*m+4)! * (2*m+1)! * (18*m+9)! * (3*m+1)! ∣
      (24*m+12)! * (4*m+2)! * (6*m+3)! * (9*m+4)! * 2^(12*m+6) := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have := Fact.mk hp
  simp only [Nat.factorization_def _ hp]
  repeat rw [padicValNat.mul (by positivity) (by positivity)]
  rcases hp.eq_two_or_odd with h2 | hodd
  · subst h2
    rw [padicValNat.prime_pow]
    have dbl : ∀ k, padicValNat 2 (2*k)! = padicValNat 2 k ! + k :=
      fun k => padicValNat_factorial_mul k
    have dbl1 : ∀ k, padicValNat 2 (2*k+1)! = padicValNat 2 k ! + k := by
      intro k
      rw [padicValNat_factorial_mul_add k (by norm_num : 1 < 2), dbl]
    have e1 : padicValNat 2 (24*m+12)! = padicValNat 2 (12*m+6)! + (12*m+6) := by
      rw [show 24*m+12 = 2*(12*m+6) by ring, dbl]
    have e2 : padicValNat 2 (8*m+4)! = padicValNat 2 (4*m+2)! + (4*m+2) := by
      rw [show 8*m+4 = 2*(4*m+2) by ring, dbl]
    have e3 : padicValNat 2 (6*m+3)! = padicValNat 2 (3*m+1)! + (3*m+1) := by
      rw [show 6*m+3 = 2*(3*m+1)+1 by ring, dbl1]
    have e4 : padicValNat 2 (18*m+9)! = padicValNat 2 (9*m+4)! + (9*m+4) := by
      rw [show 18*m+9 = 2*(9*m+4)+1 by ring, dbl1]
    have e5 : padicValNat 2 (2*m+1)! ≤ 2*m+1 := by
      have := sub_one_mul_padicValNat_factorial (p := 2) (2*m+1)
      omega
    omega
  · have h0 : padicValNat p (2^(12*m+6)) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
      omega
    rw [h0, add_zero]
    set b := Nat.log p (24*m+12) + 1 with hb
    have key : ∀ k, k ≤ 24*m+12 → padicValNat p k ! = ∑ i ∈ Finset.Ico 1 b, k / p^i := by
      intro k hk
      exact padicValNat_factorial (Nat.lt_succ_of_le (Nat.log_mono_right hk))
    rw [key (12*m+6) (by omega), key (8*m+4) (by omega), key (2*m+1) (by omega),
      key (18*m+9) (by omega), key (3*m+1) (by omega), key (24*m+12) (by omega),
      key (4*m+2) (by omega), key (6*m+3) (by omega), key (9*m+4) (by omega)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hq : p^i % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; rfl
    have half : ∀ a : ℕ, a / p^i = 2*a / (2*p^i) := fun a =>
      (Nat.mul_div_mul_left _ _ (by norm_num)).symm
    have half' : ∀ a : ℕ, (2*a) / (2*p^i) = (2*a+1) / (2*p^i) := by
      intro a
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have h9 : (9*m+4) / p^i = 9*(2*m+1) / (2*p^i) := by
      rw [half, half']; congr 1; ring
    have h3 : (3*m+1) / p^i = 3*(2*m+1) / (2*p^i) := by
      rw [half, half']; congr 1; ring
    have hc : ∀ c a : ℕ, a = c * (2*m+1) → a / p^i = (2*c)*(2*m+1)/(2*p^i) := by
      intro c a h
      rw [half, h, mul_assoc]
    rw [h9, h3, hc 6 (12*m+6) (by ring), hc 4 (8*m+4) (by ring), hc 1 (2*m+1) (by ring),
      hc 9 (18*m+9) (by ring), hc 12 (24*m+12) (by ring), hc 2 (4*m+2) (by ring),
      hc 3 (6*m+3) (by ring)]
    simp only [Nat.reduceMul]
    exact floorOdd (2*p^i) (2*m+1)

lemma gamma_half (k : ℕ) :
    Real.Gamma (k + 1/2) = (2*k)! * Real.sqrt Real.pi / (4^k * k !) := by
  induction k with
  | zero => simp [← Real.Gamma_one_half_eq]
  | succ k ih =>
    rw [show ((k+1 : ℕ) : ℝ) + 1/2 = ((k : ℝ) + 1/2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih,
      show 2*(k+1) = (2*k+1)+1 by ring, Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k),
      Nat.factorial_succ k]
    push_cast
    field_simp
    ring

lemma fact_nat (k : ℕ) (x : ℝ) (h : x = k) : OeisA295481.fact x = k ! := by
  rw [h]; exact Real.Gamma_nat_eq_factorial k

theorem solution : type_of% @_root_.OeisA295481.a_div2_integer := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨z, hz⟩ := dvdEven m
    refine ⟨z, ?_⟩
    rw [fact_nat (24*m) _ (by push_cast; ring), fact_nat (4*m) _ (by push_cast; ring),
      fact_nat (3*m) (3 * ((2*m : ℕ) : ℝ)/2) (by push_cast; ring),
      fact_nat (12*m) (6 * ((2*m : ℕ) : ℝ)) (by push_cast; ring),
      fact_nat (9*m) (9 * ((2*m : ℕ) : ℝ)/2) (by push_cast; ring),
      fact_nat (8*m) (4 * ((2*m : ℕ) : ℝ)) (by push_cast; ring),
      fact_nat (2*m) ((2*m : ℕ) : ℝ) rfl]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun k : ℕ => (k : ℝ)) hz
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨z, hz⟩ := dvdOdd m
    refine ⟨z, ?_⟩
    have g1 : OeisA295481.fact (3 * ((2*m+1 : ℕ) : ℝ)/2)
        = (6*m+4)! * Real.sqrt Real.pi / (4^(3*m+2) * (3*m+2)!) := by
      unfold OeisA295481.fact
      rw [show 3 * ((2*m+1 : ℕ) : ℝ)/2 + 1 = ((3*m+2 : ℕ) : ℝ) + 1/2 by push_cast; ring,
        gamma_half, show 2*(3*m+2) = 6*m+4 by ring]
    have g2 : OeisA295481.fact (9 * ((2*m+1 : ℕ) : ℝ)/2)
        = (18*m+10)! * Real.sqrt Real.pi / (4^(9*m+5) * (9*m+5)!) := by
      unfold OeisA295481.fact
      rw [show 9 * ((2*m+1 : ℕ) : ℝ)/2 + 1 = ((9*m+5 : ℕ) : ℝ) + 1/2 by push_cast; ring,
        gamma_half, show 2*(9*m+5) = 18*m+10 by ring]
    rw [g1, g2, fact_nat (24*m+12) _ (by push_cast; ring), fact_nat (4*m+2) _ (by push_cast; ring),
      fact_nat (12*m+6) (6 * ((2*m+1 : ℕ) : ℝ)) (by push_cast; ring),
      fact_nat (8*m+4) (4 * ((2*m+1 : ℕ) : ℝ)) (by push_cast; ring),
      fact_nat (2*m+1) ((2*m+1 : ℕ) : ℝ) rfl]
    have hs : Real.sqrt Real.pi ≠ 0 := by positivity
    have a1 : (6*m+4)! = 2 * (3*m+2) * (6*m+3)! := by
      rw [show 6*m+4 = (6*m+3)+1 by ring, Nat.factorial_succ]; ring
    have a2 : (3*m+2)! = (3*m+2) * (3*m+1)! := Nat.factorial_succ (3*m+1)
    have a3 : (18*m+10)! = 2 * (9*m+5) * (18*m+9)! := by
      rw [show 18*m+10 = (18*m+9)+1 by ring, Nat.factorial_succ]; ring
    have a4 : (9*m+5)! = (9*m+5) * (9*m+4)! := Nat.factorial_succ (9*m+4)
    have a5 : (4:ℝ)^(9*m+5) = 4^(3*m+2) * 2^(12*m+6) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [a1, a2, a3, a4, a5]
    have := congrArg (fun k : ℕ => (k : ℝ)) hz
    push_cast at this ⊢
    field_simp
    linear_combination this
