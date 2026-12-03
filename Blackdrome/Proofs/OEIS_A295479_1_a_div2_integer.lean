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
module

public import Blackdrome.Statements.OEIS_A295479_1
import Blackdrome.Statements.OEIS_A295479_1

open Nat Finset

lemma key_even (k : ℕ) :
    k/14 + k/21 + k/24 + k/84 ≤ k/7 + k/42 + k/168 := by
  have h : ∀ r < 168, r/14 + r/21 + r/24 + r/84 ≤ r/7 + r/42 + r/168 := by decide +kernel
  have e : ∀ d c, d * c = 168 → 0 < d → k/d = (k%168)/d + c*(k/168) := by
    intro d c hdc hd
    conv_lhs => rw [← Nat.mod_add_div k 168, ← hdc, mul_assoc, Nat.add_mul_div_left _ _ hd, hdc]
  have := h (k % 168) (Nat.mod_lt _ (by norm_num))
  rw [e 14 12 rfl (by norm_num), e 21 8 rfl (by norm_num), e 24 7 rfl (by norm_num),
    e 84 2 rfl (by norm_num), e 7 24 rfl (by norm_num), e 42 4 rfl (by norm_num)]
  omega

lemma key_odd : ∀ K < 168, K/14 + K/21 + K/12 ≤ K/7 + K/42 + K/24 := by decide +kernel

lemma div_red (c a d m q : ℕ) (h : a * d = c) (hd : 0 < d) :
    (c * m / q) / d = a * m / q := by
  rw [Nat.div_div_eq_div_mul, ← h, mul_comm a d, mul_assoc, mul_comm q d,
    Nat.mul_div_mul_left _ _ hd]

lemma floor_even (m q : ℕ) :
    12*m/q + 8*m/q + 7*m/q + 2*m/q ≤ 24*m/q + 4*m/q + m/q := by
  have := key_even (168 * m / q)
  rw [div_red 168 12 14 m q (by norm_num) (by norm_num),
    div_red 168 8 21 m q (by norm_num) (by norm_num),
    div_red 168 7 24 m q (by norm_num) (by norm_num),
    div_red 168 2 84 m q (by norm_num) (by norm_num),
    div_red 168 24 7 m q (by norm_num) (by norm_num),
    div_red 168 4 42 m q (by norm_num) (by norm_num),
    div_red 168 1 168 m q (by norm_num) (by norm_num), one_mul] at this
  exact this

lemma floor_odd (k q : ℕ) (hq : q % 2 = 1) :
    6*(2*k+1)/q + 4*(2*k+1)/q + 7*(2*k+1)/q + k/q
      ≤ 12*(2*k+1)/q + 2*(2*k+1)/q + (7*k+3)/q := by
  have hq0 : 0 < q := by omega
  obtain ⟨s, t, hs, hn⟩ : ∃ s t, s < 2*q ∧ 2*k+1 = s + (2*q)*t :=
    ⟨(2*k+1) % (2*q), (2*k+1) / (2*q), Nat.mod_lt _ (by omega),
      (Nat.mod_add_div _ _).symm⟩
  obtain ⟨j, hj⟩ : ∃ j, s = 2*j+1 := by
    refine ⟨s/2, ?_⟩
    have h2 : (2*q*t) % 2 = 0 := by rw [mul_assoc]; omega
    omega
  have hk : k = j + q*t := by
    have : 2*q*t = 2*(q*t) := by ring
    omega
  have lin : ∀ a, a*(2*k+1)/q = a*s/q + 2*a*t := by
    intro a
    rw [hn, show a*(s + 2*q*t) = a*s + q*(2*a*t) by ring, Nat.add_mul_div_left _ _ hq0]
  have h1 : k/q = t := by
    rw [hk, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (7*k+3)/q = 7*s/(2*q) + 7*t := by
    rw [hk, show 7*(j+q*t)+3 = (7*j+3) + q*(7*t) by ring, Nat.add_mul_div_left _ _ hq0]
    congr 1
    have e : 7*s = 2*(7*j+3) + 1 := by omega
    rw [← Nat.div_div_eq_div_mul, e]
    congr 1
    omega
  have hK : 84*s/q < 168 := by
    rw [Nat.div_lt_iff_lt_mul hq0]; omega
  have := key_odd _ hK
  have h7 : (84*s/q)/24 = 7*s/(2*q) := by
    rw [Nat.div_div_eq_div_mul, show 84*s = 12*(7*s) by ring,
      show q*24 = 12*(2*q) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [div_red 84 6 14 s q (by norm_num) (by norm_num),
    div_red 84 4 21 s q (by norm_num) (by norm_num),
    div_red 84 7 12 s q (by norm_num) (by norm_num),
    div_red 84 12 7 s q (by norm_num) (by norm_num),
    div_red 84 2 42 s q (by norm_num) (by norm_num), h7] at this
  rw [lin, lin, lin, lin, lin, h1, h2]
  omega

lemma dvd_even (m : ℕ) :
    (12*m)! * (8*m)! * (7*m)! * (2*m)! ∣ (24*m)! * (4*m)! * m ! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, or_self,
    not_false_eq_true, Finsupp.coe_add, Pi.add_apply]
  have L : ∀ a, a ≤ 24*m → (a !).factorization p = ∑ i ∈ Ico 1 (24*m+1), a / p^i := by
    intro a ha
    exact Nat.factorization_factorial hp
      (Nat.lt_succ_of_le (le_trans (Nat.log_le_self _ _) ha))
  rw [L (12*m) (by omega), L (8*m) (by omega), L (7*m) (by omega), L (2*m) (by omega),
    L (24*m) (by omega), L (4*m) (by omega), L m (by omega)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => floor_even m (p^i)

lemma dvd_odd (k : ℕ) :
    (6*(2*k+1))! * (4*(2*k+1))! * (7*(2*k+1))! * k ! ∣
      2^(6*(2*k+1)) * (12*(2*k+1))! * (2*(2*k+1))! * (7*k+3)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, or_self,
    not_false_eq_true, Finsupp.coe_add, Pi.add_apply, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
    false_and]
  by_cases h2 : p = 2
  · subst h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have dbl : ∀ a, ((2*a)!).factorization 2 = (a !).factorization 2 + a := by
      intro a
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
      exact padicValNat_factorial_mul a
    have a1 := dbl (6*(2*k+1))
    rw [show 2*(6*(2*k+1)) = 12*(2*k+1) by ring] at a1
    have a2 := dbl (2*(2*k+1))
    rw [show 2*(2*(2*k+1)) = 4*(2*k+1) by ring] at a2
    have a3 : ((7*(2*k+1))!).factorization 2 ≤ 7*(2*k+1) := by
      have := Nat.factorization_factorial_le_div_pred Nat.prime_two (7*(2*k+1))
      simpa using this
    have a4 : (k !).factorization 2 ≤ ((7*k+3)!).factorization 2 :=
      (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2
        (Nat.factorial_dvd_factorial (by omega)) 2
    omega
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    have L : ∀ a, a ≤ 12*(2*k+1) →
        (a !).factorization p = ∑ i ∈ Ico 1 (12*(2*k+1)+1), a / p^i := by
      intro a ha
      exact Nat.factorization_factorial hp
        (Nat.lt_succ_of_le (le_trans (Nat.log_le_self _ _) ha))
    rw [L (6*(2*k+1)) (by omega), L (4*(2*k+1)) (by omega), L (7*(2*k+1)) (by omega),
      L k (by omega), L (12*(2*k+1)) (by omega), L (2*(2*k+1)) (by omega),
      L (7*k+3) (by omega)]
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => floor_odd k (p^i) ?_
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 hodd).pow)

lemma fact_nat (a : ℕ) (x : ℝ) (h : x = a) : OeisA295479.fact x = (a ! : ℝ) := by
  rw [h, OeisA295479.fact, Real.Gamma_nat_eq_factorial]

lemma fact_half (m : ℕ) (x : ℝ) (h : x = (2*m+1 : ℕ)/2) :
    OeisA295479.fact x = ((2*m+1)! : ℝ) * Real.sqrt Real.pi / (2^(m+1) * (2^m * m !)) := by
  have e : x + 1 = ((m+1 : ℕ) : ℝ) + 1/2 := by rw [h]; push_cast; ring
  rw [OeisA295479.fact, e, Real.Gamma_nat_add_half]
  have d : (2*m+1)! = (2*m+1)‼ * (2^m * m !) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  rw [show 2*(m+1)-1 = 2*m+1 by omega, d]
  push_cast
  have : (m ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma alg (a12 a2 a6 a4 n7 nn k j s p1 p2 q1 q2 R c : ℝ)
    (h6 : a6 ≠ 0) (h4 : a4 ≠ 0) (h7 : n7 ≠ 0) (hn : nn ≠ 0) (hk : k ≠ 0) (hj : j ≠ 0)
    (hs : s ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0)
    (hpow : q1 * q2 = R * (p1 * p2))
    (h : a6 * a4 * n7 * k * c = R * a12 * a2 * j) :
    a12 * a2 * (nn * s / (p1 * (p2 * k))) / (a6 * a4 * (n7 * s / (q1 * (q2 * j))) * nn) = c := by
  have hd : a6 * a4 * (n7 * s / (q1 * (q2 * j))) * nn ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h6 h4)
      (div_ne_zero (mul_ne_zero h7 hs) (mul_ne_zero hq1 (mul_ne_zero hq2 hj)))) hn
  rw [div_eq_iff hd]
  field_simp
  linear_combination (a12 * a2 * j) * hpow - (p1 * p2) * h

public theorem solution : type_of% @_root_.OeisA295479.a_div2_integer := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨c, hc⟩ := dvd_even m
    refine ⟨(c : ℤ), ?_⟩
    rw [fact_nat (24*m) _ (by push_cast; ring), fact_nat (4*m) _ (by push_cast; ring),
      fact_nat m _ (by push_cast; ring), fact_nat (12*m) _ (by push_cast; ring),
      fact_nat (8*m) _ (by push_cast; ring), fact_nat (7*m) _ (by push_cast; ring),
      fact_nat (2*m) _ (by push_cast; ring)]
    rw [div_eq_iff (by positivity)]
    have h := congrArg (fun x : ℕ => (x : ℝ)) hc
    simp only [Nat.cast_mul] at h
    rw [Int.cast_natCast]
    linear_combination h
  · obtain ⟨c, hc⟩ := dvd_odd m
    refine ⟨(c : ℤ), ?_⟩
    rw [fact_nat (12*(2*m+1)) _ (by push_cast; ring),
      fact_nat (2*(2*m+1)) _ (by push_cast; ring),
      fact_half m _ (by push_cast; ring), fact_nat (6*(2*m+1)) _ (by push_cast; ring),
      fact_nat (4*(2*m+1)) _ (by push_cast; ring),
      fact_half (7*m+3) _ (by push_cast; ring),
      fact_nat (2*m+1) _ (by push_cast; ring)]
    rw [show 2*(7*m+3)+1 = 7*(2*m+1) by ring]
    have h := congrArg (fun x : ℕ => (x : ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [Int.cast_natCast]
    have hpow : (2:ℝ)^(7*m+3+1) * 2^(7*m+3) = 2^(6*(2*m+1)) * (2^(m+1) * 2^m) := by
      simp only [← pow_add]; congr 1; omega
    refine alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpow h.symm
    all_goals first
      | exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      | exact pow_ne_zero _ two_ne_zero
      | exact (Real.sqrt_pos.2 Real.pi_pos).ne'
