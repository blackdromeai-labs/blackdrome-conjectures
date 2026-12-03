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

public import Blackdrome.Statements.OEIS_A295475_1
import Blackdrome.Statements.OEIS_A295475_1

open Nat Finset

lemma floor_t (r q c d : ℕ) (h : c * d = 180) (hd : 0 < d) :
    c * r / q = (180 * r / q) / d := by
  rw [Nat.div_div_eq_div_mul, ← h]
  have : c * d * r = (c * r) * d := by ring
  rw [this, Nat.mul_div_mul_right _ _ hd]

lemma shift (c r k q : ℕ) (hq : 0 < q) : c * (r + q * k) / q = c * r / q + c * k := by
  have : c * (r + q * k) = c * r + (c * k) * q := by ring
  rw [this, Nat.add_mul_div_right _ _ hq]

set_option maxRecDepth 20000 in
lemma tab_even : ∀ t < 180, t/18 + t/20 + t/45 ≤ t/9 + t/60 := by decide

set_option maxRecDepth 20000 in
lemma tab_odd : ∀ t < 180, t/18 + t/10 + t/45 + t/60 ≤ t/9 + t/30 + t/20 := by decide

lemma key_even (m q : ℕ) (hq : 0 < q) :
    10 * m / q + 9 * m / q + 4 * m / q ≤ 20 * m / q + 3 * m / q := by
  obtain ⟨r, k, hr, rfl⟩ : ∃ r k, r < q ∧ m = r + q * k :=
    ⟨m % q, m / q, Nat.mod_lt _ hq, (Nat.mod_add_div m q).symm⟩
  simp only [shift _ _ _ _ hq]
  have ht : 180 * r / q < 180 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  rw [floor_t r q 10 18 rfl (by norm_num), floor_t r q 9 20 rfl (by norm_num),
    floor_t r q 4 45 rfl (by norm_num), floor_t r q 20 9 rfl (by norm_num),
    floor_t r q 3 60 rfl (by norm_num)]
  have := tab_even _ ht
  omega

lemma key_odd (n q : ℕ) (hq : 0 < q) :
    10 * n / (2*q) + 18 * n / (2*q) + 4 * n / (2*q) + 3 * n / (2*q)
      ≤ 20 * n / (2*q) + 6 * n / (2*q) + 9 * n / (2*q) := by
  have hq2 : 0 < 2 * q := by omega
  obtain ⟨r, k, hr, rfl⟩ : ∃ r k, r < 2*q ∧ n = r + (2*q) * k :=
    ⟨n % (2*q), n / (2*q), Nat.mod_lt _ hq2, (Nat.mod_add_div n (2*q)).symm⟩
  simp only [shift _ _ _ _ hq2]
  have ht : 180 * r / (2*q) < 180 := by
    rw [Nat.div_lt_iff_lt_mul hq2]; omega
  rw [floor_t r (2*q) 10 18 rfl (by norm_num), floor_t r (2*q) 18 10 rfl (by norm_num),
    floor_t r (2*q) 4 45 rfl (by norm_num), floor_t r (2*q) 3 60 rfl (by norm_num),
    floor_t r (2*q) 20 9 rfl (by norm_num), floor_t r (2*q) 6 30 rfl (by norm_num),
    floor_t r (2*q) 9 20 rfl (by norm_num)]
  have := tab_odd _ ht
  omega

lemma fac_sum (p n b : ℕ) (hp : p.Prime) (h : n < b) :
    (n !).factorization p = ∑ i ∈ Ico 1 b, n / p ^ i :=
  Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma even_dvd (m : ℕ) :
    (10*m)! * (9*m)! * (4*m)! ∣ (20*m)! * (3*m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  rw [fac_sum p (10*m) (20*m+1) hp (by omega), fac_sum p (9*m) (20*m+1) hp (by omega),
    fac_sum p (4*m) (20*m+1) hp (by omega), fac_sum p (20*m) (20*m+1) hp (by omega),
    fac_sum p (3*m) (20*m+1) hp (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact key_even m _ (pow_pos hp.pos _)

lemma odd_dvd (m a b n : ℕ) (hn : n = 2*m+1) (ha : a = 3*m+1) (hb : b = 9*m+4) :
    (5*n)! * (2*b+1)! * (2*n)! * a ! ∣ 2^(6*n) * (10*n)! * (2*a+1)! * b ! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  by_cases h2 : p = 2
  · subst h2
    have step : ∀ k, ((2*k+1)!).factorization 2 = (k !).factorization 2 + k := by
      intro k
      have h1 : ((2*k+1)!).factorization 2 = ((2*k)!).factorization 2 := by
        rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (by positivity),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k+1),
          zero_add]
      rw [h1, Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
        padicValNat_factorial_mul]
    have dbl : ∀ k, ((2*k)!).factorization 2 = (k !).factorization 2 + k := by
      intro k
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
        padicValNat_factorial_mul]
    have small : ((2*n)!).factorization 2 ≤ 2*n := by
      rw [Nat.factorization_def _ Nat.prime_two]
      have := sub_one_mul_padicValNat_factorial (p := 2) (2*n)
      omega
    have h10 : 10 * n = 2 * (5*n) := by ring
    rw [step b, step a, h10, dbl (5*n), Nat.factorization_pow, Finsupp.smul_apply,
      Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul]
    omega
  · have hpow : (2^(6*n)).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      have := hp.dvd_of_dvd_pow h
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    rw [hpow, zero_add]
    set B := 20*n+20 with hB
    rw [fac_sum p (5*n) B hp (by omega), fac_sum p (2*b+1) B hp (by omega),
      fac_sum p (2*n) B hp (by omega), fac_sum p a B hp (by omega),
      fac_sum p (10*n) B hp (by omega), fac_sum p (2*a+1) B hp (by omega),
      fac_sum p b B hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hodd : Odd (p^i) := (hp.odd_of_ne_two h2).pow
    have hq : 0 < p^i := pow_pos hp.pos _
    generalize p^i = q at hodd hq ⊢
    have half : ∀ c x : ℕ, 2*x+1 = c → x / q = c / (2*q) := by
      intro c x hx
      have h1 : c / 2 = x := by omega
      rw [← Nat.div_div_eq_div_mul, h1]
    have dbl : ∀ c : ℕ, c / q = 2 * c / (2*q) := by
      intro c
      rw [Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    have e1 : a / q = 3 * n / (2*q) := half _ _ (by omega)
    have e2 : b / q = 9 * n / (2*q) := half _ _ (by omega)
    have e3 : (2*a+1) / q = 6 * n / (2*q) := by
      rw [dbl]; congr 1; omega
    have e4 : (2*b+1) / q = 18 * n / (2*q) := by
      rw [dbl]; congr 1; omega
    have e5 : 5 * n / q = 10 * n / (2*q) := by
      rw [dbl]; congr 1; omega
    have e6 : 2 * n / q = 4 * n / (2*q) := by
      rw [dbl]; congr 1; omega
    have e7 : 10 * n / q = 20 * n / (2*q) := by
      rw [dbl]; congr 1; omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    exact key_odd n q hq

lemma fact_nat (k : ℕ) (x : ℝ) (h : x = k) : OeisA295475.fact x = (k ! : ℝ) := by
  subst h
  exact Real.Gamma_nat_eq_factorial k

lemma fact_half (k : ℕ) (x : ℝ) (h : x = (2*k+1 : ℝ)/2) :
    OeisA295475.fact x = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*k+1) * (k ! : ℝ)) := by
  have h1 : x + 1 = (k:ℝ) + 1 + 1/2 := by rw [h]; ring
  unfold OeisA295475.fact
  rw [h1, Real.Gamma_nat_add_one_add_half]
  have h2 : (2*k+1)! = (2*k+1)‼ * (2^k * k !) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  rw [h2]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

public theorem solution : type_of% @_root_.OeisA295475.a_div2_integer := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨z, hz⟩ := even_dvd m
    refine ⟨(z : ℤ), ?_⟩
    rw [fact_nat (20*m) _ (by push_cast; ring), fact_nat (3*m) _ (by push_cast; ring),
      fact_nat (10*m) _ (by push_cast; ring), fact_nat (9*m) _ (by push_cast; ring),
      fact_nat (4*m) _ (by push_cast; ring)]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun t : ℕ => (t : ℝ)) hz
    push_cast at this ⊢
    rw [this]; ring
  · obtain ⟨z, hz⟩ := odd_dvd m (3*m+1) (9*m+4) (2*m+1) rfl rfl rfl
    refine ⟨(z : ℤ), ?_⟩
    rw [fact_nat (10*(2*m+1)) _ (by push_cast; ring),
      fact_half (3*m+1) _ (by push_cast; ring),
      fact_nat (5*(2*m+1)) _ (by push_cast; ring),
      fact_half (9*m+4) _ (by push_cast; ring),
      fact_nat (2*(2*m+1)) _ (by push_cast; ring)]
    have hs : Real.sqrt Real.pi ≠ 0 := by positivity
    have hpow : (2:ℝ)^(2*(9*m+4)+1) = 2^(6*(2*m+1)) * 2^(2*(3*m+1)+1) := by
      rw [← pow_add]; congr 1; omega
    have := congrArg (fun t : ℕ => (t : ℝ)) hz
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [hpow]
    push_cast
    field_simp
    linear_combination this
