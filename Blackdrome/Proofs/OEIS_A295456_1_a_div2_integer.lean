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
import FormalConjecturesUtil
import Blackdrome.Statements.OEIS_A295456_1

open Nat

lemma k_div (k c m d : ℕ) (h : k * c = 60) : k * m / d = (60 * m / d) / c := by
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at h
    · exact h0
  rw [Nat.div_div_eq_div_mul, ← h, show k * c * m = (k * m) * c by ring,
    Nat.mul_div_mul_right _ _ hc]

lemma split60 (m d : ℕ) (hd : 0 < d) : 60 * m / d = 60 * (m / d) + 60 * (m % d) / d ∧
    60 * (m % d) / d < 60 := by
  constructor
  · conv_lhs => rw [← Nat.div_add_mod m d]
    rw [show 60 * (d * (m / d) + m % d) = 60 * (m % d) + d * (60 * (m / d)) by ring,
      Nat.add_mul_div_left _ _ hd, add_comm]
  · rw [Nat.div_lt_iff_lt_mul hd]
    have := Nat.mod_lt m hd
    omega

lemma part (k c q r : ℕ) (h : c * k = 60) : (60 * q + r) / c = k * q + r / c := by
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at h
    · exact h0
  rw [← h, mul_assoc, Nat.mul_add_div hc]

lemma landau_odd (m d : ℕ) (hd : 0 < d) :
    5 * m / d + 12 * m / d + 2 * m / d ≤ 15 * m / d + 4 * m / d := by
  rw [k_div 5 12 m d rfl, k_div 12 5 m d rfl, k_div 2 30 m d rfl, k_div 15 4 m d rfl,
    k_div 4 15 m d rfl]
  obtain ⟨h1, h2⟩ := split60 m d hd
  rw [h1]
  generalize 60 * (m % d) / d = r at h2 ⊢
  generalize m / d = q
  rw [part 5 12 q r rfl, part 12 5 q r rfl, part 2 30 q r rfl, part 15 4 q r rfl,
    part 4 15 q r rfl]
  have key : ∀ s < 60, s/12 + s/5 + s/30 ≤ s/4 + s/15 := by decide
  have := key r h2
  omega

lemma landau_even (m d : ℕ) (hd : 0 < d) :
    15 * m / d + 12 * m / d + 10 * m / d + 2 * m / d ≤ 30 * m / d + 5 * m / d + 4 * m / d := by
  rw [k_div 15 4 m d rfl, k_div 12 5 m d rfl, k_div 10 6 m d rfl, k_div 2 30 m d rfl,
    k_div 30 2 m d rfl, k_div 5 12 m d rfl, k_div 4 15 m d rfl]
  obtain ⟨h1, h2⟩ := split60 m d hd
  rw [h1]
  generalize 60 * (m % d) / d = r at h2 ⊢
  generalize m / d = q
  rw [part 15 4 q r rfl, part 12 5 q r rfl, part 10 6 q r rfl, part 2 30 q r rfl,
    part 30 2 q r rfl, part 5 12 q r rfl, part 4 15 q r rfl]
  have key : ∀ s < 60, s/4 + s/5 + s/6 + s/30 ≤ s/2 + s/12 + s/15 := by decide
  have := key r h2
  omega

lemma fac_sum (p m b : ℕ) (hp : p.Prime) (h : m < b) :
    (m !).factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
  Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma even_dvd (m : ℕ) :
    (15*m)! * (12*m)! * (10*m)! * (2*m)! ∣ (30*m)! * (5*m)! * (4*m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  set b := 30*m+1 with hb
  rw [fac_sum p (15*m) b hp (by omega), fac_sum p (12*m) b hp (by omega),
    fac_sum p (10*m) b hp (by omega), fac_sum p (2*m) b hp (by omega),
    fac_sum p (30*m) b hp (by omega), fac_sum p (5*m) b hp (by omega),
    fac_sum p (4*m) b hp (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact landau_even m (p^i) (pow_pos hp.pos i)

lemma fac_two (m : ℕ) : (m !).factorization 2 ≤ m := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  omega

lemma odd_dvd (j n A B : ℕ) (hn : n = 2*j+1) (hA : A = 15*j+7) (hB : B = 5*j+2) :
    B ! * (6*n)! * n ! ∣ 2^(10*n) * A ! * (2*n)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  by_cases h2 : p = 2
  · subst h2
    have h1 := fac_two B
    have h3 := fac_two (6*n)
    have h4 := fac_two n
    have h5 : (2^(10*n) : ℕ).factorization 2 = 10*n := by
      rw [Nat.factorization_pow_self Nat.prime_two]
    omega
  have hodd : Odd p := hp.odd_of_ne_two h2
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le _) _) _)
  rw [zero_add]
  set b := 15*n+1 with hb
  rw [fac_sum p B b hp (by omega), fac_sum p (6*n) b hp (by omega),
    fac_sum p n b hp (by omega), fac_sum p A b hp (by omega),
    fac_sum p (2*n) b hp (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hq : Odd (p^i) := hodd.pow
  have hqpos : 0 < p^i := pow_pos hp.pos i
  generalize p^i = q at hq hqpos ⊢
  have key : ∀ k C : ℕ, Odd k → 2 * C + 1 = k * n → C / q = k * n / (2*q) := by
    intro k C hk hC
    have hnd : ¬ (2*q) ∣ (2*C+1) := by
      intro h
      have : 2 ∣ 2*C+1 := dvd_trans (dvd_mul_right 2 q) h
      omega
    have e1 : C / q = (2*C) / (2*q) := (Nat.mul_div_mul_left _ _ two_pos).symm
    rw [e1, ← hC, Nat.succ_div_of_not_dvd hnd]
  have eA : A / q = 15 * n / (2*q) := key 15 A (by decide) (by omega)
  have eB : B / q = 5 * n / (2*q) := key 5 B (by decide) (by omega)
  have e6 : 6 * n / q = 12 * n / (2*q) := by
    rw [show 12 * n = 2 * (6*n) by ring, Nat.mul_div_mul_left _ _ two_pos]
  have e1 : n / q = 2 * n / (2*q) := by
    rw [Nat.mul_div_mul_left _ _ two_pos]
  have e2 : 2 * n / q = 4 * n / (2*q) := by
    rw [show 4 * n = 2 * (2*n) by ring, Nat.mul_div_mul_left _ _ two_pos]
  rw [eA, eB, e6, e1, e2]
  exact landau_odd n (2*q) (by omega)

lemma gamma_half (k : ℕ) :
    Real.Gamma ((k:ℝ) + 1/2 + 1) * 2^(2*k+1) * (k ! : ℝ) = ((2*k+1)! : ℝ) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    have h := Real.Gamma_add_one (s := 1/2) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.factorial_one, pow_one, mul_one, one_mul]
    rw [h, Real.Gamma_one_half_eq]; ring
  | succ k ih =>
    have h := Real.Gamma_add_one (s := (k:ℝ) + 1/2 + 1) (by positivity)
    have e : ((k+1 : ℕ) : ℝ) + 1/2 + 1 = ((k:ℝ) + 1/2 + 1) + 1 := by push_cast; ring
    rw [e, h, show 2*(k+1)+1 = (2*k+1)+1+1 by ring, Nat.factorial_succ ((2*k+1)+1),
      Nat.factorial_succ (2*k+1), Nat.factorial_succ k, pow_succ, pow_succ]
    push_cast
    linear_combination ((2*(k:ℝ)+3) * (2*(k:ℝ)+2)) * ih

lemma fact_nat (m : ℕ) (x : ℝ) (h : x = m) : OeisA295456.fact x = (m ! : ℝ) := by
  rw [h]; exact Real.Gamma_nat_eq_factorial m

lemma fact_half (k : ℕ) (x : ℝ) (h : x = k + 1/2) :
    OeisA295456.fact x = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*k+1) * (k ! : ℝ)) := by
  rw [eq_div_iff (by positivity), h, ← gamma_half k]
  unfold OeisA295456.fact; ring

theorem solution : type_of% @_root_.OeisA295456.a_div2_integer := by
  intro n
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · obtain ⟨c, hc⟩ := even_dvd j
    refine ⟨(c : ℤ), ?_⟩
    have hn : (n:ℝ) = 2 * j := by exact_mod_cast hj
    rw [fact_nat (30*j) (15*(n:ℝ)) (by rw [hn]; push_cast; ring),
      fact_nat (5*j) (5*(n:ℝ)/2) (by rw [hn]; push_cast; ring),
      fact_nat (4*j) (2*(n:ℝ)) (by rw [hn]; push_cast; ring),
      fact_nat (15*j) (15*(n:ℝ)/2) (by rw [hn]; push_cast; ring),
      fact_nat (12*j) (6*(n:ℝ)) (by rw [hn]; push_cast; ring),
      fact_nat (10*j) (5*(n:ℝ)) (by rw [hn]; push_cast; ring),
      fact_nat (2*j) (n:ℝ) (by rw [hn]; push_cast; ring),
      div_eq_iff (by positivity)]
    rw [Int.cast_natCast, mul_comm (c:ℝ)]
    exact_mod_cast hc
  · obtain ⟨c, hc⟩ := odd_dvd j n (15*j+7) (5*j+2) hj rfl rfl
    refine ⟨(c : ℤ), ?_⟩
    have hn : (n:ℝ) = 2 * j + 1 := by exact_mod_cast hj
    have hA : 2*(15*j+7)+1 = 15*n := by omega
    have hB : 2*(5*j+2)+1 = 5*n := by omega
    rw [fact_nat (15*n) (15*(n:ℝ)) (by push_cast; ring),
      fact_half (5*j+2) (5*(n:ℝ)/2) (by rw [hn]; push_cast; ring),
      fact_nat (2*n) (2*(n:ℝ)) (by push_cast; ring),
      fact_half (15*j+7) (15*(n:ℝ)/2) (by rw [hn]; push_cast; ring),
      fact_nat (6*n) (6*(n:ℝ)) (by push_cast; ring),
      fact_nat (5*n) (5*(n:ℝ)) (by push_cast; ring),
      fact_nat n (n:ℝ) rfl, hA, hB]
    have hpow : (2:ℝ)^(15*n) = 2^(10*n) * 2^(5*n) := by
      rw [← pow_add]; congr 1; omega
    have hc' : (2:ℝ)^(10*n) * ((15*j+7)! : ℝ) * ((2*n)! : ℝ)
        = (((5*j+2)! : ℝ) * ((6*n)! : ℝ) * (n ! : ℝ)) * (c:ℝ) := by
      exact_mod_cast hc
    have hs : Real.sqrt Real.pi ≠ 0 := by positivity
    rw [Int.cast_natCast, div_eq_iff (by positivity), hpow]
    field_simp
    linear_combination hc'
