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
import Blackdrome.Statements.OEIS_A295454_1

open Nat OeisA295454

lemma fact_natCast (m : ℕ) : fact (m : ℝ) = (m.factorial : ℝ) := by
  unfold fact
  exact Real.Gamma_nat_eq_factorial m

lemma fact_half (a : ℕ) :
    fact ((a : ℝ) + 1/2) =
      ((2*a+1).factorial : ℝ) * Real.sqrt Real.pi / (2^(2*a+1) * (a.factorial : ℝ)) := by
  induction a with
  | zero =>
    unfold fact
    rw [Real.Gamma_add_one (by norm_num)]
    norm_num [Real.Gamma_one_half_eq, Nat.factorial]
    ring
  | succ a ih =>
    have hstep : fact (((a+1 : ℕ) : ℝ) + 1/2) = ((a:ℝ) + 1 + 1/2) * fact ((a:ℝ) + 1/2) := by
      unfold fact
      have h0 : ((a:ℝ) + 1 + 1/2) ≠ 0 := by positivity
      rw [Real.Gamma_add_one (by push_cast; exact h0)]
      push_cast
      congr 2
      ring
    rw [hstep, ih]
    have e : 2*(a+1)+1 = (2*a+1)+1+1 := by ring
    rw [e, Nat.factorial_succ (2*a+1+1), Nat.factorial_succ (2*a+1), Nat.factorial_succ a]
    have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (a:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring

lemma floor_odd_small (q k : ℕ) (hk : k < q) :
    (9*k+4)/q + (5*k+2)/q + (2*k+1)/q ≤ (15*k+7)/q := by
  have hq : 0 < q := by omega
  have ha : (9*k+4)/q < 9 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  have hb : (5*k+2)/q < 5 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  have hc : (2*k+1)/q < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  have a1 := Nat.div_add_mod (9*k+4) q
  have a2 := Nat.mod_lt (9*k+4) hq
  have b1 := Nat.div_add_mod (5*k+2) q
  have b2 := Nat.mod_lt (5*k+2) hq
  have c1 := Nat.div_add_mod (2*k+1) q
  have c2 := Nat.mod_lt (2*k+1) hq
  rw [Nat.le_div_iff_mul_le hq]
  generalize (9*k+4)/q = a at *
  generalize (5*k+2)/q = b at *
  generalize (2*k+1)/q = c at *
  generalize (9*k+4) % q = x at *
  generalize (5*k+2) % q = y at *
  generalize (2*k+1) % q = z at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

lemma floor_odd (q k : ℕ) (hq : 0 < q) :
    (9*k+4)/q + (5*k+2)/q + (2*k+1)/q ≤ (15*k+7)/q + k/q := by
  obtain ⟨r, s, hr, rfl⟩ : ∃ r s, r < q ∧ k = r + q * s :=
    ⟨k % q, k / q, Nat.mod_lt _ hq, (Nat.mod_add_div k q).symm⟩
  have e1 : 9*(r+q*s)+4 = (9*r+4) + q*(9*s) := by ring
  have e2 : 5*(r+q*s)+2 = (5*r+2) + q*(5*s) := by ring
  have e3 : 2*(r+q*s)+1 = (2*r+1) + q*(2*s) := by ring
  have e4 : 15*(r+q*s)+7 = (15*r+7) + q*(15*s) := by ring
  rw [e1, e2, e3, e4]
  simp only [Nat.add_mul_div_left _ _ hq]
  have := floor_odd_small q r hr
  have := Nat.div_eq_of_lt hr
  omega

lemma floor_even_small (q m : ℕ) (hm : m < q) :
    18*m/q + 15*m/q + 10*m/q + m/q ≤ 30*m/q + 9*m/q + 5*m/q := by
  have hq : 0 < q := by omega
  have key : ∀ c d : ℕ, 0 < d → c*m/q = (d*(c*m))/q/d := by
    intro c d hd
    rw [Nat.div_div_eq_div_mul, mul_comm q d, Nat.mul_div_mul_left _ _ hd]
  have h15 : 15*m/q = (30*m/q)/2 := by
    rw [key 15 2 (by norm_num)]; congr 2; omega
  have h10 : 10*m/q = (30*m/q)/3 := by
    rw [key 10 3 (by norm_num)]; congr 2; omega
  have h5 : 5*m/q = (30*m/q)/6 := by
    rw [key 5 6 (by norm_num)]; congr 2; omega
  have h9 : 9*m/q = (18*m/q)/2 := by
    rw [key 9 2 (by norm_num)]; congr 2; omega
  have h1 : m/q = 0 := Nat.div_eq_of_lt hm
  rw [h15, h10, h5, h9, h1]
  have hX : 30*m/q < 30 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  have a1 := Nat.div_add_mod (30*m) q
  have a2 := Nat.mod_lt (30*m) hq
  have b1 := Nat.div_add_mod (18*m) q
  have b2 := Nat.mod_lt (18*m) hq
  generalize 30*m/q = X at *
  generalize 18*m/q = Y at *
  generalize 30*m % q = x at *
  generalize 18*m % q = y at *
  have u : 5*Y < 3*X+3 := by
    have : q*(5*Y) < q*(3*X+3) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have l : 3*X < 5*Y+5 := by
    have : q*(3*X) < q*(5*Y+5) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have : Y < 20 := by omega
  interval_cases X <;> omega

lemma floor_even (q m : ℕ) (hq : 0 < q) :
    18*m/q + 15*m/q + 10*m/q + m/q ≤ 30*m/q + 9*m/q + 5*m/q := by
  obtain ⟨r, s, hr, rfl⟩ : ∃ r s, r < q ∧ m = r + q * s :=
    ⟨m % q, m / q, Nat.mod_lt _ hq, (Nat.mod_add_div m q).symm⟩
  have e : ∀ c, c*(r+q*s) = c*r + q*(c*s) := fun c => by ring
  have e1 : (r+q*s)/q = r/q + s := Nat.add_mul_div_left _ _ hq
  rw [e1]
  simp only [e, Nat.add_mul_div_left _ _ hq]
  have := floor_even_small q r hr
  omega

lemma dvd_even (m : ℕ) :
    (18*m)! * (15*m)! * (10*m)! * m ! ∣ (30*m)! * (9*m)! * (5*m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have leg : ∀ n, n ≤ 30*m → (n !).factorization p = ∑ i ∈ Finset.Ico 1 (30*m+1), n / p^i := by
    intro n hn
    exact Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  rw [leg (18*m) (by omega), leg (15*m) (by omega), leg (10*m) (by omega), leg m (by omega),
    leg (30*m) (by omega), leg (9*m) (by omega), leg (5*m) (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact floor_even (p^i) m (pow_pos hp.pos i)

lemma dvd_odd (k : ℕ) :
    (9*k+4)! * (5*k+2)! * (2*k+1)! ∣ 4^(2*k+1) * (15*k+7)! * k ! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases h2 : p = 2
  · subst h2
    have d1 : (9*k+4)! * (5*k+2)! ∣ (15*k+7)! := by
      have h := Nat.factorial_mul_factorial_dvd_factorial_add (9*k+4) (6*k+3)
      have e : 9*k+4 + (6*k+3) = 15*k+7 := by omega
      rw [e] at h
      exact dvd_trans (mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))) h
    have d2 : ((2*k+1)!).factorization 2 ≤ (4^(2*k+1)).factorization 2 := by
      have h4 : (4:ℕ)^(2*k+1) = 2^(4*k+2) := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; congr 1; omega
      rw [h4, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      have := Nat.factorization_factorial_le_div_pred Nat.prime_two (2*k+1)
      omega
    have d3 := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 d1 2
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    rw [Nat.factorization_mul (by positivity) (by positivity)] at d3
    simp only [Finsupp.add_apply] at d3 ⊢
    omega
  have leg : ∀ n, n ≤ 15*k+7 → (n !).factorization p = ∑ i ∈ Finset.Ico 1 (15*k+8), n / p^i := by
    intro n hn
    exact Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  rw [leg (9*k+4) (by omega), leg (5*k+2) (by omega), leg (2*k+1) (by omega),
    leg (15*k+7) (by omega), leg k (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact floor_odd (p^i) k (pow_pos hp.pos i)

theorem solution : type_of% @_root_.OeisA295454.a_div2_integer := by
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨c, hc⟩ := dvd_even m
    refine ⟨(c : ℤ), ?_⟩
    have e1 : (15*((2*m : ℕ):ℝ)) = ((30*m : ℕ):ℝ) := by push_cast; ring
    have e2 : (9*((2*m : ℕ):ℝ)/2) = ((9*m : ℕ):ℝ) := by push_cast; ring
    have e3 : (5*((2*m : ℕ):ℝ)/2) = ((5*m : ℕ):ℝ) := by push_cast; ring
    have e4 : (9*((2*m : ℕ):ℝ)) = ((18*m : ℕ):ℝ) := by push_cast; ring
    have e5 : (15*((2*m : ℕ):ℝ)/2) = ((15*m : ℕ):ℝ) := by push_cast; ring
    have e6 : (5*((2*m : ℕ):ℝ)) = ((10*m : ℕ):ℝ) := by push_cast; ring
    have e7 : (((2*m : ℕ):ℝ)/2) = ((m : ℕ):ℝ) := by push_cast; ring
    rw [e5, e2, e3, e1, e4, e6, e7]
    simp only [fact_natCast]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun x : ℕ => (x : ℝ)) hc
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨c, hc⟩ := dvd_odd m
    refine ⟨(c : ℤ), ?_⟩
    have e1 : (15*((2*m+1 : ℕ):ℝ)) = ((30*m+15 : ℕ):ℝ) := by push_cast; ring
    have e2 : (9*((2*m+1 : ℕ):ℝ)/2) = ((9*m+4 : ℕ):ℝ) + 1/2 := by push_cast; ring
    have e3 : (5*((2*m+1 : ℕ):ℝ)/2) = ((5*m+2 : ℕ):ℝ) + 1/2 := by push_cast; ring
    have e4 : (9*((2*m+1 : ℕ):ℝ)) = ((18*m+9 : ℕ):ℝ) := by push_cast; ring
    have e5 : (15*((2*m+1 : ℕ):ℝ)/2) = ((15*m+7 : ℕ):ℝ) + 1/2 := by push_cast; ring
    have e6 : (5*((2*m+1 : ℕ):ℝ)) = ((10*m+5 : ℕ):ℝ) := by push_cast; ring
    have e7 : (((2*m+1 : ℕ):ℝ)/2) = ((m : ℕ):ℝ) + 1/2 := by push_cast; ring
    rw [e5, e2, e3, e1, e4, e6, e7]
    simp only [fact_natCast, fact_half]
    have f1 : 2*(9*m+4)+1 = 18*m+9 := by omega
    have f2 : 2*(5*m+2)+1 = 10*m+5 := by omega
    have f3 : 2*(15*m+7)+1 = 30*m+15 := by omega
    rw [f1, f2, f3]
    have hpow : (2:ℝ)^(30*m+15) * 2^(2*m+1) = 2^(18*m+9) * 2^(10*m+5) * 4^(2*m+1) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    have hs : Real.sqrt Real.pi ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact Real.pi_pos
    have hcR := congrArg (fun x : ℕ => (x : ℝ)) hc
    push_cast at hcR ⊢
    generalize (2:ℝ)^(30*m+15) = P at *
    generalize hQ : (2:ℝ)^(2*m+1) = Q at *
    generalize hR : (2:ℝ)^(18*m+9) = R at *
    generalize hS : (2:ℝ)^(10*m+5) = S at *
    generalize hT : (4:ℝ)^(2*m+1) = T at *
    have hQ0 : Q ≠ 0 := by rw [← hQ]; positivity
    have hR0 : R ≠ 0 := by rw [← hR]; positivity
    have hS0 : S ≠ 0 := by rw [← hS]; positivity
    have hT0 : T ≠ 0 := by rw [← hT]; positivity
    have hP : P = R*S*T/Q := by
      rw [eq_div_iff hQ0]; exact hpow
    subst hP
    have n1 : ((9*m+4)! : ℝ) ≠ 0 := by positivity
    have n2 : ((5*m+2)! : ℝ) ≠ 0 := by positivity
    have n3 : ((15*m+7)! : ℝ) ≠ 0 := by positivity
    have n4 : ((m)! : ℝ) ≠ 0 := by positivity
    have n5 : ((2*m+1)! : ℝ) ≠ 0 := by positivity
    have n6 : ((18*m+9)! : ℝ) ≠ 0 := by positivity
    have n7 : ((10*m+5)! : ℝ) ≠ 0 := by positivity
    have n8 : ((30*m+15)! : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hcR
