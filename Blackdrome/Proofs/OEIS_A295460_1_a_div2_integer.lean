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
import Blackdrome.Statements.OEIS_A295460_1

open Nat OeisA295460

lemma red (c e a s q : ℕ) (hq : 0 < q) : (c * (q * a) + (c * s + e)) / q = c * a + (c * s + e) / q := by
  have : c * (q * a) = q * (c * a) := by ring
  rw [this, Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.add_comm]

lemma red0 (c a s q : ℕ) (hq : 0 < q) : (c * (q * a + s)) / q = c * a + (c * s) / q := by
  have := red c 0 a s q hq
  simpa [Nat.mul_add] using this

lemma evenfloor (m q : ℕ) (hq : 0 < q) :
    15*m/q + 10*m/q + 6*m/q + 4*m/q ≤ 30*m/q + 3*m/q + 2*m/q := by
  obtain ⟨a, s, hs, rfl⟩ : ∃ a s, s < q ∧ m = q * a + s :=
    ⟨m / q, m % q, Nat.mod_lt _ hq, (Nat.div_add_mod m q).symm⟩
  simp only [red0 _ _ _ _ hq]
  have key : ∀ c d : ℕ, c * d = 60 → 0 < d → c * s / q = (60 * s / q) / d := by
    intro c d h hd
    rw [Nat.div_div_eq_div_mul, ← h, show c * d * s = d * (c * s) by ring, Nat.mul_comm q d,
      Nat.mul_div_mul_left _ _ hd]
  rw [key 30 2 rfl (by norm_num), key 15 4 rfl (by norm_num), key 10 6 rfl (by norm_num),
    key 6 10 rfl (by norm_num), key 4 15 rfl (by norm_num), key 3 20 rfl (by norm_num),
    key 2 30 rfl (by norm_num)]
  have hj : 60 * s / q < 60 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  generalize 60 * s / q = j at hj ⊢
  omega

lemma oddcore (s q : ℕ) (hq : 0 < q) (hs : s < q) :
    (3*s+1)/q + (10*s+5)/q + (4*s+2)/q ≤ (15*s+7)/q + (2*s+1)/q := by
  have lo : ∀ x : ℕ, x / q * q ≤ x := fun x => Nat.div_mul_le_self x q
  have hi : ∀ x : ℕ, x < (x / q + 1) * q := fun x => by
    have := Nat.lt_mul_div_succ x hq
    rwa [Nat.mul_comm] at this
  have b1 : (3*s+1)/q < 4 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
  have b2 : (10*s+5)/q < 16 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
  have b3 : (4*s+2)/q < 7 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
  have b4 : (2*s+1)/q < 4 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
  have l1 := lo (3*s+1)
  have l2 := lo (10*s+5)
  have l3 := lo (4*s+2)
  have l4 := lo (2*s+1)
  have h1 := hi (3*s+1)
  have h2 := hi (10*s+5)
  have h3 := hi (4*s+2)
  have h4 := hi (2*s+1)
  generalize (3*s+1)/q = A at *
  generalize (10*s+5)/q = B at *
  generalize (4*s+2)/q = C at *
  generalize (2*s+1)/q = D at *
  suffices A + B + C - D ≤ (15*s+7)/q by omega
  rw [Nat.le_div_iff_mul_le hq]
  interval_cases D <;> interval_cases A <;> (try omega) <;> interval_cases C <;> (try omega) <;>
    interval_cases B <;> omega

lemma oddfloor (m q : ℕ) (hq : 0 < q) (hodd : q % 2 = 1) :
    (3*m+1)/q + 5*(2*m+1)/q + 2*(2*m+1)/q ≤ (15*m+7)/q + (2*m+1)/q := by
  obtain ⟨t, ht⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩

  obtain ⟨a, s, hs, hm⟩ : ∃ a s, s < q ∧ m = q * a + s :=
    ⟨m / q, m % q, Nat.mod_lt _ hq, (Nat.div_add_mod m q).symm⟩
  have e1 : 3*m+1 = 3 * (q*a) + (3*s+1) := by omega
  have e2 : 5*(2*m+1) = 10 * (q*a) + (10*s+5) := by omega
  have e3 : 2*(2*m+1) = 4 * (q*a) + (4*s+2) := by omega
  have e4 : 15*m+7 = 15 * (q*a) + (15*s+7) := by omega
  have e5 : 2*m+1 = 2 * (q*a) + (2*s+1) := by omega
  rw [e1, e2, e3, e4, e5]
  simp only [red _ _ _ _ _ hq]
  have := oddcore s q hq hs
  omega

lemma evendvd (m : ℕ) : (15*m)! * (10*m)! * (6*m)! * (4*m)! ∣ (30*m)! * (3*m)! * (2*m)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  have key : ∀ k, k ≤ 30*m → (k !).factorization p = ∑ i ∈ Finset.Ico 1 (30*m+1), k / p^i := by
    intro k hk
    exact Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  rw [key (15*m) (by omega), key (10*m) (by omega), key (6*m) (by omega), key (4*m) (by omega),
    key (30*m) (by omega), key (3*m) (by omega), key (2*m) (by omega)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => evenfloor m _ (pow_pos hp.pos i)

lemma odddvd (m : ℕ) : (3*m+1)! * (5*(2*m+1))! * (2*(2*m+1))! ∣
    2^(12*(2*m+1)) * (15*m+7)! * (2*m+1)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  by_cases h2 : p = 2
  · subst h2
    have le : ∀ k, (k !).factorization 2 ≤ k := fun k => by
      have := Nat.factorization_factorial_le_div_pred Nat.prime_two k
      simpa using this
    have a := le (3*m+1)
    have b := le (5*(2*m+1))
    have c := le (2*(2*m+1))
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    omega
  · have key : ∀ k, k ≤ 30*m+30 → (k !).factorization p = ∑ i ∈ Finset.Ico 1 (30*m+31), k / p^i := by
      intro k hk
      exact Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
    rw [key (3*m+1) (by omega), key (5*(2*m+1)) (by omega), key (2*(2*m+1)) (by omega),
      key (15*m+7) (by omega), key (2*m+1) (by omega)]
    refine le_trans ?_ (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => oddfloor m _ (pow_pos hp.pos i) ?_
    exact Nat.odd_iff.mp ((hp.odd_of_ne_two h2).pow)

lemma factN (k : ℕ) : fact (k : ℝ) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k

lemma factH (k : ℕ) : fact ((k:ℝ) + 1/2) * (4^(k+1) * ((k+1)! : ℝ)) = ((2*k+2)! : ℝ) * √Real.pi := by
  induction k with
  | zero =>
    have : fact (((0:ℕ):ℝ) + 1/2) = 1/2 * √Real.pi := by
      unfold fact
      rw [Real.Gamma_add_one (by norm_num), ← Real.Gamma_one_half_eq]
      norm_num
    rw [this]; norm_num [Nat.factorial]; ring
  | succ k ih =>
    have step : fact (((k+1:ℕ):ℝ) + 1/2) = ((k:ℝ) + 3/2) * fact ((k:ℝ) + 1/2) := by
      unfold fact
      rw [Real.Gamma_add_one (by positivity)]
      push_cast
      ring_nf
    have f1 : ((k+1+1)! : ℝ) = ((k:ℝ)+2) * ((k+1)! : ℝ) := by
      rw [Nat.factorial_succ (k+1)]; push_cast; ring
    have f2 : ((2*(k+1)+2)! : ℝ) = (2*(k:ℝ)+4) * (2*(k:ℝ)+3) * ((2*k+2)! : ℝ) := by
      rw [show 2*(k+1)+2 = (2*k+2)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [step, f1, f2, pow_succ]
    linear_combination (((k:ℝ) + 3/2) * 4 * ((k:ℝ)+2)) * ih

theorem solution : type_of% @_root_.OeisA295460.a_div2_integer := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨c, hc⟩ := evendvd m
    refine ⟨(c : ℤ), ?_⟩
    have a1 : 15*((2*m : ℕ):ℝ) = ((30*m : ℕ):ℝ) := by push_cast; ring
    have a2 : 3*((2*m : ℕ):ℝ)/2 = ((3*m : ℕ):ℝ) := by push_cast; ring
    have a3 : 15*((2*m : ℕ):ℝ)/2 = ((15*m : ℕ):ℝ) := by push_cast; ring
    have a4 : 5*((2*m : ℕ):ℝ) = ((10*m : ℕ):ℝ) := by push_cast; ring
    have a5 : 3*((2*m : ℕ):ℝ) = ((6*m : ℕ):ℝ) := by push_cast; ring
    have a6 : 2*((2*m : ℕ):ℝ) = ((4*m : ℕ):ℝ) := by push_cast; ring
    rw [a2, a3, a1, a4, a5, a6]
    simp only [factN]
    rw [div_eq_iff (by positivity)]
    have := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨c, hc⟩ := odddvd m
    refine ⟨((4^(6*(2*m+1)) / 2^(12*(2*m+1)) * c : ℕ) : ℤ), ?_⟩
    have h4 : (4:ℕ)^(6*(2*m+1)) = 2^(12*(2*m+1)) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; congr 1; ring
    rw [h4, Nat.div_self (by positivity), one_mul]
    set n := 2*m+1 with hn
    clear_value n
    have a2 : 3*(n:ℝ)/2 = ((3*m+1 : ℕ):ℝ) + 1/2 := by rw [hn]; push_cast; ring
    have a3 : 15*(n:ℝ)/2 = ((15*m+7 : ℕ):ℝ) + 1/2 := by rw [hn]; push_cast; ring
    have a1 : 15*(n:ℝ) = ((15*n : ℕ):ℝ) := by push_cast; ring
    have a4 : 5*(n:ℝ) = ((5*n : ℕ):ℝ) := by push_cast; ring
    have a5 : 3*(n:ℝ) = ((3*n : ℕ):ℝ) := by push_cast; ring
    have a6 : 2*(n:ℝ) = ((2*n : ℕ):ℝ) := by push_cast; ring
    rw [a2, a3, a1, a4, a5, a6]
    simp only [factN]
    have H1 := factH (3*m+1)
    have H2 := factH (15*m+7)
    rw [show 2*(3*m+1)+2 = 3*n+1 by omega] at H1
    rw [show 2*(15*m+7)+2 = 15*n+1 by omega] at H2
    have p1 : 0 < fact (((15*m+7 : ℕ):ℝ) + 1/2) := Real.Gamma_pos_of_pos (by positivity)
    rw [div_eq_iff (by positivity)]
    generalize fact (((3*m+1 : ℕ):ℝ) + 1/2) = X at *
    generalize fact (((15*m+7 : ℕ):ℝ) + 1/2) = Y at *
    have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at hc'
    have e1 : ((3*n+1)! : ℝ) = (3*(n:ℝ)+1) * ((3*n)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e2 : ((15*n+1)! : ℝ) = (15*(n:ℝ)+1) * ((15*n)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f1 : (((3*m+1)+1)! : ℝ) = (3*(m:ℝ)+2) * ((3*m+1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f2 : (((15*m+7)+1)! : ℝ) = (15*(m:ℝ)+8) * ((15*m+7)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have nR : (n:ℝ) = 2*(m:ℝ)+1 := by rw [hn]; push_cast; ring
    have p4 : (4:ℝ)^(15*m+7+1) = 4^(3*m+1+1) * 2^(12*n) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [e1, f1, nR] at H1
    rw [e2, f2, p4, nR] at H2
    have hP : (4:ℝ)^(3*m+1+1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hQ : (2:ℝ)^(12*n) ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize (4:ℝ)^(3*m+1+1) = P at *
    generalize (2:ℝ)^(12*n) = Q at *
    have hX : X = 2 * ((3*n)! : ℝ) * √Real.pi / (P * ((3*m+1)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hP (by positivity))]
      have h0 : (3*(m:ℝ)+2) ≠ 0 := by positivity
      apply mul_left_cancel₀ h0
      linear_combination H1
    have hY : Y = 2 * ((15*n)! : ℝ) * √Real.pi / (P * Q * ((15*m+7)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hP hQ) (by positivity))]
      have h0 : (15*(m:ℝ)+8) ≠ 0 := by positivity
      apply mul_left_cancel₀ h0
      linear_combination H2
    rw [hX, hY]
    have n1 : ((3*m+1)! : ℝ) ≠ 0 := by positivity
    have n2 : ((15*m+7)! : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hc'
