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

public import Blackdrome.Statements.OEIS_A295470_1
import Blackdrome.Statements.OEIS_A295470_1

namespace BdrA295470

open Nat

lemma half_gamma (k : ℕ) :
    Real.Gamma ((k:ℝ) + 1/2 + 1) = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*k+1) * (k ! : ℝ)) := by
  induction k with
  | zero =>
    rw [Real.Gamma_add_one (by norm_num)]
    simp only [Nat.cast_zero, zero_add]
    rw [Real.Gamma_one_half_eq]
    norm_num [Nat.factorial]
    ring
  | succ k ih =>
    have h : ((k+1 : ℕ):ℝ) + 1/2 = (k:ℝ) + 1/2 + 1 := by push_cast; ring
    rw [h, Real.Gamma_add_one (by positivity), ih]
    have e : 2*(k+1)+1 = (2*k+1) + 1 + 1 := by ring
    rw [e, Nat.factorial_succ (2*k+1+1), Nat.factorial_succ (2*k+1), Nat.factorial_succ k,
      pow_succ, pow_succ]
    have : (k ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma fact_nat (k : ℕ) (x : ℝ) (h : x = k) : OeisA295470.fact x = (k ! : ℝ) := by
  rw [h]; exact Real.Gamma_nat_eq_factorial k

lemma floor_red (a b q m : ℕ) (hq : 0 < q) :
    (a*m+b)/q = a*(m/q) + (a*(m%q)+b)/q := by
  have : a*m+b = (a*(m%q)+b) + q*(a*(m/q)) := by
    conv_lhs => rw [← Nat.mod_add_div m q]
    ring
  rw [this, Nat.add_mul_div_left _ _ hq, add_comm]

lemma floor_k (c d s q : ℕ) (hd : 0 < d) :
    (s * (c*d) / q) / d = c * s / q := by
  rw [Nat.div_div_eq_div_mul, show s * (c*d) = (c*s) * d by ring,
    Nat.mul_div_mul_right _ _ hd]

lemma even_floor (m q : ℕ) (hq : 0 < q) :
    12*m/q + 10*m/q + 3*m/q + 2*m/q ≤ 20*m/q + 6*m/q + m/q := by
  have key : ∀ a, a*m/q = a*(m/q) + a*(m%q)/q := by
    intro a
    simpa using floor_red a 0 q m hq
  have h1 : m/q = 1*(m/q) + 1*(m%q)/q := by simpa using key 1
  rw [key 12, key 10, key 3, key 2, key 20, key 6]
  conv_rhs => arg 2; rw [h1]
  have hr : m % q < q := Nat.mod_lt _ hq
  generalize m % q = r at *
  generalize m / q = t
  have hk : r * 60 / q < 60 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  have e : ∀ c d : ℕ, 0 < d → c * d = 60 → c * r / q = (r*60/q) / d := by
    intro c d hd h
    rw [← h, floor_k c d r q hd]
  rw [e 12 5 (by norm_num) (by norm_num), e 10 6 (by norm_num) (by norm_num),
    e 3 20 (by norm_num) (by norm_num), e 2 30 (by norm_num) (by norm_num),
    e 20 3 (by norm_num) (by norm_num), e 6 10 (by norm_num) (by norm_num),
    e 1 60 (by norm_num) (by norm_num)]
  generalize r * 60 / q = k at *
  have T : ∀ k < 60, k/5 + k/6 + k/20 + k/30 ≤ k/3 + k/10 + k/60 := by decide
  have := T k hk
  omega

lemma odd_floor (m q : ℕ) (hq : Odd q) :
    (12*m+6)/q + (10*m+5)/q + m/q ≤ (20*m+10)/q + (3*m+1)/q := by
  have hq0 : 0 < q := hq.pos
  have h1 : m/q = 1*(m/q) + (1*(m%q)+0)/q := by
    simpa using floor_red 1 0 q m hq0
  rw [floor_red 12 6 q m hq0, floor_red 10 5 q m hq0, floor_red 20 10 q m hq0,
    floor_red 3 1 q m hq0]
  conv_lhs => arg 2; rw [h1]
  have hr : m % q < q := Nat.mod_lt _ hq0
  generalize m % q = r at *
  generalize m / q = t
  have h0 : (1*r+0)/q = 0 := Nat.div_eq_of_lt (by omega)
  have h3 : (3*r+1)/q = 3*(2*r+1)/(2*q) := by
    obtain ⟨j, hj⟩ := hq
    have : 3*(2*r+1) = 2*(3*r+1) + 1 := by ring
    rw [this, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  have hk : (2*r+1) * 30 / q < 60 := by
    rw [Nat.div_lt_iff_lt_mul hq0]; omega
  have e : ∀ c d : ℕ, 0 < d → c * d = 30 → c * (2*r+1) / q = ((2*r+1)*30/q) / d := by
    intro c d hd h
    rw [← h, floor_k c d _ q hd]
  have h4 : 3*(2*r+1)/(2*q) = ((2*r+1)*30/q) / 20 := by
    rw [Nat.div_div_eq_div_mul, show (2*r+1)*30 = (3*(2*r+1))*10 by ring,
      show q * 20 = (2*q)*10 by ring, Nat.mul_div_mul_right _ _ (by norm_num : 0 < 10)]
  rw [h0, h3, h4, show 12*r+6 = 6*(2*r+1) by ring, show 10*r+5 = 5*(2*r+1) by ring,
    show 20*r+10 = 10*(2*r+1) by ring,
    e 6 5 (by norm_num) (by norm_num), e 5 6 (by norm_num) (by norm_num),
    e 10 3 (by norm_num) (by norm_num)]
  generalize (2*r+1) * 30 / q = k at *
  have T : ∀ k < 60, k/5 + k/6 ≤ k/3 + k/20 := by decide
  have := T k hk
  omega

lemma fac_sum (p k b : ℕ) (hp : p.Prime) (h : k < b) :
    (k !).factorization p = ∑ i ∈ Finset.Ico 1 b, k / p^i :=
  Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma even_dvd (m : ℕ) :
    (12*m)! * (10*m)! * (3*m)! * (2*m)! ∣ (20*m)! * (6*m)! * m ! := by
  have hne : ∀ k : ℕ, k ! ≠ 0 := fun k => Nat.factorial_ne_zero k
  rw [← Nat.factorization_prime_le_iff_dvd (by simp [hne]) (by simp [hne])]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, hne, or_self, not_false_eq_true,
    Finsupp.coe_add, Pi.add_apply]
  set b := 20*m+1 with hb
  rw [fac_sum p (12*m) b hp (by omega), fac_sum p (10*m) b hp (by omega),
    fac_sum p (3*m) b hp (by omega), fac_sum p (2*m) b hp (by omega),
    fac_sum p (20*m) b hp (by omega), fac_sum p (6*m) b hp (by omega),
    fac_sum p m b hp (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact even_floor m (p^i) (pow_pos hp.pos i)

lemma odd_dvd (m : ℕ) :
    (12*m+6)! * (10*m+5)! * m ! ∣ (20*m+10)! * (3*m+1)! * 2^(4*m+2) := by
  have hne : ∀ k : ℕ, k ! ≠ 0 := fun k => Nat.factorial_ne_zero k
  rw [← Nat.factorization_prime_le_iff_dvd (by simp [hne]) (by simp [hne])]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, hne, or_self, not_false_eq_true,
    Finsupp.coe_add, Pi.add_apply, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and]
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have d : ∀ k, ((2*k)!).factorization 2 = (k !).factorization 2 + k :=
      fun k => Nat.factorization_factorial_mul Nat.prime_two
    have a1 : ((20*m+10)!).factorization 2 = ((10*m+5)!).factorization 2 + (10*m+5) := by
      rw [show 20*m+10 = 2*(10*m+5) by ring, d]
    have a2 : ((12*m+6)!).factorization 2 = ((6*m+3)!).factorization 2 + (6*m+3) := by
      rw [show 12*m+6 = 2*(6*m+3) by ring, d]
    have a3 : ((6*m+3)!).factorization 2 = ((3*m+1)!).factorization 2 + (3*m+1) := by
      rw [show 6*m+3 = (2*(3*m+1))+1 by ring, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (hne _), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add, d]
    have a4 : (m !).factorization 2 ≤ m := by
      have := Nat.factorization_factorial_le_div_pred Nat.prime_two m
      simpa using this
    have a5 : (2^(4*m+2)).factorization 2 = 4*m+2 :=
      Nat.factorization_pow_self Nat.prime_two
    omega
  · set b := 20*m+11 with hb
    rw [fac_sum p (12*m+6) b hp (by omega), fac_sum p (10*m+5) b hp (by omega),
      fac_sum p m b hp (by omega), fac_sum p (20*m+10) b hp (by omega),
      fac_sum p (3*m+1) b hp (by omega)]
    refine le_trans ?_ (Nat.le_add_right _ _)
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact odd_floor m (p^i) hodd.pow

end BdrA295470

open BdrA295470 Nat in
public theorem solution : type_of% @_root_.OeisA295470.a_div2_integer := by
  intro n
  have hne : ∀ k : ℕ, (k ! : ℝ) ≠ 0 := fun k => by positivity
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨c, hc⟩ := even_dvd m
    refine ⟨(c:ℤ), ?_⟩
    rw [fact_nat (20*m) _ (by push_cast; ring), fact_nat (6*m) (3 * _) (by push_cast; ring),
      fact_nat m (_ / 2) (by push_cast; ring), fact_nat (12*m) (6 * _) (by push_cast; ring),
      fact_nat (10*m) (5 * _) (by push_cast; ring), fact_nat (3*m) (3 * _ / 2) (by push_cast; ring),
      fact_nat (2*m) (((2*m : ℕ)) : ℝ) rfl]
    have hc' := congrArg (fun x : ℕ => (x:ℝ)) hc
    simp only [Nat.cast_mul] at hc'
    rw [hc']
    push_cast
    field_simp [hne]
  · obtain ⟨c, hc⟩ := odd_dvd m
    refine ⟨(c:ℤ), ?_⟩
    have g1 : OeisA295470.fact (((2*m+1 : ℕ) : ℝ) / 2)
        = ((2*m+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*m+1) * (m ! : ℝ)) := by
      rw [← half_gamma]; unfold OeisA295470.fact; congr 1; push_cast; ring
    have g2 : OeisA295470.fact (3 * ((2*m+1 : ℕ) : ℝ) / 2)
        = ((6*m+3)! : ℝ) * Real.sqrt Real.pi / (2^(6*m+3) * ((3*m+1)! : ℝ)) := by
      rw [show 6*m+3 = 2*(3*m+1)+1 by ring, ← half_gamma]
      unfold OeisA295470.fact; congr 1; push_cast; ring
    rw [g1, g2, fact_nat (20*m+10) (10 * _) (by push_cast; ring),
      fact_nat (6*m+3) (3 * _) (by push_cast; ring),
      fact_nat (12*m+6) (6 * _) (by push_cast; ring),
      fact_nat (10*m+5) (5 * _) (by push_cast; ring),
      fact_nat (2*m+1) (((2*m+1 : ℕ)) : ℝ) rfl]
    have hc' := congrArg (fun x : ℕ => (x:ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc'
    have hs : Real.sqrt Real.pi ≠ 0 := by positivity
    have hp : (2:ℝ)^(6*m+3) = 2^(2*m+1) * 2^(4*m+2) := by
      rw [← pow_add]; congr 1; ring
    rw [hp]
    push_cast
    field_simp [hne]
    linear_combination hc'
