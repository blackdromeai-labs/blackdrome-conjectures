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

public import Blackdrome.Statements.OEIS_A061164_1
import Blackdrome.Statements.OEIS_A061164_1

open Nat Finset

namespace BdrA

lemma red (a c r Q : ℕ) (h : c * a = 140) (hc : 0 < c) : a * r / Q = 140 * r / Q / c := by
  rw [Nat.div_div_eq_div_mul, mul_comm Q c, ← h, mul_assoc, Nat.mul_div_mul_left _ _ hc]

lemma shift (a t r Q : ℕ) (hQ : 0 < Q) : a * (Q * t + r) / Q = a * t + a * r / Q := by
  rw [show a * (Q * t + r) = a * r + Q * (a * t) by ring, Nat.add_mul_div_left _ _ hQ, add_comm]

lemma evenfin : ∀ d < 140, d / 14 + d / 20 + d / 35 ≤ d / 7 + d / 140 := by decide

lemma oddfin : ∀ d < 140, d / 14 + d / 35 + d / 10 + d / 140 ≤ d / 7 + d / 70 + d / 20 := by decide

lemma evenineq (m Q : ℕ) (hQ : 0 < Q) :
    10 * m / Q + 7 * m / Q + 4 * m / Q ≤ 20 * m / Q + 1 * m / Q := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < Q ∧ m = Q * t + r :=
    ⟨m / Q, m % Q, Nat.mod_lt _ hQ, (Nat.div_add_mod m Q).symm⟩
  simp only [shift _ _ _ _ hQ]
  have hd : 140 * r / Q < 140 := by
    rw [Nat.div_lt_iff_lt_mul hQ]; omega
  have := evenfin _ hd
  rw [red 10 14 r Q rfl (by norm_num), red 7 20 r Q rfl (by norm_num),
    red 4 35 r Q rfl (by norm_num), red 20 7 r Q rfl (by norm_num),
    red 1 140 r Q rfl (by norm_num)]
  omega

lemma oddineq (n Q : ℕ) (hQ : 0 < Q) :
    10 * n / Q + 4 * n / Q + 14 * n / Q + 1 * n / Q ≤ 20 * n / Q + 2 * n / Q + 7 * n / Q := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < Q ∧ n = Q * t + r :=
    ⟨n / Q, n % Q, Nat.mod_lt _ hQ, (Nat.div_add_mod n Q).symm⟩
  simp only [shift _ _ _ _ hQ]
  have hd : 140 * r / Q < 140 := by
    rw [Nat.div_lt_iff_lt_mul hQ]; omega
  have := oddfin _ hd
  rw [red 10 14 r Q rfl (by norm_num), red 4 35 r Q rfl (by norm_num),
    red 14 10 r Q rfl (by norm_num), red 1 140 r Q rfl (by norm_num),
    red 20 7 r Q rfl (by norm_num), red 2 70 r Q rfl (by norm_num),
    red 7 20 r Q rfl (by norm_num)]
  omega

lemma fac (p x b : ℕ) (hp : p.Prime) (h : x < b) :
    (x !).factorization p = ∑ i ∈ Ico 1 b, x / p ^ i :=
  Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self p x) h)

lemma evendvd (m : ℕ) : (10*m)! * (7*m)! * (4*m)! ∣ (20*m)! * m ! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  rw [fac p (10*m) (20*m+1) hp (by omega), fac p (7*m) (20*m+1) hp (by omega),
    fac p (4*m) (20*m+1) hp (by omega), fac p (20*m) (20*m+1) hp (by omega),
    fac p m (20*m+1) hp (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := evenineq m (p^i) (pow_pos hp.pos _)
  simpa only [one_mul] using this

lemma odddvd (k : ℕ) :
    (5*(2*k+1))! * (2*(2*k+1))! * (7*(2*k+1))! * k ! ∣
      (10*(2*k+1))! * (2*k+1)! * (7*k+3)! * 2^(6*(2*k+1)) := by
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
    have le : ∀ x : ℕ, (x !).factorization 2 ≤ x := by
      intro x
      have := Nat.factorization_factorial_le_div_pred Nat.prime_two x
      simpa using this
    have h10 : ((10*(2*k+1))!).factorization 2
        = ((5*(2*k+1))!).factorization 2 + 5*(2*k+1) := by
      have := Nat.factorization_factorial_mul (n := 5*(2*k+1)) Nat.prime_two
      rw [show 10*(2*k+1) = 2 * (5*(2*k+1)) by ring]
      exact this
    have hpow : (2^(6*(2*k+1))).factorization 2 = 6*(2*k+1) :=
      Nat.factorization_pow_self Nat.prime_two
    have a := le (2*(2*k+1))
    have b := le (7*(2*k+1))
    have c := le k
    omega
  · have hpow : (2^(6*(2*k+1))).factorization p = 0 := by
      rw [Nat.factorization_pow]
      simp [Nat.prime_two.factorization, Ne.symm h2]
    rw [hpow, add_zero]
    set b := 20*(2*k+1)+1 with hb
    rw [fac p (5*(2*k+1)) b hp (by omega), fac p (2*(2*k+1)) b hp (by omega),
      fac p (7*(2*k+1)) b hp (by omega), fac p k b hp (by omega),
      fac p (10*(2*k+1)) b hp (by omega), fac p (2*k+1) b hp (by omega),
      fac p (7*k+3) b hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 < p^i := pow_pos hp.pos _
    generalize p^i = q at hq ⊢
    have := oddineq (2*k+1) (2*q) (by omega)
    have e1 : (7*k+3) / q = 7*(2*k+1) / (2*q) := by
      rw [← Nat.div_div_eq_div_mul]; congr 1; omega
    have e2 : k / q = 1*(2*k+1) / (2*q) := by
      rw [← Nat.div_div_eq_div_mul]; congr 1; omega
    have e3 : ∀ a : ℕ, 2 * a * (2*k+1) / (2*q) = a * (2*k+1) / q := by
      intro a
      rw [mul_assoc, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    rw [show 20 = 2 * 10 by norm_num, show 4 = 2 * 2 by norm_num,
      show 14 = 2 * 7 by norm_num] at this
    rw [show 10 * (2*k+1) / (2*q) = 5 * (2*k+1) / q from by
      rw [← e3 5]] at this
    simp only [e3] at this
    rw [e1, e2]
    have e4 : 2 * (2*k+1) / (2*q) = (2*k+1) / q :=
      Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)
    rw [e4] at this
    exact this

lemma half (j : ℕ) :
    Real.Gamma ((j:ℝ) + 1/2) = ((2*j)! : ℝ) * Real.sqrt Real.pi / (4^j * (j ! : ℝ)) := by
  induction j with
  | zero => simp [← Real.Gamma_one_half_eq]
  | succ j ih =>
    have h : ((j+1 : ℕ):ℝ) + 1/2 = ((j:ℝ) + 1/2) + 1 := by push_cast; ring
    rw [h, Real.Gamma_add_one (by positivity), ih,
      show 2*(j+1) = (2*j+1)+1 by ring, Nat.factorial_succ (2*j+1), Nat.factorial_succ (2*j),
      Nat.factorial_succ j]
    have : (j ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma factNat (x : ℝ) (m : ℕ) (h : x = m) : OeisA061164.fact x = (m ! : ℝ) := by
  rw [OeisA061164.fact, h, Real.Gamma_nat_eq_factorial]

end BdrA

open BdrA in
public theorem solution : type_of% @_root_.OeisA061164.a_div2_integer := by
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨c, hc⟩ := evendvd m
    refine ⟨(c : ℤ), ?_⟩
    rw [factNat _ (20*m) (by push_cast; ring), factNat _ m (by push_cast; ring),
      factNat _ (10*m) (by push_cast; ring), factNat _ (7*m) (by push_cast; ring),
      factNat _ (4*m) (by push_cast; ring)]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun x : ℕ => (x : ℝ)) hc
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨c, hc⟩ := odddvd m
    refine ⟨(c : ℤ), ?_⟩
    have h1 : OeisA061164.fact (((2*m+1 : ℕ) : ℝ)/2)
        = ((2*(m+1))! : ℝ) * Real.sqrt Real.pi / (4^(m+1) * ((m+1)! : ℝ)) := by
      rw [OeisA061164.fact, ← half (m+1)]
      congr 1; push_cast; ring
    have h2 : OeisA061164.fact (7*((2*m+1 : ℕ) : ℝ)/2)
        = ((2*(7*m+4))! : ℝ) * Real.sqrt Real.pi / (4^(7*m+4) * ((7*m+4)! : ℝ)) := by
      rw [OeisA061164.fact, ← half (7*m+4)]
      congr 1; push_cast; ring
    rw [h1, h2, factNat _ (10*(2*m+1)) (by push_cast; ring),
      factNat _ (5*(2*m+1)) (by push_cast; ring), factNat _ (2*(2*m+1)) (by push_cast; ring)]
    have f1 : (2*(m+1))! = (2*m+2) * (2*m+1)! := by
      rw [show 2*(m+1) = (2*m+1)+1 by ring, Nat.factorial_succ]
    have f2 : (2*(7*m+4))! = (14*m+8) * (7*(2*m+1))! := by
      rw [show 2*(7*m+4) = (7*(2*m+1))+1 by ring, Nat.factorial_succ]
      congr 1; ring
    have f3 : (m+1)! = (m+1) * m ! := Nat.factorial_succ m
    have f4 : (7*m+4)! = (7*m+4) * (7*m+3)! := Nat.factorial_succ (7*m+3)
    have f5 : (4:ℝ)^(7*m+4) = 4^(m+1) * 2^(6*(2*m+1)) := by
      rw [show (2:ℝ)^(6*(2*m+1)) = 4^(6*m+3) by
        rw [show 6*(2*m+1) = 2*(6*m+3) by ring, pow_mul]; norm_num, ← pow_add]
      congr 1; ring
    rw [f1, f2, f3, f4, f5]
    have := congrArg (fun x : ℕ => (x : ℝ)) hc
    have hs : Real.sqrt Real.pi ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
    linear_combination (14 * (m:ℝ) + 8) * this
