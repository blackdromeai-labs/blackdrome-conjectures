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
import Blackdrome.Statements.OEIS_A295471_1

namespace BdrA295471

open Nat

lemma div_aux (k d N x q : ℕ) (hd : 0 < d) (hk : k * d = N) :
    k * x / q = (N * x / q) / d := by
  rw [Nat.div_div_eq_div_mul, ← hk, show k * d * x = k * x * d by ring,
    Nat.mul_div_mul_right _ _ hd]

lemma legendre (p k B : ℕ) [Fact p.Prime] (hk : k < B) :
    padicValNat p (k !) = ∑ i ∈ Finset.Ico 1 B, k / p ^ i :=
  padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self p k) hk)

lemma floor_even (m q : ℕ) :
    10 * m / q + 8 * m / q + 3 * m / q ≤ 20 * m / q + m / q := by
  have h1 := div_aux 20 6 120 m q (by norm_num) (by norm_num)
  have h2 := div_aux 1 120 120 m q (by norm_num) (by norm_num)
  have h3 := div_aux 10 12 120 m q (by norm_num) (by norm_num)
  have h4 := div_aux 8 15 120 m q (by norm_num) (by norm_num)
  have h5 := div_aux 3 40 120 m q (by norm_num) (by norm_num)
  rw [one_mul] at h2
  rw [h1, h2, h3, h4, h5]
  omega

lemma floor_odd (m q : ℕ) :
    5 * (2*m+1) / q + 4 * (2*m+1) / q + 3 * (2*m+1) / q + m / q ≤
      10 * (2*m+1) / q + (2*m+1) / q + (3*m+1) / q := by
  have h1 := div_aux 10 6 60 (2*m+1) q (by norm_num) (by norm_num)
  have h2 := div_aux 1 60 60 (2*m+1) q (by norm_num) (by norm_num)
  have h3 := div_aux 5 12 60 (2*m+1) q (by norm_num) (by norm_num)
  have h4 := div_aux 4 15 60 (2*m+1) q (by norm_num) (by norm_num)
  have h5 := div_aux 3 20 60 (2*m+1) q (by norm_num) (by norm_num)
  rw [one_mul] at h2
  have h6 : (3*m+1) / q = (60 * (2*m+1) / q) / 40 := by
    rw [Nat.div_div_eq_div_mul, show 60 * (2*m+1) = (6*m+3) * 20 by ring,
      show q * 40 = (2 * q) * 20 by ring, Nat.mul_div_mul_right _ _ (by norm_num),
      ← Nat.div_div_eq_div_mul]
    congr 1; omega
  have h7 : m / q = (60 * (2*m+1) / q) / 120 := by
    rw [Nat.div_div_eq_div_mul, show q * 120 = (2 * q) * 60 by ring,
      show 60 * (2*m+1) = (2*m+1) * 60 by ring, Nat.mul_div_mul_right _ _ (by norm_num),
      ← Nat.div_div_eq_div_mul]
    congr 1; omega
  rw [h1, h2, h3, h4, h5, h6, h7]
  generalize 60 * (2*m+1) / q = s
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 120 ∧ s = 120 * t + r :=
    ⟨s / 120, s % 120, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod s 120).symm⟩
  interval_cases r <;> omega

lemma dvd_even (m : ℕ) : (10*m) ! * (8*m) ! * (3*m) ! ∣ (20*m) ! * m ! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity)]
  have B : ∀ k, k ≤ 20 * m → padicValNat p (k !) = ∑ i ∈ Finset.Ico 1 (20*m+1), k / p ^ i :=
    fun k hk => legendre p k _ (by omega)
  rw [B (10*m) (by omega), B (8*m) (by omega), B (3*m) (by omega), B (20*m) (by omega),
    B m (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => floor_even m (p ^ i)

lemma v2_le (k : ℕ) : padicValNat 2 (k !) ≤ k := by
  have := Fact.mk Nat.prime_two
  have := sub_one_mul_padicValNat_factorial (p := 2) k
  omega

lemma dvd_odd (m : ℕ) :
    (5*(2*m+1)) ! * (4*(2*m+1)) ! * (3*(2*m+1)) ! * m ! ∣
      4 ^ (2*m+1) * (10*(2*m+1)) ! * (2*m+1) ! * (3*m+1) ! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity)]
  by_cases h2 : p = 2
  · subst h2
    have e1 : padicValNat 2 (4 ^ (2*m+1)) = 2 * (2*m+1) := by
      rw [show (4:ℕ) ^ (2*m+1) = 2 ^ (2 * (2*m+1)) by rw [pow_mul]; norm_num,
        padicValNat.prime_pow]
    have e2 : padicValNat 2 ((10*(2*m+1)) !) = padicValNat 2 ((5*(2*m+1)) !) + 5*(2*m+1) := by
      rw [show 10*(2*m+1) = 2 * (5*(2*m+1)) by ring, padicValNat_factorial_mul]
    have e3 : padicValNat 2 ((4*(2*m+1)) !) = padicValNat 2 ((2*m+1) !) + 3*(2*m+1) := by
      rw [show 4*(2*m+1) = 2 * (2 * (2*m+1)) by ring, padicValNat_factorial_mul,
        padicValNat_factorial_mul]
      ring
    have := v2_le (3*(2*m+1))
    have := v2_le m
    rw [e1, e2, e3]
    omega
  · have B : ∀ k, k ≤ 20 * (2*m+1) →
        padicValNat p (k !) = ∑ i ∈ Finset.Ico 1 (20*(2*m+1)+1), k / p ^ i :=
      fun k hk => legendre p k _ (by omega)
    have h4 : padicValNat p (4 ^ (2*m+1)) = 0 := by
      rw [padicValNat.pow _ _]
      simp only [mul_eq_zero]; right
      rw [padicValNat.eq_zero_iff]; right; right
      intro hd
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hd)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    rw [h4, zero_add, B (5*(2*m+1)) (by omega), B (4*(2*m+1)) (by omega), B (3*(2*m+1)) (by omega),
      B m (by omega), B (10*(2*m+1)) (by omega), B (2*m+1) (by omega), B (3*m+1) (by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => floor_odd m (p ^ i)

lemma fact_nat (k : ℕ) : OeisA295471.fact (k : ℝ) = (k ! : ℝ) := by
  unfold OeisA295471.fact; exact Real.Gamma_nat_eq_factorial k

lemma gamma_half (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 + 1 / 2) = ((2*k+1) ! : ℝ) * √Real.pi / (2 ^ (2*k+1) * (k ! : ℝ)) := by
  have h := Real.Gamma_mul_Gamma_add_half ((k : ℝ) + 1)
  rw [Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) * ((k : ℝ) + 1) = ((2*k+1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show (1 : ℝ) - (((2*k+1 : ℕ) : ℝ) + 1) = -((2*k+1 : ℕ) : ℝ) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at h
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity),
    show Real.Gamma ((k : ℝ) + 1 + 1 / 2) * (2 ^ (2*k+1) * (k ! : ℝ)) =
      ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 + 1 / 2)) * 2 ^ (2*k+1) by ring, h]
  field_simp

end BdrA295471

open Nat BdrA295471 in
theorem solution : type_of% @_root_.OeisA295471.a_div2_integer := by
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨((20*m)! * m ! / ((10*m)! * (8*m)! * (3*m)!) : ℕ), ?_⟩
    rw [Int.cast_natCast, Nat.cast_div (dvd_even m) (by positivity)]
    rw [show (10 : ℝ) * ((2*m : ℕ) : ℝ) = ((20*m : ℕ) : ℝ) by push_cast; ring,
      show ((2*m : ℕ) : ℝ) / 2 = ((m : ℕ) : ℝ) by push_cast; ring,
      show (5 : ℝ) * ((2*m : ℕ) : ℝ) = ((10*m : ℕ) : ℝ) by push_cast; ring,
      show (4 : ℝ) * ((2*m : ℕ) : ℝ) = ((8*m : ℕ) : ℝ) by push_cast; ring,
      show (3 : ℝ) * ((2*m : ℕ) : ℝ) / 2 = ((3*m : ℕ) : ℝ) by push_cast; ring,
      fact_nat, fact_nat, fact_nat, fact_nat, fact_nat]
    push_cast
    ring
  · refine ⟨(4 ^ (2*m+1) * (10*(2*m+1)) ! * (2*m+1) ! * (3*m+1) ! /
      ((5*(2*m+1)) ! * (4*(2*m+1)) ! * (3*(2*m+1)) ! * m !) : ℕ), ?_⟩
    rw [Int.cast_natCast, Nat.cast_div (dvd_odd m) (by positivity)]
    have ha : OeisA295471.fact (((2*m+1 : ℕ) : ℝ) / 2) =
        ((2*m+1) ! : ℝ) * √Real.pi / (2 ^ (2*m+1) * (m ! : ℝ)) := by
      unfold OeisA295471.fact
      rw [← gamma_half m]; congr 1; push_cast; ring
    have hb : OeisA295471.fact (3 * ((2*m+1 : ℕ) : ℝ) / 2) =
        ((2*(3*m+1)+1) ! : ℝ) * √Real.pi / (2 ^ (2*(3*m+1)+1) * ((3*m+1) ! : ℝ)) := by
      unfold OeisA295471.fact
      rw [← gamma_half (3*m+1)]; congr 1; push_cast; ring
    rw [ha, hb,
      show (10 : ℝ) * ((2*m+1 : ℕ) : ℝ) = ((10*(2*m+1) : ℕ) : ℝ) by push_cast; ring,
      show (5 : ℝ) * ((2*m+1 : ℕ) : ℝ) = ((5*(2*m+1) : ℕ) : ℝ) by push_cast; ring,
      show (4 : ℝ) * ((2*m+1 : ℕ) : ℝ) = ((4*(2*m+1) : ℕ) : ℝ) by push_cast; ring,
      fact_nat, fact_nat, fact_nat,
      show 2*(3*m+1)+1 = 3*(2*m+1) by ring]
    have h4 : (2:ℝ) ^ (3*(2*m+1)) = 2 ^ (2*m+1) * (4:ℝ) ^ (2*m+1) := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
    have hpi : √Real.pi ≠ 0 := by positivity
    push_cast
    rw [h4]
    field_simp
