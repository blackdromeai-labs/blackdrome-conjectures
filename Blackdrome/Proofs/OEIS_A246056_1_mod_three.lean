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
import Blackdrome.Statements.OEIS_A246056_1

open Polynomial

namespace BdrA246056

theorem central_mod3 (m : ℕ) :
    ((-1 : ZMod 3) ^ m * ((2 * m).choose m : ZMod 3)) =
      if 2 ∉ Nat.digits 3 m then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hl := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m) (k := m) (p := 3))
    rw [Nat.digits_def' (by norm_num) hm, hl]
    set q := m / 3 with hq
    have hq3 : q < m := Nat.div_lt_self hm (by norm_num)
    have IH := ih q hq3
    have hmq : m = 3 * q + m % 3 := (Nat.div_add_mod m 3).symm
    have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hrr : m % 3
    · have h1 : 2 * m % 3 = 0 := by omega
      have h2 : 2 * m / 3 = 2 * q := by omega
      rw [h1, h2, hmq, pow_add, pow_mul]
      simp only [Nat.choose_self, one_mul, pow_zero, mul_one]
      rw [show ((-1 : ZMod 3) ^ 3) = -1 by norm_num]
      simpa using IH
    · have h1 : 2 * m % 3 = 2 := by omega
      have h2 : 2 * m / 3 = 2 * q := by omega
      rw [h1, h2, hmq, pow_add, pow_mul]
      rw [show ((-1 : ZMod 3) ^ 3) = -1 by norm_num]
      simp only [List.mem_cons, show (2 : ℕ) ≠ 1 by norm_num, false_or]
      rw [← IH, Nat.cast_mul, show Nat.choose 2 1 = 2 by rfl]
      rw [show ((2 : ℕ) : ZMod 3) = -1 from rfl]
      ring
    · have h1 : 2 * m % 3 = 1 := by omega
      rw [h1]
      simp
end BdrA246056

open BdrA246056 in
theorem solution : type_of% @_root_.OeisA246056.mod_three := by
  intro n
  refine (ZMod.intCast_eq_intCast_iff _ _ 3).mp ?_

  have h1 : ((OeisA246056.a n : ℤ) : ZMod 3) =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ZMod 3)) ^ 2 * (-1) ^ j := by
    unfold OeisA246056.a
    rw [Finset.sum_range_succ']
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp only [h3, pow_succ, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, pow_zero,
      one_mul, Nat.sub_zero, Nat.cast_ofNat, mul_zero, Nat.choose_self, Nat.cast_one, one_pow,
      mul_one, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (2 : ZMod 3) = -1 by decide]

  have h2 : ∑ j ∈ Finset.range (n + 1), ((n.choose j : ZMod 3)) ^ 2 * (-1) ^ j =
      (((X + 1) ^ n * (X + C (-1)) ^ n : (ZMod 3)[X])).coeff n := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_X_add_one_pow, coeff_X_add_C_pow, Nat.sub_sub_self hj', Nat.choose_symm hj']
    ring
  have h3 : ((X + 1) ^ n * (X + C (-1)) ^ n : (ZMod 3)[X]) =
      expand (ZMod 3) 2 ((X + C (-1)) ^ n) := by
    rw [← mul_pow, map_pow]
    congr 1
    simp only [map_add, expand_X, C_neg, C_1, map_neg, map_one]
    ring
  rw [h1, h2, h3, coeff_expand (by norm_num), coeff_X_add_C_pow]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    have hm : 2 * m / 2 = m := by omega
    have hm' : 2 * m - m = m := by omega
    rw [if_pos (dvd_mul_right 2 m), hm, hm', central_mod3 m]
    have he : Even (2 * m) := even_two_mul m
    by_cases hd : 2 ∉ Nat.digits 3 m
    · simp [hd, he]
    · simp [hd]
  · rw [if_neg hn]
    have : ¬ Even n := fun h => hn (even_iff_two_dvd.mp h)
    simp [this]
