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
import Blackdrome.Statements.OEIS_A341239_1

open OeisA341239

lemma bd_lt_of_sq_lt {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith

lemma bd_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  have hc := not_le.mp hc
  nlinarith

theorem solution : type_of% @_root_.OeisA341239.a_bounds := by
  intro n hn
  set s : ℝ := Real.sqrt 2 with hs_def
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : s < 2 := by nlinarith
  set m : ℕ := Nat.sqrt (2 * n ^ 2) with hm_def
  set k : ℕ := Nat.sqrt (2 * m ^ 2) with hk_def
  have ha : a n = m + k := rfl

  have hm1 : m ^ 2 ≤ 2 * n ^ 2 := Nat.sqrt_le' _
  have hm2 : 2 * n ^ 2 < (m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hk1 : k ^ 2 ≤ 2 * m ^ 2 := Nat.sqrt_le' _
  have hk2 : 2 * m ^ 2 < (k + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn

  have rm1 : (m : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hm1
  have rm2 : 2 * (n : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hm2
  have rk1 : (k : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by exact_mod_cast hk1
  have rk2 : 2 * (m : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hk2
  have hsn : (s * n) ^ 2 = 2 * (n : ℝ) ^ 2 := by rw [mul_pow, hs2]
  have hsm : (s * m) ^ 2 = 2 * (m : ℝ) ^ 2 := by rw [mul_pow, hs2]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k

  have A1 : (m : ℝ) ≤ s * n := bd_le_of_sq_le (by positivity) (by rw [hsn]; exact rm1)
  have A2 : s * n < (m : ℝ) + 1 := bd_lt_of_sq_lt (by positivity) (by rw [hsn]; exact rm2)

  have A1' : (m : ℝ) < s * n := by
    refine lt_of_le_of_ne A1 ?_
    intro h
    have hirr : Irrational (s * (n : ℝ)) := by
      have := irrational_sqrt_two.mul_natCast (m := n) (by omega)
      simpa [hs_def] using this
    exact hirr.ne_nat m h.symm

  have B1 : (k : ℝ) ≤ s * m := bd_le_of_sq_le (by positivity) (by rw [hsm]; exact rk1)
  have B2 : s * m < (k : ℝ) + 1 := bd_lt_of_sq_lt (by positivity) (by rw [hsm]; exact rk2)

  have hssn : s * (s * n) = 2 * n := by rw [← mul_assoc, ← sq, hs2]
  have C1 : s * m < 2 * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left A1' hs0
    linarith
  have C2 : 2 * (n : ℝ) - s < s * m := by
    have := mul_lt_mul_of_pos_left A2 hs0
    nlinarith

  have D1 : (k : ℝ) < 2 * n := by linarith
  have D2 : 2 * (n : ℝ) - 3 < k := by linarith
  have E1 : k + 1 ≤ 2 * n := by
    have : (k : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have E2 : 2 * n ≤ k + 2 := by
    have : ((2 * n : ℕ) : ℝ) < ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
    have : 2 * n < k + 3 := by exact_mod_cast this
    omega
  have F1 : (k : ℝ) + 1 ≤ 2 * n := by exact_mod_cast E1
  have F2 : 2 * (n : ℝ) ≤ k + 2 := by exact_mod_cast E2
  rw [ha]
  push_cast
  constructor
  · nlinarith
  · nlinarith
