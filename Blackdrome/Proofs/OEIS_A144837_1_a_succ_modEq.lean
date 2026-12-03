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
import Blackdrome.Statements.OEIS_A144837_1

open Real

lemma lucas_real (k : ℕ) (hk : k ≠ 0) :
    (OeisA144837.lucas k : ℝ) = goldenRatio ^ k + goldenConj ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := goldenRatio_mul_fib_succ_add_fib j
  have h2 := goldenConj_mul_fib_succ_add_fib j
  have h3 := goldenRatio_add_goldenConj
  simp only [OeisA144837.lucas, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_add]
  rw [show j + 1 + 1 = j + 2 from rfl, Nat.fib_add_two, Nat.cast_add]
  linear_combination h1 + h2 - (Nat.fib (j + 1) : ℝ) * h3

lemma lucas_five_mul (m : ℕ) (hm : Odd m) :
    (OeisA144837.lucas (5 * m) : ℤ) =
      (OeisA144837.lucas m : ℤ) ^ 5 + 5 * (OeisA144837.lucas m : ℤ) ^ 3
        + 5 * (OeisA144837.lucas m : ℤ) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have key : (OeisA144837.lucas (5 * m) : ℝ) =
      (OeisA144837.lucas m : ℝ) ^ 5 + 5 * (OeisA144837.lucas m : ℝ) ^ 3
        + 5 * (OeisA144837.lucas m : ℝ) := by
    rw [lucas_real _ (by omega), lucas_real _ hm0]
    have huv : goldenRatio ^ m * goldenConj ^ m = -1 := by
      rw [← mul_pow, goldenRatio_mul_goldenConj, hm.neg_one_pow]
    rw [pow_mul', pow_mul' goldenConj]
    linear_combination (-5 * (goldenRatio ^ m + goldenConj ^ m) ^ 3
      + 5 * (goldenRatio ^ m + goldenConj ^ m) * (goldenRatio ^ m * goldenConj ^ m - 1)) * huv
  exact_mod_cast key

lemma a_succ_int (n : ℕ) :
    (OeisA144837.a (n + 1) : ℤ) =
      (OeisA144837.a n : ℤ) ^ 5 + 5 * (OeisA144837.a n : ℤ) ^ 3 + 5 * (OeisA144837.a n : ℤ) := by
  unfold OeisA144837.a
  rw [pow_succ', lucas_five_mul _ (Odd.pow (by decide))]

lemma dvd_sq_add_four (n : ℕ) : (5 : ℤ) ^ (2 * n + 1) ∣ (OeisA144837.a n : ℤ) ^ 2 + 4 := by
  induction n with
  | zero => rw [OeisA144837.a_0]; norm_num
  | succ n ih =>
    set x := (OeisA144837.a n : ℤ)
    have h5 : (5 : ℤ) ∣ x ^ 4 + 3 * x ^ 2 + 1 := by
      have : (5 : ℤ) ∣ x ^ 2 + 4 := (dvd_pow_self 5 (by omega)).trans ih
      have e : x ^ 4 + 3 * x ^ 2 + 1 = (x ^ 2 + 4) * (x ^ 2 - 1) + 5 := by ring
      rw [e]; exact dvd_add (this.mul_right _) dvd_rfl
    rw [a_succ_int, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]
    have e : (x ^ 5 + 5 * x ^ 3 + 5 * x) ^ 2 + 4 = (x ^ 2 + 4) * (x ^ 4 + 3 * x ^ 2 + 1) ^ 2 := by
      ring
    rw [e]
    exact mul_dvd_mul ih (pow_dvd_pow_of_dvd h5 2)

theorem solution : type_of% @_root_.OeisA144837.a_succ_modEq := by
  intro r n hrn
  rw [Nat.modEq_iff_dvd]
  push_cast
  have h := (pow_dvd_pow (5 : ℤ) (show n + r + 1 ≤ 2 * n + 1 by omega)).trans (dvd_sq_add_four n)
  rw [a_succ_int]
  have e : (OeisA144837.a n : ℤ) - ((OeisA144837.a n : ℤ) ^ 5 + 5 * (OeisA144837.a n : ℤ) ^ 3
      + 5 * (OeisA144837.a n : ℤ)) =
      ((OeisA144837.a n : ℤ) ^ 2 + 4) * (-(OeisA144837.a n : ℤ) * ((OeisA144837.a n : ℤ) ^ 2 + 1)) := by
    ring
  rw [e]
  exact h.mul_right _
