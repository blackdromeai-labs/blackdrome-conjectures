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

public import Blackdrome.Statements.OEIS_A000033_1
import Blackdrome.Statements.OEIS_A000033_1

open Polynomial Finset

lemma choose_second_diff (p : ℕ) [Fact p.Prime] (N m : ℕ) (hm : m < 2 * p) :
    ((N + 2 * p).choose m : ZMod p) - 2 * ((N + p).choose m : ZMod p)
      + (N.choose m : ZMod p) = 0 := by
  have key : ((X : (ZMod p)[X]) + 1) ^ (N + 2 * p) - 2 * (X + 1) ^ (N + p) + (X + 1) ^ N
      = (X + 1) ^ N * X ^ (2 * p) := by
    have h : ((X : (ZMod p)[X]) + 1) ^ p = X ^ p + 1 := by
      rw [add_pow_char, one_pow]
    rw [pow_add, pow_add, two_mul p, pow_add (X + 1 : (ZMod p)[X]), pow_add (X : (ZMod p)[X]), h]
    ring
  have h2 := congrArg (fun q : (ZMod p)[X] => q.coeff m) key
  simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_add_one_pow] at h2
  rw [h2, coeff_mul_X_pow', if_neg (by omega)]

def term (p n j : ℕ) : ZMod p :=
  (-1) ^ j * (2 * (j : ZMod p) + 1) * (j.factorial : ZMod p) *
    ((n - 1 + j).choose (2 * j + 1) : ZMod p)

lemma a_cast (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ((OeisA000033.a n : ℤ) : ZMod p) = (n : ZMod p) * (-1) ^ n * ∑ j ∈ range p, term p n j := by
  have h1 : ∑ j ∈ range p, term p n j = ∑ j ∈ range (n - 1), term p n j := by
    have A : ∑ j ∈ range p, term p n j = ∑ j ∈ range (n + p), term p n j := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range, not_lt] at hj
      have : (j.factorial : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_factorial (Fact.out : p.Prime).pos hj
      simp [term, this]
    have B : ∑ j ∈ range (n - 1), term p n j = ∑ j ∈ range (n + p), term p n j := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range, not_lt] at hj
      have : (n - 1 + j).choose (2 * j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [term, this]
    rw [A, B]
  rw [h1, mul_assoc, mul_sum]
  unfold OeisA000033.a
  push_cast
  congr 1
  rw [← sum_range_reflect (fun j => (-1 : ZMod p) ^ n * term p n j) (n - 1)]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j + 2 := ⟨n - k - 2, by omega⟩
  have e1 : k + j + 2 - 1 - 1 - k = j := by omega
  have e2 : k + j + 2 - k - 2 = j := by omega
  have e3 : 2 * (k + j + 2) - k - 3 = k + 2 * j + 1 := by omega
  have e4 : k + j + 2 - 1 + j = k + 2 * j + 1 := by omega
  have e5 : (k + 2 * j + 1).choose (2 * j + 1) = (k + 2 * j + 1).choose k :=
    Nat.choose_symm_of_eq_add (by omega)
  have e6 : (-1 : ZMod p) ^ (k + j + 2) * (-1) ^ j = (-1) ^ k := by
    rw [← pow_add, show k + j + 2 + j = k + 2 * (j + 1) by omega, pow_add, pow_mul]
    simp
  simp only [term, e1, e2, e3, e4, e5]
  rw [← e6]
  push_cast
  ring

public theorem solution : type_of% @_root_.OeisA000033.a_dvd_prime := by
  intro p hp n hn
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [a_cast p n hn, a_cast p (n + p) (by omega), a_cast p (n + 2 * p) (by omega)]
  have hs : (-1 : ZMod p) ^ p = -1 := ZMod.pow_card _
  have hsum : ∑ j ∈ range p, term p (n + 2 * p) j - 2 * ∑ j ∈ range p, term p (n + p) j
      + ∑ j ∈ range p, term p n j = 0 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    have h := choose_second_diff p (n - 1 + j) (2 * j + 1) (by omega)
    have f1 : n + 2 * p - 1 + j = n - 1 + j + 2 * p := by omega
    have f2 : n + p - 1 + j = n - 1 + j + p := by omega
    simp only [term, f1, f2]
    linear_combination ((-1 : ZMod p) ^ j * (2 * (j : ZMod p) + 1) * (j.factorial : ZMod p)) * h
  have g1 : ((n + p : ℕ) : ZMod p) = n := by simp
  have g2 : ((n + 2 * p : ℕ) : ZMod p) = n := by simp
  have g3 : (-1 : ZMod p) ^ (n + p) = -(-1) ^ n := by rw [pow_add, hs]; ring
  have g4 : (-1 : ZMod p) ^ (n + 2 * p) = (-1) ^ n := by
    rw [pow_add, mul_comm 2, pow_mul, hs]; ring
  rw [g1, g2, g3, g4]
  linear_combination ((n : ZMod p) * (-1) ^ n) * hsum
