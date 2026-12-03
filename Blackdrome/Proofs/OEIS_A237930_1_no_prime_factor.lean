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
import Blackdrome.Statements.OEIS_A237930_1

lemma bd_two_a (n : ℕ) : 2 * OeisA237930.a n + 1 = 7 * 3 ^ n := by
  unfold OeisA237930.a
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 3 ^ n % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [pow_succ]
  omega

lemma bd_sq_mod (p q r : ℕ) (hr : p % q = r) : ((p : ℕ) : ZMod q) = (r : ZMod q) := by
  rw [← hr, ZMod.natCast_mod]

lemma bd_z3a : IsSquare ((1 : ℕ) : ZMod 3) := by decide
lemma bd_z3b : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by decide
lemma bd_z7 (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 6) : ¬ IsSquare ((r : ℕ) : ZMod 7) := by
  rcases hr with rfl | rfl | rfl <;> decide
lemma bd_z7' (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 4) : IsSquare ((r : ℕ) : ZMod 7) := by
  rcases hr with rfl | rfl | rfl <;> decide

lemma bd_three_sq (p : ℕ) [hp : Fact p.Prime]
    (h : p % 84 = 11 ∨ p % 84 = 13 ∨ p % 84 = 23 ∨ p % 84 = 61 ∨ p % 84 = 71 ∨ p % 84 = 73) :
    IsSquare ((3 : ℕ) : ZMod p) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num)]
    have : p % 3 = 1 := by omega
    rw [bd_sq_mod p 3 1 this]
    exact bd_z3a
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) (by omega)]
    have : p % 3 = 2 := by omega
    rw [bd_sq_mod p 3 2 this]
    exact bd_z3b

lemma bd_seven_nsq (p : ℕ) [hp : Fact p.Prime]
    (h : p % 84 = 11 ∨ p % 84 = 13 ∨ p % 84 = 23 ∨ p % 84 = 61 ∨ p % 84 = 71 ∨ p % 84 = 73) :
    ¬ IsSquare ((7 : ℕ) : ZMod p) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num)]
    rw [bd_sq_mod p 7 (p % 7) rfl]
    exact bd_z7 _ (by omega)
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) (by omega)]
    rw [bd_sq_mod p 7 (p % 7) rfl]
    exact not_not.2 (bd_z7' _ (by omega))

theorem solution : type_of% @_root_.OeisA237930.no_prime_factor := by
  intro n p hp h hdvd
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((OeisA237930.a n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  have hc : ((2 * OeisA237930.a n + 1 : ℕ) : ZMod p) = ((7 * 3 ^ n : ℕ) : ZMod p) := by
    rw [bd_two_a]
  push_cast at hc
  rw [h0] at hc
  simp only [mul_zero, zero_add] at hc
  obtain ⟨y, hy⟩ := bd_three_sq p h
  apply bd_seven_nsq p h
  push_cast at hy ⊢
  have hy' : (3 : ZMod p) ^ n = (y ^ n) ^ 2 := by rw [hy, ← pow_mul, ← sq, ← pow_mul, mul_comm]
  rw [hy'] at hc
  have hyn : y ^ n ≠ 0 := by
    intro hz; rw [hz] at hc; simp at hc
  refine ⟨(y ^ n)⁻¹, ?_⟩
  field_simp
  linear_combination hc.symm
