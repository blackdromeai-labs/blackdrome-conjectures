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
import Blackdrome.Statements.OEIS_A091817_1

open Finset

namespace BdrSol

def N : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1) * N n + n.factorial

lemma harmonic_mul (n : ℕ) : (harmonic n : ℚ) * n.factorial = N n := by
  induction n with
  | zero => simp [N]
  | succ n ih =>
    rw [harmonic_succ, N, Nat.factorial_succ]
    push_cast
    rw [← ih]
    field_simp

lemma natCast_ne_zero_of_lt (p : ℕ) [Fact p.Prime] (k : ℕ) (h0 : 0 < k) (hk : k < p) :
    (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

lemma N_zmod (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (N n : ZMod p) = n.factorial * ∑ i ∈ range n, ((i + 1 : ℕ) : ZMod p)⁻¹ := by
  induction n with
  | zero => simp [N]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p _ (by omega) hn
    rw [N, sum_range_succ, Nat.cast_add, Nat.cast_mul, ih (by omega), Nat.factorial_succ,
      Nat.cast_mul]
    have h2 : ((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h1
    linear_combination (-(n.factorial : ZMod p)) * h2

lemma sum_full (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod p)⁻¹ = 0 := by
  set T := ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod p)⁻¹ with hT
  have hrefl := sum_range_reflect (fun i => ((i + 1 : ℕ) : ZMod p)⁻¹) (p - 1)
  have hneg : ∑ j ∈ range (p - 1), ((p - 1 - 1 - j + 1 : ℕ) : ZMod p)⁻¹ = -T := by
    rw [hT, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have hadd : ((p - 1 - 1 - j + 1 : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add]
      have : p - 1 - 1 - j + 1 + (j + 1) = p := by omega
      rw [this, ZMod.natCast_self]
    rw [eq_neg_of_add_eq_zero_left hadd, inv_neg]
  rw [hneg] at hrefl
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have : (2 : ZMod p) * T = 0 := by linear_combination -hrefl
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h2
  · exact h

lemma sum_part (n : ℕ) [Fact (n + 3).Prime] (h5 : 5 ≤ n + 3) :
    2 * ∑ i ∈ range n, ((i + 1 : ℕ) : ZMod (n + 3))⁻¹ = 3 := by
  have hf := sum_full (n + 3) h5
  have e : n + 3 - 1 = n + 1 + 1 := by omega
  rw [e, sum_range_succ, sum_range_succ] at hf
  have ha : ((n + 1 : ℕ) : ZMod (n + 3)) = -2 := by
    have : ((n + 1 : ℕ) : ZMod (n + 3)) + 2 = 0 := by
      have h := ZMod.natCast_self (n + 3)
      push_cast at h ⊢
      linear_combination h
    linear_combination this
  have hb : ((n + 1 + 1 : ℕ) : ZMod (n + 3)) = -1 := by
    have : ((n + 1 + 1 : ℕ) : ZMod (n + 3)) + 1 = 0 := by
      have h := ZMod.natCast_self (n + 3)
      push_cast at h ⊢
      linear_combination h
    linear_combination this
  rw [ha, hb] at hf
  have h2 : (2 : ZMod (n + 3)) ≠ 0 := by
    have := natCast_ne_zero_of_lt (n + 3) 2 (by norm_num) (by omega)
    exact_mod_cast this
  have h22 : (2 : ZMod (n + 3)) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  rw [inv_neg, inv_neg, inv_one] at hf
  linear_combination 2 * hf + h22

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA091817.p_dvd := by
  intro p hp h5
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  have := Fact.mk hp
  simp only [Nat.add_sub_cancel]
  set H := harmonic n with hH
  have key : (H.num : ℤ) * n.factorial = (N n : ℤ) * H.den := by
    have h1 := harmonic_mul n
    rw [← hH] at h1
    have h3 : H * H.den = H.num := Rat.mul_den_eq_num H
    have : (H.num : ℚ) * n.factorial = (N n : ℚ) * H.den := by
      rw [← h3, ← h1]
      ring
    exact_mod_cast this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have keyz := congrArg (fun z : ℤ => (z : ZMod (n + 3))) key
  simp only [Int.cast_mul, Int.cast_natCast] at keyz
  rw [N_zmod (n + 3) n (by omega)] at keyz
  have hS := sum_part n h5
  have hu : (n.factorial : ZMod (n + 3)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd ((Nat.Prime.dvd_factorial hp).mp h) (by omega)
  apply mul_left_cancel₀ hu
  push_cast
  linear_combination 2 * keyz + (n.factorial : ZMod (n + 3)) * (H.den : ZMod (n + 3)) * hS
