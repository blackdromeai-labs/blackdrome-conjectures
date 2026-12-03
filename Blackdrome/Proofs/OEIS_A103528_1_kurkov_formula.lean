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
import Blackdrome.Statements.OEIS_A103528_1

open OeisA103528

lemma bd_c_eq (x k : ℕ) : c x k = 2 ^ k * (x / 2 ^ k) := by
  unfold c
  have := Nat.div_add_mod x (2 ^ k)
  omega

lemma bd_c_zero (x k : ℕ) (h : x < 2 ^ k) : c x k = 0 := by
  rw [bd_c_eq, Nat.div_eq_of_lt h]; simp

lemma bd_b_ext (n N : ℕ) (hN : Nat.log 2 n + 1 ≤ N) :
    b n = ∑ k ∈ Finset.range N, c (n - k) k := by
  unfold b
  apply Finset.sum_subset (Finset.range_subset_range.2 hN)
  intro k hk hk'
  simp only [Finset.mem_range, not_lt] at hk hk'
  apply bd_c_zero
  have : n < 2 ^ k := Nat.lt_pow_of_log_lt (by norm_num) (by omega)
  omega

lemma bd_c_step (x k : ℕ) :
    (c (x + 1) k : ℤ) - c x k = if 2 ^ k ∣ x + 1 then (2 : ℤ) ^ k else 0 := by
  rw [bd_c_eq, bd_c_eq, Nat.succ_div]
  split_ifs <;> push_cast <;> ring

lemma bd_log_le (m : ℕ) : Nat.log 2 m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : m < 2 ^ m := Nat.lt_two_pow_self
    have := Nat.log_lt_of_lt_pow (by omega) this
    omega

theorem solution : type_of% @_root_.OeisA103528.kurkov_formula := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := bd_b_ext (m + 1) (m + 2) (by have := bd_log_le (m + 1); omega)
  have h2 := bd_b_ext (m + 1 - 1) (m + 2) (by have := bd_log_le (m + 1 - 1); omega)
  simp only [Nat.add_sub_cancel] at h2
  rw [Nat.add_sub_cancel, h1, h2]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ]
  have hz : m + 1 - (m + 1) = m - (m + 1) := by omega
  rw [hz, sub_self, add_zero]
  have hstep : ∀ k ∈ Finset.range (m + 1),
      ((c (m + 1 - k) k : ℕ) : ℤ) - ((c (m - k) k : ℕ) : ℤ)
        = if 2 ^ k ∣ m + 1 - k then (2 : ℤ) ^ k else 0 := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have e1 : m + 1 - k = (m - k) + 1 := by omega
    rw [e1, bd_c_step]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_succ']
  unfold a
  rw [Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, pow_zero, one_dvd, if_true]
  push_cast
  rw [Finset.mul_sum]
  have : ∀ k ∈ Finset.range m,
      (2 : ℤ) * (if 2 ^ (1 + k) ∣ m + 1 - (1 + k) then ((2 : ℤ) ^ (1 + k - 1)) else 0)
        = if 2 ^ (k + 1) ∣ m + 1 - (k + 1) then (2 : ℤ) ^ (k + 1) else 0 := by
    intro k _
    rw [add_comm 1 k, Nat.add_sub_cancel]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [show 1 + m - (1 + x) = m - x by omega]
