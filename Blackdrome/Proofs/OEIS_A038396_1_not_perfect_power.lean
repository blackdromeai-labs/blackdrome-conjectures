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

public import Blackdrome.Statements.OEIS_A038396_1
import Blackdrome.Statements.OEIS_A038396_1

lemma a_mod_four (n : ℕ) : OeisA038396.a (n + 1) % 4 = 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have hne : OeisA038396.a (n + 1) ≠ 0 := by
      intro h
      rw [h] at ih
      simp at ih
    have hL : (Nat.digits 10 (OeisA038396.a (n + 1))).length ≠ 0 := by
      simp [Nat.digits_eq_nil_iff_eq_zero, hne]
    obtain ⟨L, hL'⟩ := Nat.exists_eq_succ_of_ne_zero hL
    rw [OeisA038396.a, hL']
    have h4 : 4 ∣ 2 * (n + 1 + 1) * 10 ^ (L + 1) := by
      refine ⟨(n + 1 + 1) * 10 ^ L * 5, ?_⟩
      rw [pow_succ]
      ring
    rw [Nat.succ_eq_add_one, Nat.add_mod, Nat.mod_eq_zero_of_dvd h4, ih]

public theorem solution : type_of% @_root_.OeisA038396.not_perfect_power := by
  intro n hn m k hk h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2 := a_mod_four t
  rw [h] at h2
  rcases Nat.even_or_odd m with hm | hm
  · have h4 : 4 ∣ m ^ k := by
      have : 2 ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hm.two_dvd 2
      exact dvd_trans this (pow_dvd_pow m hk)
    omega
  · have hodd : Odd (m ^ k) := hm.pow
    rw [Nat.odd_iff] at hodd
    omega
