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
import Blackdrome.Statements.OEIS_A057015_1

theorem solution : type_of% @_root_.OeisA057015.dvd_ten := by
  intro k hk h2
  obtain ⟨h1, -, -, h9⟩ := hk
  have hsq : 9 ≤ k ^ 2 := by nlinarith
  have hk2 : k % 2 = 0 := by
    by_contra hne
    have hd : 2 ∣ k ^ 2 + 1 := by
      have : k % 2 = 1 := by omega
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, this]
    rcases h1.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have hk5 : k % 5 = 0 := by
    by_contra hne
    have : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases this with h | h | h | h
    · have hd : 5 ∣ k ^ 2 + 9 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h]
      rcases h9.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
    · have hd : 5 ∣ k ^ 2 + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h]
      rcases h1.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
    · have hd : 5 ∣ k ^ 2 + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h]
      rcases h1.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
    · have hd : 5 ∣ k ^ 2 + 9 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h]
      rcases h9.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
  omega
