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
import Blackdrome.Statements.OEIS_A256370_1

theorem solution : type_of% @_root_.OeisA256370.mod_six := by
  intro n hn
  obtain ⟨hpos, hp⟩ := hn
  set S := n ^ 4 + (n + 1) ^ 4 + (n + 2) ^ 4 + (n + 3) ^ 4 + (n + 4) ^ 4 with hS
  have hbig : 3 < S := by
    have h4 : 4 ^ 4 ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have h2 : S % 2 = (n % 6 + 2) % 2 := by
    have : S % 2 = (n % 2 + 2) % 2 := by
      rw [hS]; simp [Nat.add_mod, Nat.pow_mod]
      have : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases (n % 2) <;> simp
    rw [this]; omega
  have h3' : (n + 2) % 3 ≠ 0 → S % 3 = 0 := by
    intro h
    have h1 : n % 3 ≠ 1 := by omega
    rw [hS]; simp [Nat.add_mod, Nat.pow_mod]
    have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : (n % 3) <;> simp_all
  have hnot2 : S % 2 ≠ 0 := by
    intro h
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 (Nat.dvd_of_mod_eq_zero h))
    omega
  have hnot3 : S % 3 ≠ 0 := by
    intro h
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
    omega
  have a : (n + 2) % 3 = 0 := by
    by_contra h; exact hnot3 (h3' h)
  omega
