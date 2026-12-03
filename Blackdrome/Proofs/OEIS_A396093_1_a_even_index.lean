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
import Blackdrome.Statements.OEIS_A396093_1

namespace BdrA396093

theorem choose_even_odd (m k : ℕ) : 2 ∣ Nat.choose (2 * m) (2 * k + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := Nat.add_one_mul_choose_eq (2 * m' + 1) (2 * k)
    have e : 2 * (m' + 1) = 2 * m' + 1 + 1 := by ring
    rw [e]
    have h2 : 2 ∣ Nat.choose (2 * m' + 1 + 1) (2 * k + 1) * (2 * k + 1) := by
      rw [← h]; exact ⟨(m' + 1) * Nat.choose (2 * m' + 1) (2 * k), by ring⟩
    have hc : Nat.Coprime 2 (2 * k + 1) := by
      rw [Nat.coprime_two_left]
      exact ⟨k, rfl⟩
    exact hc.dvd_of_dvd_mul_right h2

theorem choose_even_odd' (a b : ℕ) (ha : Even a) (hb : Odd b) : 2 ∣ Nat.choose a b := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hb
  have : m + m = 2 * m := by ring
  rw [this]; exact choose_even_odd m k

end BdrA396093

theorem solution : type_of% @_root_.OeisA396093.a_even_index := by
  intro n hn
  unfold OeisA396093.a
  apply Finset.dvd_sum
  intro i hi
  apply Finset.dvd_sum
  intro j hj
  simp only [Finset.mem_Icc] at hi hj
  rcases Nat.even_or_odd i with hie | hio
  · rcases Nat.even_or_odd j with hje | hjo
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (even_iff_two_dvd.mp hje) _) _
    · apply Dvd.dvd.mul_left
      apply BdrA396093.choose_even_odd'
      · obtain ⟨r, hr⟩ := hie; obtain ⟨s, hs⟩ := hjo
        exact ⟨r + s, by omega⟩
      · exact ⟨j - 1, by omega⟩
  · apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    apply BdrA396093.choose_even_odd'
    · obtain ⟨r, hr⟩ := hio
      exact ⟨n + r, by omega⟩
    · exact ⟨i - 1, by omega⟩
