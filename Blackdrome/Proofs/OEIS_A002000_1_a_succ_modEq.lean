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
import Blackdrome.Statements.OEIS_A002000_1

namespace OeisA002000Sol

open OeisA002000

lemma a_mod9 (n : ℕ) : a n % 9 = 7 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    show (a n * (a n ^ 2 - 3)) % 9 = 7
    have h : a n = 9 * (a n / 9) + 7 := by omega
    rw [h]
    have : (9 * (a n / 9) + 7) * ((9 * (a n / 9) + 7) ^ 2 - 3)
        = 7 + 9 * (81 * (a n / 9) ^ 3 + 189 * (a n / 9) ^ 2 + 144 * (a n / 9) + 35) := by
      ring
    rw [this, Int.add_mul_emod_self_left]
    decide

lemma three_dvd (n : ℕ) : (3 : ℤ) ∣ a n ^ 2 - 1 := by
  obtain ⟨q, h⟩ : ∃ q : ℤ, a n = 9 * q + 7 := ⟨a n / 9, by have := a_mod9 n; omega⟩
  refine ⟨27 * q ^ 2 + 42 * q + 16, ?_⟩
  rw [h]; ring

lemma key (n : ℕ) : (3 : ℤ) ^ (2 * n + 2) ∣ a n ^ 2 - 4 := by
  induction n with
  | zero => exact ⟨5, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨k, hk⟩ := three_dvd n
    refine ⟨c * k ^ 2, ?_⟩
    have e : a (n + 1) ^ 2 - 4 = (a n ^ 2 - 4) * (a n ^ 2 - 1) ^ 2 := by
      show (a n * (a n ^ 2 - 3)) ^ 2 - 4 = _
      ring
    rw [e, hc, hk]
    ring

end OeisA002000Sol

theorem solution : type_of% @_root_.OeisA002000.a_succ_modEq := by
  intro r n h
  have hd : (3 : ℤ) ^ (n + r + 2) ∣ OeisA002000.a (n + 1) - OeisA002000.a n := by
    have e : OeisA002000.a (n + 1) - OeisA002000.a n
        = OeisA002000.a n * (OeisA002000.a n ^ 2 - 4) := by
      show OeisA002000.a n * (OeisA002000.a n ^ 2 - 3) - OeisA002000.a n = _
      ring
    rw [e]
    exact Dvd.dvd.mul_left
      ((pow_dvd_pow 3 (by omega : n + r + 2 ≤ 2 * n + 2)).trans (OeisA002000Sol.key n)) _
  exact (Int.modEq_iff_dvd.mpr hd).symm
