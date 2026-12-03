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
import Blackdrome.Statements.OEIS_A373308_1

namespace OeisA373308Sol

open OeisA373308

theorem aux_dvd : ∀ f n : ℕ, n % 3 ≠ 0 → (3 : ℤ) ∣ aux f n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n ≠ 0 := by omega
    simp [aux, this]
  | succ f ih =>
    intro n hn
    have h0 : n ≠ 0 := by omega
    rw [aux, if_neg h0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · split_ifs with h
      · exact Dvd.dvd.mul_left (ih _ (by omega)) _
      · exact dvd_zero _
    · split_ifs with h
      · exact Dvd.dvd.mul_right (by simp [c3]) _
      · exact dvd_zero _
    · split_ifs with h
      · exact Dvd.dvd.mul_right (by simp [c3]) _
      · exact dvd_zero _
    · split_ifs with h
      · exact Dvd.dvd.mul_left (ih _ (by omega)) _
      · exact dvd_zero _

end OeisA373308Sol

theorem solution : type_of% @_root_.OeisA373308.a_three_mul_add := by
  intro n
  exact ⟨OeisA373308Sol.aux_dvd _ _ (by omega), OeisA373308Sol.aux_dvd _ _ (by omega)⟩
