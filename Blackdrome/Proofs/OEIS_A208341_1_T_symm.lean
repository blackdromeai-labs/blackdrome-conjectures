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
import Blackdrome.Statements.OEIS_A208341_1

theorem solution : type_of% @_root_.OeisA208341.T_symm := by
  intro n k h
  unfold OeisA208341.T
  have h1 : n - (n - k) = k := by omega
  rw [h1, Finset.sum_mul]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (n - k + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : 2 ^ (n - k - i) = 2 ^ (k - i) * 2 ^ (n - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  · intro i _ hi
    have : k < i := by simpa [Nat.lt_succ_iff] using hi
    simp [Nat.choose_eq_zero_of_lt this]
