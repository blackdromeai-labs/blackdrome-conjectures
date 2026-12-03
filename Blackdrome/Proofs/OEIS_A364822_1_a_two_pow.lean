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
import Blackdrome.Statements.OEIS_A364822_1

namespace OeisA364822Sol
open OeisA364822

lemma bList_length (m : ℕ) : (bList m).length = m + 1 := by
  induction m with
  | zero => simp [bList]
  | succ m ih => simp [bList, ih]

lemma bList_last (m : ℕ) :
    (bList (m + 1)).getD (m + 1) 0 =
      2 + 2 * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => (m + 1 - j) % 2 = 1),
        (m + 1).choose j * (bList m).getD j 0 := by
  rw [bList]
  rw [List.getD_append_right _ _ _ _ (by rw [bList_length])]
  simp [bList_length]

lemma two_pow_dvd_choose_odd (m k : ℕ) (hk : k % 2 = 1) : 2 ^ m ∣ (2 ^ m).choose k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hpos : 0 < 2 ^ m := by positivity
  obtain ⟨n', hn'⟩ : ∃ n', 2 ^ m = n' + 1 := ⟨2 ^ m - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq n' k'
  have hcop : Nat.Coprime (2 ^ m) (k' + 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hk
  apply hcop.dvd_of_dvd_mul_left
  rw [hn', mul_comm, ← h]
  exact Dvd.intro _ rfl

end OeisA364822Sol

open OeisA364822 OeisA364822Sol in
theorem solution : type_of% @_root_.OeisA364822.a_two_pow := by
  intro m
  have hpos : 0 < 2 ^ m := by positivity
  obtain ⟨n', hn'⟩ : ∃ n', 2 ^ m = n' + 1 := ⟨2 ^ m - 1, by omega⟩
  have hS : 2 ^ m ∣ ∑ j ∈ (Finset.range (n' + 1)).filter (fun j => (n' + 1 - j) % 2 = 1),
      (n' + 1).choose j * (bList n').getD j 0 := by
    apply Finset.dvd_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    apply Dvd.dvd.mul_right
    rw [← hn', ← Nat.choose_symm (by rw [hn']; omega)]
    exact two_pow_dvd_choose_odd m _ (by rw [hn']; exact hj.2)
  unfold a
  rw [if_neg (by omega), hn', bList_last]
  obtain ⟨c, hc⟩ := hS
  rw [hc, show (2 + 2 * (2 ^ m * c)) / 2 = 1 + 2 ^ m * c by omega, ← hn']
  exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨c, by omega⟩ |>.symm
