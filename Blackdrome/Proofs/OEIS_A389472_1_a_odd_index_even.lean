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
import Blackdrome.Statements.OEIS_A389472_1

namespace OeisA389472

lemma step_length (L : List ℕ) : (step L).length = L.length + 1 := by
  simp [step]

lemma iter_length (n : ℕ) (L : List ℕ) : (step^[n] L).length = L.length + n := by
  induction n generalizing L with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, step_length]; omega

lemma step_getD (L : List ℕ) (i : ℕ) (h : i < L.length) : (step L).getD i 0 = L.getD i 0 := by
  simp only [step]
  rw [List.getD_append _ _ _ _ h]

lemma iter_getD (n : ℕ) (L : List ℕ) (i : ℕ) (h : i < L.length) :
    (step^[n] L).getD i 0 = L.getD i 0 := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih _ (by rw [step_length]; omega), step_getD _ _ h]

lemma S_stable (i j d : ℕ) (h : i < j + 2) :
    (step^[j + d] [1, 1]).getD i 0 = (step^[j] [1, 1]).getD i 0 := by
  rw [show j + d = d + j from by omega, Function.iterate_add_apply, iter_getD d]
  rw [iter_length]; simp; omega

lemma a_eq (k j : ℕ) (hk : 1 ≤ k) (h : k ≤ j + 2) : a k = (step^[j] [1, 1]).getD (k - 1) 0 := by
  unfold a
  rcases le_total k j with hkj | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [S_stable _ _ _ (by omega)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [S_stable _ _ _ (by omega)]

lemma step_last (L : List ℕ) : (step L).getD L.length 0 =
    ∑ k ∈ Finset.Icc 1 ((L.length + 1 + 2) / 2),
      L.getD (k - 1) 0 * Nat.choose k (L.length + 1 + 2 - 2 * k) := by
  simp [step]

lemma a_rec (m : ℕ) (hm : 3 ≤ m) :
    a m = ∑ k ∈ Finset.Icc 1 ((m + 2) / 2), a k * Nat.choose k (m + 2 - 2 * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have hl : (step^[j] [1, 1]).length = j + 2 := by rw [iter_length]; simp; omega
  rw [a_eq (j + 3) (j + 1) (by omega) (by omega), Function.iterate_succ_apply',
    show j + 3 - 1 = (step^[j] [1, 1]).length by omega, step_last, hl]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [a_eq k j (by omega) (by omega)]

lemma choose_even_odd (j r : ℕ) (hr : Odd r) : 2 ∣ Nat.choose (2 * j) r := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨t, rfl⟩ := hr
    exact ⟨0, Nat.choose_zero_succ _⟩
  obtain ⟨t, rfl⟩ := hr
  have key := Nat.add_one_mul_choose_eq (2 * j - 1) (2 * t)
  rw [show 2 * j - 1 + 1 = 2 * j by omega] at key
  have h2 : 2 ∣ Nat.choose (2 * j) (2 * t + 1) * (2 * t + 1) := by
    rw [← key]; exact Dvd.dvd.mul_right (Dvd.intro j rfl) _
  have hc : Nat.Coprime 2 (2 * t + 1) := by
    rw [Nat.coprime_comm]
    exact (Nat.coprime_mul_left_add_left 1 2 t).mpr (Nat.coprime_one_left 2)
  exact hc.dvd_of_dvd_mul_right h2

lemma odd_even (m : ℕ) : 3 ≤ m → Odd m → 2 ∣ a m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hodd
    rw [a_rec m hm]
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hko
    · apply Dvd.dvd.mul_left
      rw [hj, ← two_mul]
      apply choose_even_odd
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t + 1 - 2 * j, by omega⟩
    · rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · have hk1 : k = 1 := by obtain ⟨t, ht⟩ := hko; omega
        subst hk1
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · exact Dvd.dvd.mul_right (ih k (by omega) hk3 hko) _

end OeisA389472

theorem solution : type_of% @_root_.OeisA389472.a_odd_index_even := by
  intro n hn
  exact OeisA389472.odd_even _ (by omega) ⟨n - 1, by omega⟩
