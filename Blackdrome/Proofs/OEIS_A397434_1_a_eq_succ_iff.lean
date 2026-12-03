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
import Blackdrome.Statements.OEIS_A397434_1

open Finset

namespace OeisA397434Sol

lemma par (t d : ℕ) : (∑ k ∈ range (t + 1), (d + 1).choose k) % 2 = d.choose t % 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.choose_succ_succ']
    omega

lemma key (n : ℕ) (hn : 1 ≤ n) : OeisA397434.a n =
    ∑ j ∈ range n, if j.choose ((n + 1) / 2 - 1) % 2 = 1 then n.choose (j + 1) else 0 := by
  unfold OeisA397434.a
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  rw [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j _
  have ht : (n + 1) / 2 = ((n + 1) / 2 - 1) + 1 := by omega
  rw [ht, add_comm 1 j, par, Nat.add_sub_cancel]

end OeisA397434Sol

open OeisA397434Sol in
theorem solution : type_of% @_root_.OeisA397434.a_eq_succ_iff := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  ·
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [key _ hn, key _ (by omega)]
    have e1 : (2 * (k + 1) + 1) / 2 - 1 = k := by omega
    have e2 : (2 * (k + 1) + 1 + 1) / 2 - 1 = k + 1 := by omega
    rw [e1, e2]

    have hsplit : (∑ j ∈ range (2 * (k + 1) + 1),
        if j.choose (k + 1) % 2 = 1 then (2 * (k + 1) + 1).choose (j + 1) else 0) =
        ∑ j ∈ range (2 * (k + 1)),
          ((if j.choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose (j + 1) else 0) +
           (if (j + 1).choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose (j + 1) else 0)) := by
      have h1 : ∀ j, (if j.choose (k + 1) % 2 = 1 then (2 * (k + 1) + 1).choose (j + 1) else 0) =
          (if j.choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose (j + 1) else 0) +
          (if j.choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose j else 0) := by
        intro j
        rw [Nat.choose_succ_succ' (2 * (k + 1)) j]
        split_ifs <;> omega
      simp only [h1, sum_add_distrib]
      rw [sum_range_succ, sum_range_succ' (fun j =>
        if j.choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose j else 0)]
      simp
    rw [hsplit]
    have pas : ∀ j, (j + 1).choose (k + 1) = j.choose k + j.choose (k + 1) :=
      fun j => Nat.choose_succ_succ j k
    have idn : ∀ j, j.choose (k + 1) * (k + 1) = j.choose k * (j - k) :=
      fun j => Nat.choose_succ_right_eq j k
    have hle : ∀ j ∈ range (2 * (k + 1)),
        (if j.choose k % 2 = 1 then (2 * (k + 1)).choose (j + 1) else 0) ≤
        ((if j.choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose (j + 1) else 0) +
         (if (j + 1).choose (k + 1) % 2 = 1 then (2 * (k + 1)).choose (j + 1) else 0)) := by
      intro j _
      rw [pas j]
      split_ifs <;> omega
    constructor
    · intro h

      by_contra hk
      have hkodd : k % 2 = 1 := by omega
      have hlt := sum_lt_sum hle ⟨k + 1, by simp, by
        have c1 : (k + 1).choose (k + 1) = 1 := Nat.choose_self _
        have c2 : (k + 1).choose k = k + 1 := by
          rw [Nat.choose_succ_self_right]
        have c3 : 0 < (2 * (k + 1)).choose (k + 1 + 1) :=
          Nat.choose_pos (by omega)
        rw [pas (k + 1), c1, c2]
        split_ifs <;> omega⟩
      omega
    · intro h
      have hkeven : k % 2 = 0 := by omega
      apply sum_congr rfl
      intro j _
      have hi := idn j
      rw [pas j]
      have : j.choose (k + 1) % 2 = 1 → j.choose k % 2 = 1 := by
        intro hc
        have ho : Odd (j.choose k * (j - k)) :=
          hi ▸ Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr hc, Nat.odd_iff.mpr (by omega)⟩
        exact Nat.odd_iff.mp (Nat.odd_mul.mp ho).1
      split_ifs <;> omega
  ·
    rw [key _ hn, key _ (by omega)]
    have e1 : (2 * m + 1 + 1) / 2 - 1 = m := by omega
    have e2 : (2 * m + 1 + 1 + 1) / 2 - 1 = m := by omega
    rw [e1, e2]
    have hne : ¬ (2 * m + 1) % 4 = 2 := by omega
    simp only [hne, iff_false]
    apply ne_of_lt
    rw [sum_range_succ (n := 2 * m + 1)]
    refine lt_of_lt_of_le (sum_lt_sum (fun j _ => ?_) ⟨m, by simp; omega, ?_⟩) (Nat.le_add_right _ _)
    · split_ifs
      · exact Nat.choose_le_choose _ (by omega)
      · exact le_rfl
    · have c3 : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
      rw [Nat.choose_self, Nat.choose_succ_succ' (2 * m + 1) m]
      simp
      omega
