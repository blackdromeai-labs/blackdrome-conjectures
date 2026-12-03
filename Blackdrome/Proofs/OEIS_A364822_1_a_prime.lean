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

public import Blackdrome.Statements.OEIS_A364822_1
import Blackdrome.Statements.OEIS_A364822_1

open OeisA364822 in
lemma bd_head (m : ℕ) : (bList m).getD 0 0 = 1 ∧ 0 < (bList m).length := by
  induction m with
  | zero => simp [bList]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [bList]
    refine ⟨?_, by simp⟩
    rw [List.getD_append _ _ _ _ h2]
    exact h1

open OeisA364822 in
lemma bd_len (m : ℕ) : (bList m).length = m + 1 := by
  induction m with
  | zero => simp [bList]
  | succ m ih => simp [bList, ih]

public theorem solution : type_of% @_root_.OeisA364822.a_prime := by
  intro p hp h2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  unfold OeisA364822.a
  rw [if_neg (Nat.succ_ne_zero m)]
  simp only [OeisA364822.bList]
  rw [List.getD_append_right _ _ _ _ (by rw [bd_len])]
  rw [bd_len, Nat.sub_self, List.getD_cons_zero]
  set S := ∑ j ∈ (Finset.range (m + 1)).filter (fun j => (m + 1 - j) % 2 = 1),
      (m + 1).choose j * (OeisA364822.bList m).getD j 0 with hS
  have hdiv : (2 + 2 * S) / 2 = 1 + S := by omega
  rw [hdiv]
  have hS1 : S ≡ 1 [MOD m + 1] := by
    rw [← ZMod.natCast_eq_natCast_iff, hS, Nat.cast_sum]
    rw [Finset.sum_eq_single 0]
    · rw [(bd_head m).1]; simp
    · intro j hj hj0
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have : ((m + 1).choose j : ZMod (m + 1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self hj0 hj.1)
      rw [Nat.cast_mul, this, zero_mul]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by simpa using hodd⟩) h
  exact Nat.ModEq.add_left 1 hS1
