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
import Blackdrome.Statements.OEIS_A397349_1

namespace OeisA397349Sol
open OeisA397349

def P (L : List (ℕ × ℕ)) : Prop :=
  ∀ i < L.length, (L.getD i (0, 0)).1 % 3 = (if i % 2 = 0 then 1 else 2) ∧
    (L.getD i (0, 0)).2 % 3 = (if i = 0 then 1 else 0)

lemma step_length (L : List (ℕ × ℕ)) : (step L).length = L.length + 1 := by
  simp [step]

lemma step_getD_lt (L : List (ℕ × ℕ)) (i : ℕ) (h : i < L.length) :
    (step L).getD i (0, 0) = L.getD i (0, 0) := by
  simp only [step]
  exact List.getD_append _ _ _ _ h

lemma step_getD_last (L : List (ℕ × ℕ)) :
    (step L).getD L.length (0, 0) =
      ((3 * (L.length + 1) ^ 2 - 1) *
        ∑ k ∈ Finset.Icc 1 (L.length + 1 - 1),
          (L.getD (k - 1) (0, 0)).1 * (L.getD (L.length + 1 - k - 1) (0, 0)).2,
       3 * (L.length + 1) *
        ∑ k ∈ Finset.Icc 1 (L.length + 1 - 1),
          (L.getD (k - 1) (0, 0)).1 * (L.getD (L.length + 1 - k - 1) (0, 0)).2) := by
  simp only [step]
  rw [List.getD_append_right _ _ _ _ (le_refl _)]
  simp

lemma sum_mod (L : List (ℕ × ℕ)) (hP : P L) (hL : 1 ≤ L.length) :
    (∑ k ∈ Finset.Icc 1 (L.length + 1 - 1),
          (L.getD (k - 1) (0, 0)).1 * (L.getD (L.length + 1 - k - 1) (0, 0)).2) % 3
      = (L.getD (L.length - 1) (0, 0)).1 % 3 := by
  have hI : Finset.Icc 1 (L.length + 1 - 1) = Finset.Ico 1 (L.length + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_succ_top hL]
  have hdvd : 3 ∣ ∑ k ∈ Finset.Ico 1 L.length,
      (L.getD (k - 1) (0, 0)).1 * (L.getD (L.length + 1 - k - 1) (0, 0)).2 := by
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply Dvd.dvd.mul_left
    have h := (hP (L.length + 1 - k - 1) (by omega)).2
    rw [if_neg (by omega)] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hb := (hP 0 (by omega)).2
  simp only [if_true] at hb
  have e : L.length + 1 - L.length - 1 = 0 := by omega
  rw [e]
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mul_mod, hb, mul_one,
    Nat.mod_mod]

lemma P_step (L : List (ℕ × ℕ)) (hP : P L) (hL : 1 ≤ L.length) : P (step L) := by
  intro i hi
  rw [step_length] at hi
  rcases Nat.lt_or_ge i L.length with h | h
  · rw [step_getD_lt L i h]; exact hP i h
  · have hi' : i = L.length := by omega
    subst hi'
    rw [step_getD_last]
    have hs := sum_mod L hP hL
    have hlast := (hP (L.length - 1) (by omega)).1
    set S := ∑ k ∈ Finset.Icc 1 (L.length + 1 - 1),
          (L.getD (k - 1) (0, 0)).1 * (L.getD (L.length + 1 - k - 1) (0, 0)).2
    refine ⟨?_, ?_⟩
    · dsimp only
      have h3 : (3 * (L.length + 1) ^ 2 - 1) % 3 = 2 := by
        have : 3 * (L.length + 1) ^ 2 - 1 = 3 * ((L.length + 1) ^ 2 - 1) + 2 := by
          have : 1 ≤ (L.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
        rw [this]; omega
      rw [Nat.mul_mod, h3, hs, hlast]
      split_ifs with h1 h2 h2 <;> omega
    · dsimp only
      rw [if_neg (by omega)]
      rw [mul_assoc, Nat.mul_mod_right]

lemma iter_P (m : ℕ) : P (step^[m] [(1, 1)]) ∧ (step^[m] [(1, 1)]).length = m + 1 := by
  induction m with
  | zero =>
    refine ⟨?_, rfl⟩
    intro i hi
    simp at hi
    subst hi
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨P_step _ ih.1 (by rw [ih.2]; omega), by rw [step_length, ih.2]⟩

end OeisA397349Sol

theorem solution : type_of% @_root_.OeisA397349.a_mod_three := by
  intro n hn
  have h := ((OeisA397349Sol.iter_P n).1 (n - 1) (by rw [(OeisA397349Sol.iter_P n).2]; omega)).1
  show (((OeisA397349.step^[n]) [(1, 1)]).getD (n - 1) (0, 0)).1 % 3 = _
  rw [h]
  split_ifs <;> omega
