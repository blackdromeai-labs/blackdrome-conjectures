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

theorem aux_stable : ∀ f g n : ℕ, n ≤ f → n ≤ g → aux f n = aux g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf hg
    have : n = 0 := by omega
    subst this
    cases g <;> simp [aux]
  | succ f ih =>
    intro g n hf hg
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      cases g <;> simp [aux]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [aux]
      apply if_congr Iff.rfl rfl
      apply Finset.sum_congr rfl
      intro j _
      apply if_congr Iff.rfl _ rfl
      rw [ih g' _ (by omega) (by omega)]

theorem a_rec (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ j ∈ Finset.range 4,
      if j ≤ n ∧ (n - j) % 2 = 0 then c3 j * a ((n - j) / 2) else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show aux (m + 1) (m + 1) = _
  simp only [aux, Nat.add_one_ne_zero, if_false]
  apply Finset.sum_congr rfl
  intro j _
  apply if_congr Iff.rfl _ rfl
  unfold a
  rw [aux_stable m ((m + 1 - j) / 2) ((m + 1 - j) / 2) (by omega) (by omega)]

theorem a_even (m : ℕ) : a (2 * (m + 1)) = a (m + 1) + 3 * a m := by
  rw [a_rec _ (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have e0 : 2 * (m + 1) - 0 = 2 * (m + 1) := by omega
  have e2' : (2 * (m + 1) - 2) / 2 = m := by omega
  rw [if_pos (show 0 ≤ 2 * (m + 1) ∧ (2 * (m + 1) - 0) % 2 = 0 by omega),
    if_neg (show ¬ (1 ≤ 2 * (m + 1) ∧ (2 * (m + 1) - 1) % 2 = 0) by omega),
    if_pos (show 2 ≤ 2 * (m + 1) ∧ (2 * (m + 1) - 2) % 2 = 0 by omega),
    if_neg (show ¬ (3 ≤ 2 * (m + 1) ∧ (2 * (m + 1) - 3) % 2 = 0) by omega), e0, e2']
  simp [c3]

theorem a_odd (m : ℕ) : a (2 * m + 3) = -3 * a (m + 1) - a m := by
  rw [a_rec _ (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have e1 : (2 * m + 3 - 1) / 2 = m + 1 := by omega
  have e3 : (2 * m + 3 - 3) / 2 = m := by omega
  rw [if_neg (show ¬ (0 ≤ 2 * m + 3 ∧ (2 * m + 3 - 0) % 2 = 0) by omega),
    if_pos (show 1 ≤ 2 * m + 3 ∧ (2 * m + 3 - 1) % 2 = 0 by omega),
    if_neg (show ¬ (2 ≤ 2 * m + 3 ∧ (2 * m + 3 - 2) % 2 = 0) by omega),
    if_pos (show 3 ≤ 2 * m + 3 ∧ (2 * m + 3 - 3) % 2 = 0 by omega), e1, e3]
  simp [c3]
  ring

theorem tm_even (k : ℕ) : tm (2 * k) = tm k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : 2 * k % 2 = 0 := by omega
    have h2 : 2 * k / 2 = k := by omega
    simp [h1, h2]

theorem tm_odd (k : ℕ) : tm (2 * k + 1) = 3 - tm k := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [h1, h2, List.sum_cons]
  have : ((1 + (Nat.digits 2 k).sum) % 2 : ℕ) + ((Nat.digits 2 k).sum % 2 : ℕ) = 1 := by omega
  omega

theorem main (n : ℕ) : a (3 * n) ≡ tm n [ZMOD 3] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · subst h; decide
      · obtain ⟨m, hm⟩ : ∃ m, 3 * k = m + 1 := ⟨3 * k - 1, by omega⟩
        have e : 3 * (2 * k) = 2 * (m + 1) := by omega
        rw [e, a_even, tm_even, ← hm]
        have := ih k (by omega)
        refine Int.ModEq.trans ?_ this
        rw [Int.modEq_iff_dvd]
        exact ⟨-a m, by ring⟩
    · have e : 3 * (2 * k + 1) = 2 * (3 * k) + 3 := by omega
      rw [e, a_odd, tm_odd]
      have := ih k (by omega)
      unfold Int.ModEq at *
      omega

end OeisA373308Sol

theorem solution : type_of% @_root_.OeisA373308.a_three_mul := by
  intro n
  exact OeisA373308Sol.main n
