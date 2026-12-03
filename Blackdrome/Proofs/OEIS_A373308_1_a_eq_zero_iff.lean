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

lemma aux_succ (f n : ℕ) (h : n ≤ f) : aux (f + 1) n = aux f n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; simp [aux]
  | succ f ih =>
    by_cases hn : n = 0
    · subst hn; simp [aux]
    · rw [aux, aux, if_neg hn, if_neg hn]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hj
      · rw [ih]; omega
      · rfl

lemma aux_eq (f n : ℕ) (h : n ≤ f) : aux f n = a n := by
  induction f with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ f ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; rfl
    · rw [aux_succ f n (by omega), ih (by omega)]

lemma a_step (n : ℕ) (hn : n ≠ 0) :
    a n = ∑ j ∈ Finset.range 4,
      if j ≤ n ∧ (n - j) % 2 = 0 then c3 j * a ((n - j) / 2) else 0 := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  show aux (f + 1) (f + 1) = _
  rw [aux, if_neg hn]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rw [aux_eq]; omega
  · rfl

lemma R1 (k : ℕ) : a (2 * k + 2) = a (k + 1) + 3 * a k := by
  rw [a_step _ (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have e0 : (2 * k + 2 - 0) / 2 = k + 1 := by omega
  have e2 : (2 * k + 2 - 2) / 2 = k := by omega
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), e0, e2]
  simp [c3]

lemma R2 (k : ℕ) : a (2 * k + 3) = -3 * a (k + 1) - a k := by
  rw [a_step _ (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have e1 : (2 * k + 3 - 1) / 2 = k + 1 := by omega
  have e3 : (2 * k + 3 - 3) / 2 = k := by omega
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), e1, e3]
  simp [c3]; ring

lemma A3 (j : ℕ) : a (4 * j + 3) = 8 * a j := by
  rcases j with _ | i
  · rw [a_3, a_0]; norm_num
  · have h1 := R2 (2 * i + 2)
    have h2 := R2 i
    have h3 := R1 i
    have h4 := R1 (2 * i + 1)
    have e1 : 4 * (i + 1) + 3 = 2 * (2 * i + 2) + 3 := by ring
    have e2 : 2 * (2 * i + 2) + 3 - 0 = 2 * (2 * i + 2) + 3 := rfl
    rw [e1, h1]
    have e3 : 2 * i + 2 + 1 = 2 * i + 3 := by ring
    rw [e3, h2]
    have e4 : 2 * i + 2 = 2 * i + 2 := rfl
    rw [h3]; ring

lemma A6 (j : ℕ) : a (4 * j + 6) = 8 * a j := by
  have e1 : 4 * j + 6 = 2 * (2 * j + 2) + 2 := by ring
  rw [e1, R1 (2 * j + 2)]
  have e3 : 2 * j + 2 + 1 = 2 * j + 3 := by ring
  rw [e3, R2 j, R1 j]; ring

lemma par (n : ℕ) : a n % 2 = if n % 4 < 2 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a_0]; decide
      · rw [a_1]; decide
      · rw [a_2]; decide
    · rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have e : n = 2 * k + 2 := by omega
        subst e
        rw [R1]
        have i1 := ih (k + 1) (by omega)
        have i2 := ih k (by omega)
        split_ifs at i1 i2 ⊢ <;> omega
      · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have e : n = 2 * k + 3 := by omega
        subst e
        rw [R2]
        have i1 := ih (k + 1) (by omega)
        have i2 := ih k (by omega)
        split_ifs at i1 i2 ⊢ <;> omega

def D (m : ℕ) : Prop := 0 < m ∧ ∀ d ∈ Nat.digits 4 m, d ≤ 1

lemma D_iff (m : ℕ) (hm : 0 < m) :
    (∀ d ∈ Nat.digits 4 m, d ≤ 1) ↔ m % 4 ≤ 1 ∧ ∀ d ∈ Nat.digits 4 (m / 4), d ≤ 1 := by
  rw [Nat.digits_def' (by norm_num) hm]
  simp

lemma D_zero_digits : ∀ d ∈ Nat.digits 4 0, d ≤ 1 := by simp

theorem main (n : ℕ) :
    a n = 0 ↔ ∃ m : ℕ, 0 < m ∧ (∀ d ∈ Nat.digits 4 m, d ≤ 1) ∧ n + 1 = 3 * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := par n
    obtain ⟨j, hj⟩ : ∃ j, n = 4 * j + n % 4 := ⟨n / 4, by omega⟩
    have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with r | r | r | r
    ·
      rw [if_pos (by omega)] at hp
      constructor
      · intro h; rw [h] at hp; simp at hp
      · rintro ⟨m, hm, hd, he⟩
        have := ((D_iff m hm).1 hd).1
        omega
    · rw [if_pos (by omega)] at hp
      constructor
      · intro h; rw [h] at hp; simp at hp
      · rintro ⟨m, hm, hd, he⟩
        have := ((D_iff m hm).1 hd).1
        omega
    · rcases j with _ | i
      · have : n = 2 := by omega
        subst this
        simp only [a_2, true_iff]
        exact ⟨1, by norm_num, by norm_num, by norm_num⟩
      · have e : n = 4 * i + 6 := by omega
        subst e
        rw [A6, mul_eq_zero, or_iff_right (by norm_num), ih i (by omega)]
        constructor
        · rintro ⟨m, hm, hd, he⟩
          refine ⟨4 * m + 1, by omega, ?_, by omega⟩
          rw [D_iff _ (by omega)]
          refine ⟨by omega, ?_⟩
          have : (4 * m + 1) / 4 = m := by omega
          rw [this]; exact hd
        · rintro ⟨m, hm, hd, he⟩
          rw [D_iff _ hm] at hd
          refine ⟨m / 4, by omega, hd.2, by omega⟩
    · have e : n = 4 * j + 3 := by omega
      subst e
      rw [A3, mul_eq_zero, or_iff_right (by norm_num), ih j (by omega)]
      constructor
      · rintro ⟨m, hm, hd, he⟩
        refine ⟨4 * m, by omega, ?_, by omega⟩
        rw [D_iff _ (by omega)]
        refine ⟨by omega, ?_⟩
        have : (4 * m) / 4 = m := by omega
        rw [this]; exact hd
      · rintro ⟨m, hm, hd, he⟩
        rw [D_iff _ hm] at hd
        refine ⟨m / 4, by omega, hd.2, by omega⟩

end OeisA373308Sol

theorem solution : type_of% @_root_.OeisA373308.a_eq_zero_iff := by
  intro n
  exact OeisA373308Sol.main n
