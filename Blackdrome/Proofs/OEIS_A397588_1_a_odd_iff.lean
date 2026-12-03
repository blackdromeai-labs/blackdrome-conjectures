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
import Blackdrome.Statements.OEIS_A397588_1

namespace OeisA397588Sol

open OeisA397588

lemma len (n : ℕ) : (step^[n] [0]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma getD_step (L : List ℕ) (i : ℕ) (h : i < L.length) : (step L).getD i 0 = L.getD i 0 := by
  simp only [step]
  rw [List.getD_append _ _ _ _ h]

lemma pref (n : ℕ) : ∀ m, m ≤ n → (step^[n] [0]).getD m 0 = a m := by
  induction n with
  | zero =>
    intro m hm; obtain rfl : m = 0 := by omega
    rfl
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · rw [Function.iterate_succ_apply', getD_step _ _ (by rw [len]; exact h), ih m (by omega)]
    · have : m = n + 1 := by omega
      subst this; rfl

lemma a_zero : a 0 = 0 := rfl

lemma a_rec (m : ℕ) : a (m + 1) = (if m + 1 = 1 then 1 else 0) +
    (m + 2) * ∑ i ∈ Finset.range (m + 2), a i * a (m + 1 - i) := by
  have key : a (m + 1) = (step (step^[m] [0])).getD (m + 1) 0 := by
    unfold a; rw [Function.iterate_succ_apply']
  rw [key]
  simp only [step, len]
  rw [List.getD_append_right _ _ _ _ (by rw [len])]
  rw [len]
  simp only [Nat.sub_self, List.getD_cons_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have g : ∀ j, (step^[m] [0]).getD j 0 = if j ≤ m then a j else 0 := by
    intro j
    split_ifs with hj
    · exact pref m j hj
    · rw [List.getD_eq_default]; rw [len]; omega
  rw [g, g]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; simp [a_zero]
  · by_cases hm : i ≤ m
    · rw [if_pos hm, if_pos (by omega)]
    · have : i = m + 1 := by omega
      subst this; simp [a_zero]

lemma sum_sym (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 1), f i * f (2 * k - i)) % 2 = (f k * f k) % 2 := by
  rw [show 2 * k + 1 = (k + 1) + k by ring, Finset.sum_range_add, Finset.sum_range_succ]
  have h : ∑ i ∈ Finset.range k, f (k + 1 + i) * f (2 * k - (k + 1 + i))
      = ∑ i ∈ Finset.range k, f i * f (2 * k - i) := by
    rw [← Finset.sum_range_reflect (fun i => f i * f (2 * k - i)) k]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have e1 : 2 * k - (k + 1 + i) = k - 1 - i := by omega
    have e2 : 2 * k - (k - 1 - i) = k + 1 + i := by omega
    show f (k + 1 + i) * f (2 * k - (k + 1 + i)) = f (k - 1 - i) * f (2 * k - (k - 1 - i))
    rw [e1, e2, mul_comm]
  rw [h, show 2 * k - k = k by omega]
  generalize ∑ i ∈ Finset.range k, f i * f (2 * k - i) = S
  generalize f k * f k = T
  omega

lemma a_even (n : ℕ) : a (2 * n + 2) % 2 = a (n + 1) % 2 := by
  have r := a_rec (2 * n + 1)
  rw [if_neg (by omega)] at r
  have hs := sum_sym a (n + 1)
  rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring] at hs
  have e : ∀ i, 2 * n + 1 + 1 - i = 2 * (n + 1) - i := fun i => by omega
  simp only [e] at r
  rw [show 2 * n + 2 = 2 * n + 1 + 1 by ring, r]
  rw [Nat.add_mod, Nat.mul_mod, hs]
  have : (2 * n + 1 + 2) % 2 = 1 := by omega
  rw [this, Nat.mul_mod (a (n+1))]
  rcases Nat.mod_two_eq_zero_or_one (a (n + 1)) with h | h <;> simp [h]

lemma a_oddidx (n : ℕ) : a (2 * n + 3) % 2 = 0 := by
  have r := a_rec (2 * n + 2)
  rw [if_neg (by omega)] at r
  rw [show 2 * n + 3 = 2 * n + 2 + 1 by ring, r]
  rw [Nat.add_mod, Nat.mul_mod]
  have : (2 * n + 2 + 2) % 2 = 0 := by omega
  simp [this]

lemma main (n : ℕ) : ∀ m, m ≤ n → 1 ≤ m → (a m % 2 = 1 ↔ ∃ k : ℕ, m = 2 ^ k) := by
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    intro m hm h1
    rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
    ·
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      subst hj
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, a_even, ih (j + 1) (by omega) (by omega)]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · subst hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        simp [show a 1 = 1 from a_1]
        exact ⟨0, rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, a_oddidx]
        simp only [zero_ne_one, false_iff, not_exists]
        intro k hk
        cases k with
        | zero => simp at hk
        | succ k => rw [pow_succ] at hk; omega

end OeisA397588Sol

theorem solution : type_of% @_root_.OeisA397588.a_odd_iff := by
  intro n hn
  exact OeisA397588Sol.main n n le_rfl hn
