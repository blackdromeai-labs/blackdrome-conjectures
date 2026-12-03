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

namespace OeisA389472Sol
open OeisA389472

lemma three_dvd_choose (k e : ℕ) (h : Nat.choose (k % 3) (e % 3) = 0) : 3 ∣ Nat.choose k e := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k) (k := e) (p := 3)
  rw [h, zero_mul] at this
  exact Nat.dvd_of_mod_eq_zero this

def Inv (L : List ℕ) : Prop := ∀ i, 4 ≤ i → i % 3 = 1 → 3 ∣ L.getD i 0

lemma inv_step (L : List ℕ) (hL : Inv L) : Inv (step L) := by
  intro i hi hmod
  unfold step
  simp only
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i L.length with h | h | h
  · rw [List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
    exact hL i hi hmod
  · subst h
    rw [List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h2k : 2 * k ≤ L.length + 1 + 2 := by omega
    have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk3 with h0 | h1 | h2
    · apply Dvd.dvd.mul_left
      apply three_dvd_choose
      rw [h0]
      have : (L.length + 1 + 2 - 2 * k) % 3 = 1 := by omega
      rw [this]; rfl
    · apply Dvd.dvd.mul_left
      apply three_dvd_choose
      rw [h1]
      have : (L.length + 1 + 2 - 2 * k) % 3 = 2 := by omega
      rw [this]; rfl
    · by_cases hk2 : k = 2
      · subst hk2
        apply Dvd.dvd.mul_left
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact dvd_zero 3
      · apply Dvd.dvd.mul_right
        exact hL (k - 1) (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega)]
    exact dvd_zero 3

lemma inv_iter (n : ℕ) : Inv ((step^[n]) [1, 1]) := by
  induction n with
  | zero =>
    intro i hi _
    rw [Function.iterate_zero, id, List.getD_eq_default _ _ (by simp; omega)]
    exact dvd_zero 3
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step _ ih

end OeisA389472Sol

theorem solution : type_of% @_root_.OeisA389472.a_three_index := by
  intro n hn
  unfold OeisA389472.a
  exact OeisA389472Sol.inv_iter _ _ (by omega) (by omega)
