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
import Blackdrome.Statements.OEIS_A389536_1

namespace OeisA389536Sol
open OeisA389536

lemma len_iter (n : ℕ) : ((step^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma getD_iter_succ (n i : ℕ) (hi : i ≤ n) :
    ((step^[n + 1]) [1]).getD i 0 = ((step^[n]) [1]).getD i 0 := by
  rw [Function.iterate_succ_apply']
  simp only [step]
  rw [List.getD_append _ _ _ _ (by rw [len_iter]; omega)]

lemma getD_iter_mono (n i : ℕ) (hi : i ≤ n) : ∀ N, n ≤ N →
    ((step^[N]) [1]).getD i 0 = ((step^[n]) [1]).getD i 0 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [getD_iter_succ N i (by omega), ih]

lemma getD_iter_eq_a (n i : ℕ) (hi : i ≤ n) :
    ((step^[n]) [1]).getD i 0 = a (i + 1) := by
  rw [getD_iter_mono i i le_rfl n hi]
  simp [a]

lemma a_rec (m : ℕ) (hm : 2 ≤ m) :
    a m = ∑ k ∈ Finset.Icc 1 ((m + 1) / 2), a k * Nat.choose k (m + 1 - 2 * k) * 2 ^ (m + 1 - 2 * k) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h1 : a (n + 2) = ((step^[n + 1]) [1]).getD (n + 1) 0 := by simp [a]
  rw [h1, Function.iterate_succ_apply']
  simp only [step, len_iter]
  rw [List.getD_append_right _ _ _ _ (by rw [len_iter])]
  rw [len_iter]
  simp only [Nat.sub_self, List.getD_cons_zero]
  apply Finset.sum_congr (by congr 2)
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [getD_iter_eq_a n (k - 1) (by omega), show k - 1 + 1 = k by omega]

lemma two_pow_zmod (j : ℕ) (hj : 2 ≤ j) : (2 : ZMod 4) ^ j = 0 := by
  rw [show j = (j - 2) + 2 by omega, pow_add]
  have : (2 : ZMod 4) ^ 2 = 0 := by decide
  rw [this, mul_zero]

def P (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k + 1

lemma P_odd (m : ℕ) (_hm : 3 ≤ m) (ho : m % 2 = 1) : P m ↔ P ((m + 1) / 2) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk; omega
    · refine ⟨k, ?_⟩
      rw [pow_succ] at hk
      omega
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ]
    omega

lemma P_even (m : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0) : ¬ P m := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · rw [pow_succ] at hk
    omega

lemma a_rec_zmod (m : ℕ) (hm : 2 ≤ m) :
    (a m : ZMod 4) = ∑ k ∈ Finset.Icc 1 ((m + 1) / 2),
      (a k : ZMod 4) * (Nat.choose k (m + 1 - 2 * k) : ZMod 4) * 2 ^ (m + 1 - 2 * k) := by
  rw [a_rec m hm]
  push_cast
  rfl

lemma a_odd_step (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    (a m : ZMod 4) = (a ((m + 1) / 2) : ZMod 4) := by
  rw [a_rec_zmod m (by omega)]
  rw [Finset.sum_eq_single ((m + 1) / 2)]
  · rw [show m + 1 - 2 * ((m + 1) / 2) = 0 by omega]
    simp
  · intro k hk hne
    rw [Finset.mem_Icc] at hk
    rw [two_pow_zmod _ (by omega), mul_zero]
  · intro h
    exfalso; apply h
    rw [Finset.mem_Icc]; omega

lemma a_even_step (m : ℕ) (hm : 2 ≤ m) (he : m % 2 = 0) :
    (a m : ZMod 4) = (a (m / 2) : ZMod 4) * (m / 2 : ℕ) * 2 := by
  rw [a_rec_zmod m hm]
  rw [Finset.sum_eq_single (m / 2)]
  · rw [show m + 1 - 2 * (m / 2) = 1 by omega]
    simp
  · intro k hk hne
    rw [Finset.mem_Icc] at hk
    rw [two_pow_zmod _ (by omega), mul_zero]
  · intro h
    exfalso; apply h
    rw [Finset.mem_Icc]; omega

open Classical in
lemma main (n : ℕ) : 2 ≤ n → (a n : ZMod 4) = if P n then 2 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h2 : n = 2
    · subst h2
      have : P 2 := ⟨0, rfl⟩
      rw [if_pos this, a_2]; rfl
    rcases Nat.even_or_odd' n with ⟨t, ht | ht⟩
    ·
      have hP : ¬ P n := P_even n (by omega) (by omega)
      rw [if_neg hP, a_even_step n hn (by omega)]
      have ht2 : n / 2 = t := by omega
      rw [ht2, ih t (by omega) (by omega)]
      split_ifs
      · rw [show (2 : ZMod 4) * (t : ZMod 4) * 2 = (t : ZMod 4) * (2 * 2) by ring]
        rw [show (2 : ZMod 4) * 2 = 0 by decide, mul_zero]
      · simp
    ·
      rw [a_odd_step n (by omega) (by omega)]
      rw [ih ((n + 1) / 2) (by omega) (by omega)]
      rw [P_odd n (by omega) (by omega)]

end OeisA389536Sol

theorem solution : type_of% @_root_.OeisA389536.a_mod_four := by
  intro n hn
  have h := OeisA389536Sol.main n hn
  have hv : OeisA389536.a n % 4 = (OeisA389536.a n : ZMod 4).val := by
    rw [ZMod.val_natCast]
  change (OeisA389536.a n % 4 = 2 ↔ OeisA389536Sol.P n) ∧ (¬ OeisA389536Sol.P n → OeisA389536.a n % 4 = 0)
  rw [hv, h]
  by_cases hp : OeisA389536Sol.P n
  · simp only [if_pos hp]
    exact ⟨⟨fun _ => hp, fun _ => rfl⟩, fun h' => absurd hp h'⟩
  · simp only [if_neg hp]
    exact ⟨⟨fun h' => absurd h' (by decide), fun h' => absurd h' hp⟩, fun _ => rfl⟩
