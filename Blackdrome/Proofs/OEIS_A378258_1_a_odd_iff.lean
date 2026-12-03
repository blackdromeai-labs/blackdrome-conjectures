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
import Blackdrome.Statements.OEIS_A378258_1

namespace BdrA378258

open OeisA378258

lemma lucas2 (n k : ℕ) : n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma choose_odd (m : ℕ) : (2 * m + 1).choose m % 2 = 1 ↔ ∃ k, m + 1 = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp; exact ⟨0, rfl⟩
      · rw [lucas2]
        have h1 : (2 * (2 * r) + 1) % 2 = 1 := by omega
        have h2 : (2 * r) % 2 = 0 := by omega
        have h3 : (2 * (2 * r) + 1) / 2 = 2 * r := by omega
        have h4 : (2 * r) / 2 = r := by omega
        rw [h1, h2, h3, h4]
        have := Nat.two_dvd_centralBinom_of_one_le hr
        rw [Nat.centralBinom_eq_two_mul_choose] at this
        constructor
        · intro h; simp at h; omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k => rw [pow_succ] at hk; omega
    · rw [lucas2]
      have h1 : (2 * (2 * r + 1) + 1) % 2 = 1 := by omega
      have h2 : (2 * r + 1) % 2 = 1 := by omega
      have h3 : (2 * (2 * r + 1) + 1) / 2 = 2 * r + 1 := by omega
      have h4 : (2 * r + 1) / 2 = r := by omega
      rw [h1, h2, h3, h4, Nat.choose_self, one_mul, ih r (by omega)]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩

lemma catalan_odd (m : ℕ) : catalan m % 2 = 1 ↔ ∃ k, m + 1 = 2 ^ k := by
  rw [← choose_odd]
  have e : (2 * m + 1).choose m = (2 * m + 1) * catalan m := by
    have h1 := Nat.add_one_mul_choose_eq (2 * m) m
    have h2 := succ_mul_catalan_eq_centralBinom m
    rw [Nat.centralBinom_eq_two_mul_choose] at h2
    rw [Nat.choose_symm_half] at h1
    have hm : 0 < m + 1 := by omega
    apply Nat.eq_of_mul_eq_mul_right hm
    rw [← h1, ← h2]; ring
  rw [e, Nat.mul_mod]
  have : (2 * m + 1) % 2 = 1 := by omega
  rw [this, one_mul, Nat.mod_mod]

lemma getD_map_range (f : ℕ → ℤ) (N m : ℕ) :
    ((List.range (N + 1)).map f).getD m 0 = if m ≤ N then f m else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : m ≤ N
  · rw [List.getElem?_range (by omega), if_pos h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), if_neg h]; rfl

def Shape (bt : List ℤ) : Prop :=
  bt.getD 0 0 = 0 ∧ bt.getD 1 0 = 1 ∧ ∀ i, 2 ≤ i → 2 ∣ bt.getD i 0

lemma shape_cast {bt : List ℤ} (h : Shape bt) (j : ℕ) :
    ((bt.getD j 0 : ℤ) : ZMod 2) = if j = 1 then 1 else 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [h0]; simp
    · rw [h1]; simp
  · rw [if_neg (by omega)]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (h2 j hj)

lemma powK_cast {bt : List ℤ} (hS : Shape bt) (N : ℕ) : ∀ k m,
    (((powK bt N k).getD m 0 : ℤ) : ZMod 2) = if m = k ∧ m ≤ N then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [powK, getD_map_range]
    split_ifs <;> simp_all
  | succ k ih =>
    intro m
    simp only [powK, getD_map_range]
    split_ifs with hm h
    · simp only [cv]
      push_cast
      rw [Finset.sum_eq_single k]
      · rw [ih, shape_cast hS]; split_ifs <;> simp_all <;> omega
      · intro b _ hb
        rw [ih]; simp [hb]
      · intro hk
        simp at hk
        rw [shape_cast hS, if_neg (by omega)]; simp
    · simp only [cv]
      push_cast
      apply Finset.sum_eq_zero
      intro i hi
      simp at hi
      rw [ih, shape_cast hS]
      split_ifs <;> simp_all <;> omega
    · simp; omega
    · simp

lemma powK_one {bt : List ℤ} (N m : ℕ) (hm : m ≤ N) :
    (powK bt N 1).getD m 0 = bt.getD m 0 := by
  simp only [powK, getD_map_range, if_pos hm, cv]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp at h

def Good (b : List ℤ) : Prop := Shape b ∧ 2 ≤ b.length

lemma getD_append_single (b : List ℤ) (x : ℤ) (i : ℕ) :
    (b ++ [x]).getD i 0 = if i < b.length then b.getD i 0 else if i = b.length then x else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · rw [List.getElem?_singleton, if_neg (by omega)]; rfl

lemma good_bt {b : List ℤ} (h : Good b) : Shape (b ++ [0]) := by
  obtain ⟨⟨h0, h1, h2⟩, hl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [getD_append_single, if_pos (by omega), h0]
  · rw [getD_append_single, if_pos (by omega), h1]
  · intro i hi
    rw [getD_append_single]
    split_ifs
    · exact h2 i hi
    · simp
    · simp

lemma good_stepB {b : List ℤ} (h : Good b) : Good (stepB b) := by
  have hbt := good_bt h
  obtain ⟨⟨h0, h1, h2⟩, hl⟩ := h
  have h4 : (4 : ℤ) ∣ ∑ k ∈ Finset.Icc 1 (b.length - 1),
      (b ++ [0]).getD k 0 * (powK (b ++ [0]) b.length k).getD b.length 0 := by
    apply Finset.dvd_sum
    intro k hk
    simp at hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this
      rw [powK_one _ _ le_rfl]
      have : (b ++ [0]).getD b.length 0 = 0 := by rw [getD_append_single]; simp
      rw [this]; simp
    norm_cast
    · have e1 := hbt.2.2 k hk2
      have e2 : (2 : ℤ) ∣ (powK (b ++ [0]) b.length k).getD b.length 0 := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by rw [powK_cast hbt, if_neg (by omega)])
      have := mul_dvd_mul e1 e2
      norm_num at this
      exact this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [stepB]; rw [getD_append_single, if_pos (by omega), h0]
  · simp only [stepB]; rw [getD_append_single, if_pos (by omega), h1]
  · intro i hi
    simp only [stepB]
    rw [getD_append_single]
    split_ifs
    · exact h2 i hi
    · obtain ⟨c, hc⟩ := h4
      refine ⟨-(Nat.centralBinom (b.length - 1) / b.length : ℕ) - c, ?_⟩
      omega
    · simp
  · simp [stepB]; omega

lemma good_Bser (n : ℕ) : Good (Bser n) := by
  unfold Bser
  generalize n - 1 = m
  induction m with
  | zero =>
    refine ⟨⟨by simp, by simp, ?_⟩, by simp⟩
    intro i hi
    rw [List.getD_eq_default _ _ (by simp; omega)]; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact good_stepB ih

lemma a_cast (n : ℕ) (hn : 1 ≤ n) : ((a n : ℤ) : ZMod 2) = ((catalan (n - 1) : ℕ) : ZMod 2) := by
  have hs := (good_Bser n).1
  unfold a
  push_cast
  rw [Finset.sum_eq_single n]
  · rw [powK_cast hs, if_pos ⟨rfl, le_rfl⟩, catalan_eq_centralBinom_div, Nat.sub_add_cancel hn]
    have : (5 : ZMod 2) = 1 := by decide
    rw [this]; simp
    norm_cast
  · intro b _ hb
    rw [powK_cast hs, if_neg (by omega)]; simp
  · intro h; simp at h; omega

end BdrA378258

theorem solution : type_of% @_root_.OeisA378258.a_odd_iff := by
  intro n hn
  have h1 := BdrA378258.a_cast n hn
  have h2 := BdrA378258.catalan_odd (n - 1)
  rw [Nat.sub_add_cancel hn] at h2
  rw [← h2]
  rw [← ZMod.intCast_mod, ← ZMod.natCast_mod] at h1
  rcases Int.emod_two_eq_zero_or_one (OeisA378258.a n) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (catalan (n - 1)) with h' | h' <;>
    simp only [Nat.cast_ofNat, h, h'] at h1 ⊢ <;> revert h1 <;> decide
