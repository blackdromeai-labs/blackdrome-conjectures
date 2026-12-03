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
import Blackdrome.Statements.OEIS_A240998_1

namespace OeisA240998Sol
open OeisA240998

lemma L_len (m : ℕ) : (step^[m] [1]).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize step^[m] [1] = l at ih ⊢
    unfold step
    simp only [List.length_append, ih, List.length_singleton]

lemma getD_step (l : List ℤ) (k : ℕ) (hk : k < l.length) :
    (step l).getD k 0 = l.getD k 0 := by
  unfold step
  simp only
  rw [List.getD_append _ _ _ _ hk]

lemma L_get (m k : ℕ) (hk : k ≤ m) : (step^[m] [1]).getD k 0 = a k := by
  induction m, hk using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [Function.iterate_succ_apply', getD_step _ _ (by rw [L_len]; omega), ih]

lemma a_rec (m : ℕ) : a (m + 1) = (if m + 1 = 1 then 1 else 0)
    + (∑ k ∈ Finset.range (m + 1), if m + 1 ≤ 2 * k then
        a k * (Nat.choose k (m + 1 - k) : ℤ) * 2 ^ (m + 1 - k) else 0)
    - ∑ i ∈ Finset.Ico 1 (m + 1), a i * a (m + 1 - i) := by
  show (step^[m + 1] [1]).getD (m + 1) 0 = _
  rw [Function.iterate_succ_apply']
  have hlen := L_len m
  have hget := L_get m
  generalize step^[m] [1] = l at hlen hget
  unfold step
  simp only
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [hlen, Nat.sub_self]
  simp only [List.getD_cons_zero]
  rw [Finset.sum_congr rfl (g := fun k => if m + 1 ≤ 2 * k then
        a k * (Nat.choose k (m + 1 - k) : ℤ) * 2 ^ (m + 1 - k) else 0)
      (fun k hk => by rw [Finset.mem_range] at hk; rw [hget k (by omega)])]
  rw [Finset.sum_congr (s₁ := Finset.Ico 1 (m + 1)) rfl (g := fun i => a i * a (m + 1 - i))
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        rw [hget i (by omega), hget (m + 1 - i) (by omega)])]

lemma b_rec (m : ℕ) : ((a (m + 1) : ℤ) : ZMod 2) = (if m + 1 = 1 then 1 else 0)
    + ∑ i ∈ Finset.Ico 1 (m + 1), ((a i : ℤ) : ZMod 2) * ((a (m + 1 - i) : ℤ) : ZMod 2) := by
  rw [a_rec, Int.cast_sub, Int.cast_add, Int.cast_sum]
  have h0 : (∑ k ∈ Finset.range (m + 1), ((if m + 1 ≤ 2 * k then
        a k * (Nat.choose k (m + 1 - k) : ℤ) * 2 ^ (m + 1 - k) else 0 : ℤ) : ZMod 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    split_ifs
    · push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_pow (by omega)]
      simp
    · simp
  rw [h0, add_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  push_cast
  split_ifs <;> simp

lemma sym_sum (n : ℕ) (f : ℕ → ZMod 2) :
    ∑ i ∈ Finset.Ico 1 n, f i * f (n - i) = if Even n ∧ 0 < n then f (n / 2) else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 n) (fun i => 2 * i = n)]
  have hz : ∑ i ∈ (Finset.Ico 1 n).filter (fun i => ¬ 2 * i = n), f i * f (n - i) = 0 := by
    apply Finset.sum_involution (fun i _ => n - i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      have : n - (n - i) = i := by omega
      rw [this, mul_comm, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    · intro i hi _
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      omega
  rw [hz, add_zero, Finset.sum_filter]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : ∀ i ∈ Finset.Ico 1 (2 * m),
          (if 2 * i = 2 * m then f i * f (2 * m - i) else 0) =
          (if i = m then f m else 0) := by
        intro i _
        by_cases h : i = m
        · subst h
          have : 2 * i - i = i := by omega
          simp [this, ← pow_two, ZMod.pow_card]
        · have : ¬ 2 * i = 2 * m := by omega
          simp [h, this]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      have hmem : m ∈ Finset.Ico 1 (2 * m) := by simp; omega
      have hn : Even (2 * m) ∧ 0 < 2 * m := ⟨even_two_mul m, by omega⟩
      have : 2 * m / 2 = m := by omega
      simp [hmem, hn, this]
  · have hne : ¬ (Even (2 * m + 1) ∧ 0 < 2 * m + 1) := by
      rintro ⟨h, _⟩
      exact Nat.not_even_two_mul_add_one m h
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by omega)]

lemma pow2_double (m : ℕ) (hm : 0 < m) :
    (∃ k : ℕ, 2 * m = 2 ^ k) ↔ (∃ k : ℕ, m = 2 ^ k) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [pow_succ, hk]; ring⟩

lemma pow2_odd (m : ℕ) (hm : 0 < m) : ¬ ∃ k : ℕ, 2 * m + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · rw [pow_succ] at hk; omega

open Classical in
lemma main (n : ℕ) (hn : 0 < n) :
    ((a n : ℤ) : ZMod 2) = if ∃ k : ℕ, n = 2 ^ k then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [b_rec, sym_sum (m + 1) (fun i => ((a i : ℤ) : ZMod 2))]
    rcases Nat.even_or_odd' (m + 1) with ⟨j, hj | hj⟩
    · have hj0 : 0 < j := by omega
      have hm1 : m + 1 ≠ 1 := by omega
      have hev : Even (m + 1) ∧ 0 < m + 1 := ⟨⟨j, by omega⟩, by omega⟩
      have hdiv : (m + 1) / 2 = j := by omega
      rw [if_neg hm1, if_pos hev, hdiv, zero_add, ih j (by omega) hj0, hj, pow2_double j hj0]
    · have hodd : ¬ (Even (m + 1) ∧ 0 < m + 1) := by
        rintro ⟨h, _⟩
        rw [hj] at h
        exact Nat.not_even_two_mul_add_one j h
      rw [if_neg hodd, add_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : m + 1 = 1 := by omega
        rw [if_pos this, this, if_pos ⟨0, rfl⟩]
      · have hm1 : m + 1 ≠ 1 := by omega
        rw [if_neg hm1, hj, if_neg (pow2_odd j hj0)]

end OeisA240998Sol

theorem solution : type_of% @_root_.OeisA240998.a_odd_iff := by
  intro n hn
  have h := OeisA240998Sol.main n hn
  classical
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even]
  constructor
  · intro hne
    by_contra hp
    rw [if_neg hp] at h
    exact hne h
  · intro hp
    rw [if_pos hp] at h
    rw [h]
    decide
