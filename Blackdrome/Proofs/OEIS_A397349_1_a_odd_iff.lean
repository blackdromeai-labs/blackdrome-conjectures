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
open OeisA397349 Finset

def L (m : ℕ) : List (ℕ × ℕ) := (step^[m]) [(1, 1)]

lemma L_succ (m : ℕ) : L (m+1) = step (L m) := Function.iterate_succ_apply' _ _ _

lemma len_L (m : ℕ) : (L m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L_succ]; simp [step, ih]

lemma L_prefix (j m idx : ℕ) (hjm : j ≤ m) (hidx : idx ≤ j) :
    (L m).getD idx (0,0) = (L j).getD idx (0,0) := by
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [L_succ]; simp only [step]
    rw [List.getD_append _ _ _ _ (by rw [len_L]; omega), ih]

def e (i : ℕ) : ℕ × ℕ := (L (i-1)).getD (i-1) (0,0)

lemma a_eq (i : ℕ) : a i = (e i).1 := by
  unfold a e
  rw [show (step^[i]) [(1,1)] = L i from rfl, L_prefix (i-1) i (i-1) (by omega) le_rfl]

lemma getL (m i : ℕ) (h : i ≤ m+1) : (L m).getD (i-1) (0,0) = e i :=
  L_prefix (i-1) m (i-1) (by omega) le_rfl

lemma e_rec (n : ℕ) (hn : 2 ≤ n) :
    e n = ((3*n^2-1) * ∑ k ∈ Icc 1 (n-1), (e k).1 * (e (n-k)).2,
      3*n * ∑ k ∈ Icc 1 (n-1), (e k).1 * (e (n-k)).2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  unfold e
  rw [show m + 2 - 1 = m + 1 by omega, L_succ]
  simp only [step]
  rw [List.getD_append_right _ _ _ _ (by rw [len_L])]
  simp only [len_L, Nat.sub_self, List.getD_cons_zero]
  have hs : ∀ k ∈ Icc 1 (m + 1 + 1 - 1),
      ((L m).getD (k - 1) (0, 0)).1 * ((L m).getD (m + 1 + 1 - k - 1) (0, 0)).2
      = (e k).1 * (e (m + 2 - k)).2 := by
    intro k hk
    simp only [mem_Icc] at hk
    rw [getL m k (by omega), show m + 1 + 1 - k - 1 = (m + 2 - k) - 1 by omega,
      getL m (m+2-k) (by omega)]
  rw [sum_congr rfl hs]
  simp [e]

open Classical in
noncomputable def chi (n : ℕ) : ZMod 2 := if ∃ k, n = 2^k then 1 else 0

lemma pow2_odd (m : ℕ) (h : ∃ k, m = 2^k) (ho : m % 2 = 1) : m = 1 := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => rfl
  | succ k => rw [pow_succ] at ho; omega

lemma chi_odd (m : ℕ) (h2 : 2 ≤ m) (ho : m % 2 = 1) : chi m = 0 := by
  unfold chi
  rw [if_neg]
  intro h
  have := pow2_odd m h ho
  omega

lemma pow2_double (m : ℕ) (hm : 1 ≤ m) : (∃ k, 2*m = 2^k) ↔ (∃ k, m = 2^k) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk <;> omega
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [pow_succ]; omega⟩

lemma chi_double (m : ℕ) (hm : 1 ≤ m) : chi (2*m) = chi m := by
  unfold chi
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((pow2_double m hm).1 h1) h2
  · exact absurd ((pow2_double m hm).2 h2) h1
  · rfl

lemma chi_sq (m : ℕ) : chi m * chi m = chi m := by
  unfold chi; split_ifs <;> simp

lemma chi_one : chi 1 = 1 := by
  unfold chi; rw [if_pos ⟨0, rfl⟩]

lemma sum_chi (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 (n-1), chi k * chi (n - k + 1) = chi n + chi (n+1) := by
  have hsplit : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by ext; simp; omega
  rw [hsplit, sum_insert (by simp),
    ← sum_filter_add_sum_filter_not _ (fun k => 2*k = n+1)]
  have h0 : ∑ k ∈ (Icc 2 (n-1)).filter (fun k => ¬ 2*k = n+1), chi k * chi (n-k+1) = 0 := by
    refine sum_involution (fun k _ => n+1-k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      rw [show n - (n+1-k) + 1 = k by omega, show n-k+1 = n+1-k by omega, mul_comm]
      exact CharTwo.add_self_eq_zero _
    · intro k hk _
      simp only [mem_filter, mem_Icc] at hk
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      omega
  rw [h0, add_zero, chi_one, one_mul, show n - 1 + 1 = n by omega]
  congr 1
  rcases Nat.even_or_odd' (n+1) with ⟨m, hm | hm⟩
  · have : (Icc 2 (n-1)).filter (fun k => 2*k = n+1) = {m} := by
      ext x; simp only [mem_filter, mem_Icc, mem_singleton]; omega
    rw [this, sum_singleton, show n - m + 1 = m by omega, hm, chi_double m (by omega), chi_sq]
  · have : (Icc 2 (n-1)).filter (fun k => 2*k = n+1) = ∅ := by
      ext x; simp only [mem_filter, mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, sum_empty, chi_odd (n+1) (by omega) (by omega)]

lemma main (n : ℕ) (hn : 1 ≤ n) :
    ((e n).1 : ZMod 2) = chi n ∧ ((e n).2 : ZMod 2) = chi (n+1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have : e 1 = (1, 1) := rfl
    rw [this, chi_one, show (1:ℕ)+1 = 2*1 from rfl, chi_double 1 le_rfl, chi_one]
    simp
  · rw [e_rec n h]
    have hs : ((∑ k ∈ Icc 1 (n-1), (e k).1 * (e (n-k)).2 : ℕ) : ZMod 2) = chi n + chi (n+1) := by
      push_cast
      rw [← sum_chi n h]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_Icc] at hk
      rw [(ih k (by omega) (by omega)).1, (ih (n-k) (by omega) (by omega)).2]
    simp only
    rw [Nat.cast_mul, Nat.cast_mul, hs, Nat.cast_sub (by nlinarith)]
    push_cast
    rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
    · have h1 : chi (n+1) = 0 := chi_odd (n+1) (by omega) (by omega)
      have h2 : (n : ZMod 2) = 0 := by
        rw [hj]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [h1, h2]
      generalize chi n = x
      revert x; decide
    · have h1 : chi n = 0 := chi_odd n (by omega) (by omega)
      have h2 : (n : ZMod 2) = 1 := by
        rw [hj]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rw [h1, h2]
      generalize chi (n+1) = x
      revert x; decide

end OeisA397349Sol

theorem solution : type_of% @_root_.OeisA397349.a_odd_iff := by
  intro n hn
  rw [OeisA397349Sol.a_eq, ← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd, (OeisA397349Sol.main n hn).1]
  unfold OeisA397349Sol.chi
  split_ifs with h <;> simp [h]
