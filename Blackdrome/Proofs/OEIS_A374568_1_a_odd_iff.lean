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

public import Blackdrome.Statements.OEIS_A374568_1
import Blackdrome.Statements.OEIS_A374568_1

open OeisA374568 Polynomial

namespace BdrA374568

lemma step_length (L : List ℤ) : (step L).length = L.length + 1 := by
  simp [step]

lemma iter_length (n : ℕ) : ((step^[n]) [0]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', step_length, ih]

lemma step_getD_lt (L : List ℤ) (k : ℕ) (h : k < L.length) :
    (step L).getD k 0 = L.getD k 0 := by
  unfold step
  simp only
  rw [List.getD_append _ _ _ _ h]

lemma iter_getD (n k : ℕ) (h : k ≤ n) : ((step^[n]) [0]).getD k 0 = a k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [a]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · rw [Function.iterate_succ_apply', step_getD_lt _ _ (by rw [iter_length]; exact h')]
      exact ih (by omega)
    · obtain rfl : k = n + 1 := by omega
      simp only [a]

lemma step_getD_len (L : List ℤ) (n : ℕ) (hn : L.length = n) :
    (step L).getD n 0 = (if n = 1 then 1 else 0)
      - (∑ k ∈ Finset.Ico 1 n, L.getD k 0 * (Nat.choose k (n - k) : ℤ) * (-1) ^ (n - k))
      + ∑ i ∈ Finset.range (n + 1),
          ((List.range (n + 1)).map fun m =>
            ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)).getD i 0 *
          ((List.range (n + 1)).map fun m =>
            ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)).getD (n - i) 0 := by
  subst hn
  unfold step
  simp only
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

noncomputable def g (n : ℕ) : ZMod 2 := by
  classical exact if ∃ k : ℕ, n = 4 ^ k then 1 else 0

lemma g_sum (N k : ℕ) (h : k < N) :
    g k = ∑ j ∈ Finset.range N, if k = 4 ^ j then (1 : ZMod 2) else 0 := by
  classical
  unfold g
  split_ifs with hk
  · obtain ⟨j, hj⟩ := hk
    have hjN : j < N := by
      have : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
      omega
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Nat.pow_right_injective (by norm_num : 2 ≤ 4) (e.symm.trans hj))
    · intro h'
      exact absurd (Finset.mem_range.mpr hjN) h'
  · symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro e
    exact hk ⟨j, e⟩

lemma coeff_u (m i : ℕ) :
    (((X + X ^ 2 : (ZMod 2)[X])) ^ m).coeff i
      = if m ≤ i then (Nat.choose m (i - m) : ZMod 2) else 0 := by
  have : (X + X ^ 2 : (ZMod 2)[X]) ^ m = X ^ m * (1 + X) ^ m := by
    rw [← mul_pow]; ring_nf
  rw [this, coeff_X_pow_mul']
  simp only [coeff_one_add_X_pow]

noncomputable def H (N : ℕ) : (ZMod 2)[X] := ∑ j ∈ Finset.range N, (X + X ^ 2) ^ (4 ^ j)

lemma H_coeff (N i : ℕ) (h : i < N) :
    (H N).coeff i = ∑ k ∈ Finset.Icc 1 i, g k * (Nat.choose k (i - k) : ZMod 2) := by
  have e : ∀ k ∈ Finset.Icc 1 i, g k * (Nat.choose k (i - k) : ZMod 2)
      = ∑ j ∈ Finset.range N, if k = 4 ^ j then (Nat.choose k (i - k) : ZMod 2) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [g_sum N k (by omega), Finset.sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl e, Finset.sum_comm, H, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_u, Finset.sum_ite_eq']
  have : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  simp [Finset.mem_Icc, this]

lemma H_sq (N : ℕ) : H N ^ 2 = H N + X + X ^ (4 ^ N) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  induction N with
  | zero =>
    simp only [H, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add]
    linear_combination (-(X : (ZMod 2)[X])) * h2
  | succ N ih =>
    have hs : H (N + 1) = H N + (X + X ^ 2) ^ (4 ^ N) := by
      simp only [H, Finset.sum_range_succ]
    have hp : (X + X ^ 2 : (ZMod 2)[X]) ^ (4 ^ N) = X ^ (4 ^ N) + (X ^ (4 ^ N)) ^ 2 := by
      have e4 : 4 ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
      rw [e4, add_pow_char_pow]
      ring
    have h4 : (X : (ZMod 2)[X]) ^ (4 ^ (N + 1)) = (X ^ (4 ^ N)) ^ 4 := by
      rw [← pow_mul, pow_succ]
    rw [hs, hp, h4]
    generalize (X : (ZMod 2)[X]) ^ (4 ^ N) = Y at *
    linear_combination ih + (H N * (Y + Y ^ 2) + Y ^ 3) * h2

lemma main (n : ℕ) : (a n : ZMod 2) = g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : ¬ ∃ k : ℕ, 0 = 4 ^ k := by
        rintro ⟨k, hk⟩
        have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
        omega
      rw [a_0]
      simp [g, this]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set L := (step^[m]) [0] with hL
    have hlen : L.length = m + 1 := iter_length m
    have han : a (m + 1) = (step L).getD (m + 1) 0 := by
      unfold a
      rw [Function.iterate_succ_apply']
    have hLk : ∀ k < m + 1, (L.getD k 0 : ZMod 2) = g k := by
      intro k hk
      rw [hL, iter_getD m k (by omega)]
      exact ih k hk
    have hL0 : L.getD (m + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [han, step_getD_len L (m + 1) hlen]
    set n := m + 1 with hndef
    set N := n + 1 with hN
    set C : ZMod 2 := ∑ k ∈ Finset.Ico 1 n, g k * (Nat.choose k (n - k) : ZMod 2) with hC
    have hCn : ((∑ k ∈ Finset.Ico 1 n,
        L.getD k 0 * (Nat.choose k (n - k) : ℤ) * (-1) ^ (n - k) : ℤ) : ZMod 2) = C := by
      rw [Int.cast_sum, hC]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ico] at hk
      have : (-1 : ZMod 2) = 1 := by decide
      push_cast
      rw [hLk k hk.2, this, one_pow, mul_one]
    have hHn : (H N).coeff n = C + g n := by
      rw [H_coeff N n (by omega), ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
      simp [hC]
    have hH0 : (H N).coeff 0 = 0 := by
      rw [H_coeff N 0 (by omega)]
      simp
    have hsq : ((∑ i ∈ Finset.range (n + 1),
          ((List.range (n + 1)).map fun m =>
            ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)).getD i 0 *
          ((List.range (n + 1)).map fun m =>
            ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)).getD (n - i) 0 : ℤ)
          : ZMod 2) = (H N ^ 2).coeff n := by
      rw [sq (H N), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (H N).coeff i * (H N).coeff j), Int.cast_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hB : ∀ j, j ≤ n → j ≠ n →
          ((((List.range (n + 1)).map fun m =>
            ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)).getD j 0 : ℤ)
            : ZMod 2) = (H N).coeff j := by
        intro j hj hjn
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
          H_coeff N j (by omega), Int.cast_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        push_cast
        rw [hLk k (by omega)]
      have hB0 : (((List.range (n + 1)).map fun m =>
            ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)).getD 0 0 : ℤ) = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
        simp
      rw [Int.cast_mul]
      by_cases h0 : i = 0
      · subst h0
        rw [hB0, hH0]
        simp
      by_cases h1 : i = n
      · subst h1
        rw [Nat.sub_self, hB0, hH0]
        simp
      rw [hB i (by omega) h1, hB (n - i) (by omega) (by omega)]
    have h4 : n ≠ 4 ^ N := by
      have : N < 4 ^ N := Nat.lt_pow_self (by norm_num)
      omega
    rw [Int.cast_add, Int.cast_sub, hCn, hsq, H_sq, coeff_add, coeff_add, hHn, coeff_X,
      coeff_X_pow, if_neg h4]
    have h2 : (2 : ZMod 2) = 0 := by decide
    by_cases h1 : n = 1
    · rw [if_pos h1, if_pos h1.symm]
      push_cast
      linear_combination h2
    · rw [if_neg h1, if_neg (Ne.symm h1)]
      push_cast
      ring

end BdrA374568

public section

theorem solution : type_of% @_root_.OeisA374568.a_odd_iff := by
  intro n
  have h := BdrA374568.main n
  have key : a n % 2 = 1 ↔ (a n : ZMod 2) = 1 := by
    have := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    simp only [Int.cast_one] at this
    rw [this]
    norm_num
  rw [key, h]
  unfold BdrA374568.g
  split_ifs with hk
  · simp [hk]
  · simp [hk]
