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
import Blackdrome.Statements.OEIS_A064618_1

open Finset

namespace BdrA064618

open OeisA064618

lemma S2_zero_succ (j : ℕ) : S2 0 (j + 1) = 0 := by simp [S2]
lemma S2_succ_zero (n : ℕ) : S2 (n + 1) 0 = 0 := by simp [S2]
lemma S2_succ_succ (n j : ℕ) : S2 (n + 1) (j + 1) = (j + 1) * S2 n (j + 1) + S2 n j := by
  simp [S2]

lemma S2_eq_zero : ∀ n j : ℕ, n < j → S2 n j = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, j + 1, _ => S2_zero_succ j
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j + 1, h => by
    rw [S2_succ_succ, S2_eq_zero n (j + 1) (by omega), S2_eq_zero n j (by omega)]
    simp

lemma desc_step (i j : ℕ) :
    i * i.descFactorial j = i.descFactorial (j + 1) + j * i.descFactorial j := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt j i with h | h
  · rw [← add_mul, Nat.sub_add_cancel h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

lemma stir_desc (i M : ℕ) (hM : i < M) :
    ∀ n, ∑ j ∈ range M, S2 n j * i.descFactorial j = i ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  intro n
  induction n with
  | zero =>
    rw [sum_range_succ']
    simp [S2]
  | succ n ih =>
    rw [pow_succ, ← ih, sum_mul]
    have h1 : ∀ j ∈ range (m + 1), S2 n j * i.descFactorial j * i
        = S2 n j * i.descFactorial (j + 1) + j * S2 n j * i.descFactorial j := by
      intro j _
      rw [mul_assoc, mul_comm _ i, desc_step]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ (fun j => S2 n j * i.descFactorial (j + 1)),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : i < m + 1), mul_zero, add_zero,
      sum_range_succ' (fun j => j * S2 n j * i.descFactorial j), sum_range_succ']
    simp only [S2_succ_succ, S2_succ_zero, zero_mul, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring

lemma pow_modEq (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : k ≤ n) (i : ℕ) :
    i ^ (n + Nat.totient k) ≡ i ^ n [MOD k] := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_pow (by omega), zero_pow (by omega)]
  have hle : i ^ n ≤ i ^ (n + Nat.totient k) := Nat.pow_le_pow_right hi (by omega)
  refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
  rw [pow_add, ← Nat.mul_sub_one]
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
  intro p e hp hpe
  by_cases hpi : p ∣ i
  · have he : e ≤ n := by
      have h1 : e < p ^ e := Nat.lt_pow_self hp.one_lt
      have h2 : p ^ e ≤ k := Nat.le_of_dvd hk hpe
      omega
    apply Dvd.dvd.mul_right
    exact (pow_dvd_pow p he).trans (pow_dvd_pow_of_dvd hpi n)
  · apply Dvd.dvd.mul_left
    have hcop : Nat.Coprime i (p ^ e) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpi).symm
    have h1 := Nat.ModEq.pow_totient hcop
    obtain ⟨c, hc⟩ := Nat.totient_dvd_of_dvd hpe
    have h2 : i ^ Nat.totient k ≡ 1 [MOD p ^ e] := by
      rw [hc, pow_mul]
      simpa using h1.pow c
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hi)).mp h2.symm

lemma U_eq (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : k ≤ n) :
    ∀ i, i < k → (((i.factorial * S2 (n + Nat.totient k) i : ℕ)) : ZMod k)
      = ((i.factorial * S2 n i : ℕ) : ZMod k) := by
  have key : ∀ m i : ℕ, ((i ^ m : ℕ) : ZMod k) =
      ∑ j ∈ range i, ((i.choose j : ℕ) : ZMod k) * ((j.factorial * S2 m j : ℕ) : ZMod k)
        + ((i.factorial * S2 m i : ℕ) : ZMod k) := by
    intro m i
    rw [← stir_desc i (i + 1) (by omega) m, sum_range_succ]
    push_cast
    congr 1
    · apply sum_congr rfl; intro j _
      rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    · rw [Nat.descFactorial_self]; ring
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hp : ((i ^ (n + Nat.totient k) : ℕ) : ZMod k) = ((i ^ n : ℕ) : ZMod k) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_modEq k hk n hn i)
    rw [key, key] at hp
    have hs : ∑ j ∈ range i, ((i.choose j : ℕ) : ZMod k) *
          ((j.factorial * S2 (n + Nat.totient k) j : ℕ) : ZMod k)
        = ∑ j ∈ range i, ((i.choose j : ℕ) : ZMod k) * ((j.factorial * S2 n j : ℕ) : ZMod k) := by
      apply sum_congr rfl; intro j hj
      rw [ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega)]
    rw [hs] at hp
    exact add_left_cancel hp

lemma a_eq (n M : ℕ) (h : n < M) : a n = ∑ j ∈ range M, S2 n j * j.factorial ^ 2 := by
  unfold a
  apply sum_subset (by intro x; simp; omega)
  intro j hj hj'
  rw [S2_eq_zero n j (by simp at hj hj'; omega), zero_mul]

lemma a_cast (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (a n : ZMod k) = ∑ j ∈ range k, ((j.factorial : ℕ) : ZMod k) *
      ((j.factorial * S2 n j : ℕ) : ZMod k) := by
  rw [a_eq n (n + k + 1) (by omega), ← sum_range_add_sum_Ico _ (by omega : k ≤ n + k + 1)]
  push_cast
  rw [sum_eq_zero (s := Ico k (n + k + 1)), add_zero]
  · apply sum_congr rfl; intro j _; ring
  · intro j hj
    have : ((j.factorial : ℕ) : ZMod k) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hk (mem_Ico.mp hj).1)
    rw [this]; ring

end BdrA064618

theorem solution : type_of% @_root_.OeisA064618.a_eventually_periodic := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, BdrA064618.a_cast k hk, BdrA064618.a_cast k hk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [BdrA064618.U_eq k hk n hn j (Finset.mem_range.mp hj)]
