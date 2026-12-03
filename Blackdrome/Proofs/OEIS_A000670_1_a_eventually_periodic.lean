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
import Blackdrome.Statements.OEIS_A000670_1

open OeisA000670 Finset

namespace BdrA670

def F (n k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (-1) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n

lemma F_zero (k : ℕ) : F 0 k = if k = 0 then 1 else 0 := by
  have h := add_pow (1 : ℤ) (-1) k
  rw [add_neg_cancel, zero_pow_eq] at h
  rw [h]
  unfold F
  refine sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma F_succ (n k : ℕ) : F (n + 1) (k + 1) = (k + 1) * (F n (k + 1) + F n k) := by
  have h2 : F n k = -∑ j ∈ range (k + 1 + 1),
      (-1) ^ (k + 1 - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
    rw [sum_range_succ _ (k + 1), Nat.choose_succ_self]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    unfold F
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.succ_sub this, pow_succ]
    ring
  rw [h2]
  unfold F
  rw [← sub_eq_add_neg, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h := Nat.choose_mul_succ_eq k j
  have h' : (k.choose j : ℤ) * (k + 1) = ((k + 1).choose j : ℤ) * ((k : ℤ) + 1 - j) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa [Nat.cast_sub hj'] using this
  rw [pow_succ]
  linear_combination ((-1 : ℤ) ^ (k + 1 - j) * (j : ℤ) ^ n) * h'

lemma fact_S2 : ∀ n k : ℕ, ((k.factorial * S2 n k : ℕ) : ℤ) = F n k := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [F_zero]
    cases k <;> simp [S2]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [S2, F]
    | succ k =>
      rw [F_succ, ← ih, ← ih]
      simp only [S2, Nat.factorial_succ]
      push_cast
      ring

lemma S2_gt : ∀ n k : ℕ, n < k → S2 n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [S2]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [S2, ih (k + 1) (by omega), ih k (by omega)]

lemma pow_per (m j n : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    j ^ (n + m.totient) ≡ j ^ n [MOD m] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
  by_cases hpj : p ∣ j
  · have he : e ≤ n := by
      have h1 : e < p ^ e := Nat.lt_pow_self hp.one_lt
      have h2 := Nat.le_of_dvd hm hpe
      omega
    have h : ∀ t, n ≤ t → p ^ e ∣ j ^ t := fun t ht =>
      (pow_dvd_pow p (he.trans ht)).trans (pow_dvd_pow_of_dvd hpj t)
    exact (Nat.modEq_zero_iff_dvd.mpr (h _ (Nat.le_add_right _ _))).trans
      (Nat.modEq_zero_iff_dvd.mpr (h _ le_rfl)).symm
  · have hc : Nat.Coprime j (p ^ e) :=
      Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hpj).symm)
    have h1 := Nat.ModEq.pow_totient hc
    obtain ⟨c, hc'⟩ := Nat.totient_dvd_of_dvd hpe
    have h2 : j ^ m.totient ≡ 1 [MOD p ^ e] := by
      rw [hc', pow_mul]
      simpa using h1.pow c
    rw [pow_add]
    simpa using h2.mul_left (j ^ n)

lemma a_cast (m n : ℕ) (hm : 0 < m) :
    (a n : ZMod m) = ∑ k ∈ range m, (F n k : ZMod m) := by
  have h1 : a n = ∑ k ∈ range (n + 1 + m), k.factorial * S2 n k := by
    unfold a
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [mem_range] at hk
    rw [S2_gt n k (by omega), mul_zero]
  have h2 : ∑ k ∈ range m, ((k.factorial * S2 n k : ℕ) : ZMod m)
      = ∑ k ∈ range (n + 1 + m), ((k.factorial * S2 n k : ℕ) : ZMod m) := by
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [mem_range] at hk
    rw [ZMod.natCast_eq_zero_iff]
    exact Dvd.dvd.mul_right (Nat.dvd_factorial hm (by omega)) _
  rw [h1, Nat.cast_sum, ← h2]
  refine sum_congr rfl fun k _ => ?_
  rw [← fact_S2, Int.cast_natCast]

end BdrA670

open BdrA670 in
theorem solution : type_of% @_root_.OeisA000670.a_eventually_periodic := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, a_cast k _ hk, a_cast k _ hk]
  refine sum_congr rfl fun i _ => ?_
  unfold F
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_per k j n hk hn)
  push_cast at h
  rw [h]
