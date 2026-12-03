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

import Blackdrome.Statements.OEIS_A052895_1
public import Blackdrome.Statements.OEIS_A052895_1

open Finset OeisA052895

def f (n j : ℕ) : ℤ := ∑ i ∈ range (j+1), (-1)^(j-i) * (j.choose i : ℤ) * (i:ℤ)^n

lemma f_zero_left (j : ℕ) : f 0 j = (0:ℤ)^j := by
  have h := add_pow (1:ℤ) (-1) j
  rw [add_neg_cancel] at h
  rw [h]
  unfold f
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma f_rec (n j : ℕ) : f (n+1) (j+1) = (j+1) * (f n (j+1) + f n j) := by
  have h2 : f n j = - ∑ i ∈ range (j+2), (-1)^(j+1-i) * (j.choose i : ℤ) * (i:ℤ)^n := by
    rw [sum_range_succ, Nat.choose_succ_self]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    unfold f
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.succ_sub this, pow_succ]
    ring
  rw [h2]
  unfold f
  rw [← sub_eq_add_neg, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have key : (i:ℤ) * ((j+1).choose i : ℤ) = (j+1) * (((j+1).choose i : ℤ) - (j.choose i : ℤ)) := by
    cases i with
    | zero => simp
    | succ m =>
      have h1 := Nat.add_one_mul_choose_eq j m
      have h3 := Nat.choose_succ_succ' j m
      have e1 : ((j:ℤ)+1) * (j.choose m : ℤ) = ((j+1).choose (m+1) : ℤ) * ((m:ℤ)+1) := by
        exact_mod_cast h1
      have e2 : ((j+1).choose (m+1) : ℤ) = (j.choose m : ℤ) + (j.choose (m+1) : ℤ) := by
        exact_mod_cast h3
      have e3 : ((j+1).choose (m+1) : ℤ) - (j.choose (m+1) : ℤ) = (j.choose m : ℤ) := by
        rw [e2]; ring
      rw [e3, e1]; push_cast; ring
  rw [pow_succ]
  linear_combination ((-1:ℤ)^(j+1-i) * (i:ℤ)^n) * key

lemma f_eq (n j : ℕ) : (j.factorial : ℤ) * (S2 n j : ℤ) = f n j := by
  induction n generalizing j with
  | zero =>
    rw [f_zero_left]
    cases j with
    | zero => simp [S2]
    | succ j => simp [S2]
  | succ n ih =>
    cases j with
    | zero => simp [S2, f]
    | succ j =>
      rw [f_rec, ← ih, ← ih, S2, Nat.factorial_succ]
      push_cast
      ring

lemma pow_per (k i n : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    (k:ℤ) ∣ (i:ℤ)^(n + Nat.totient k) - (i:ℤ)^n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rw [← Int.natCast_dvd]
  have h : i^n ≡ i^(n + Nat.totient k) [MOD p^e] := by
    by_cases hpi : p ∣ i
    · have hen : e ≤ n := by
        have h1 : e < p^e := Nat.lt_pow_self hp.one_lt
        have h2 : p^e ≤ k := Nat.le_of_dvd hk hpe
        omega
      have d1 : p^e ∣ i^n := (pow_dvd_pow p hen).trans (pow_dvd_pow_of_dvd hpi n)
      have d2 : p^e ∣ i^(n + Nat.totient k) := by
        rw [pow_add]; exact d1.mul_right _
      exact (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
    · have hc : Nat.Coprime i (p^e) :=
        Nat.Coprime.pow_right e ((hp.coprime_iff_not_dvd.mpr hpi).symm)
      have h1 := Nat.ModEq.pow_totient hc
      obtain ⟨c, hc'⟩ := Nat.totient_dvd_of_dvd hpe
      have h2 : i^(Nat.totient k) ≡ 1 [MOD p^e] := by
        rw [hc', pow_mul]
        simpa using h1.pow c
      rw [pow_add]
      simpa using (h2.mul_left (i^n)).symm
  have := Nat.modEq_iff_dvd.mp h
  exact_mod_cast this

public theorem solution : type_of% @_root_.OeisA052895.a_eventually_periodic := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  have trunc : ∀ m, k ≤ m → ((a m : ℕ) : ZMod k)
      = ∑ j ∈ range k, ((f m j : ℤ) : ZMod k) * (catalan j : ZMod k) := by
    intro m hm
    unfold a
    rw [Nat.cast_sum]
    have hsub : range k ⊆ range (m+1) := range_mono (by omega)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j _ => ?_
      rw [← f_eq]
      push_cast
      ring
    · intro j _ hj
      have : k ≤ j := by simpa using hj
      have h0 : ((j.factorial : ℕ) : ZMod k) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hk this)
      push_cast
      rw [h0]; ring
  rw [← ZMod.natCast_eq_natCast_iff, trunc n hn, trunc _ (le_trans hn (Nat.le_add_right _ _))]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  unfold f
  push_cast
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr (pow_per k i n hk hn)
  push_cast at this
  exact sub_eq_zero.mp this
