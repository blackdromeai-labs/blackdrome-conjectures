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

public import Blackdrome.Statements.OEIS_A004123_1
import Blackdrome.Statements.OEIS_A004123_1

open Finset OeisA004123

namespace BdrA004123

lemma pow_period (k : ℕ) : 0 < k → ∀ i n : ℕ, k ≤ n →
    i ^ (n + Nat.totient k) ≡ i ^ n [MOD k] := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ i n hn
    by_cases h : p ∣ i
    · have h1 : ∀ m, e ≤ m → i ^ m ≡ 0 [MOD p ^ e] := fun m hm =>
        Nat.modEq_zero_iff_dvd.2 ((pow_dvd_pow p hm).trans (pow_dvd_pow_of_dvd h m))
      have he' : e ≤ n := le_trans (le_of_lt (Nat.lt_pow_self hp.one_lt)) hn
      exact (h1 _ (le_trans he' (Nat.le_add_right _ _))).trans (h1 n he').symm
    · have hc : Nat.Coprime i (p ^ e) :=
        Nat.Coprime.pow_right e ((hp.coprime_iff_not_dvd.2 h).symm)
      have := (Nat.ModEq.pow_totient hc).mul_left (i ^ n)
      simpa [pow_add] using this
  | zero => intro h; omega
  | one => intro _ i n _; exact Nat.modEq_one
  | coprime a b ha hb hab iha ihb =>
    intro _ i n hn
    have iter : ∀ m : ℕ, (∀ i n : ℕ, m ≤ n → i ^ (n + Nat.totient m) ≡ i ^ n [MOD m]) →
        m ≤ n → ∀ t, i ^ (n + Nat.totient m * t) ≡ i ^ n [MOD m] := by
      intro m hm hmn t
      induction t with
      | zero => simpa using Nat.ModEq.refl _
      | succ t ih =>
        have e : n + Nat.totient m * (t + 1) = (n + Nat.totient m * t) + Nat.totient m := by
          ring
        rw [e]
        exact (hm i _ (le_trans hmn (Nat.le_add_right _ _))).trans ih
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a (by omega)) hn
    have hbn : b ≤ n := le_trans (Nat.le_mul_of_pos_left b (by omega)) hn
    rw [Nat.totient_mul hab, ← Nat.modEq_and_modEq_iff_modEq_mul hab]
    refine ⟨iter a (iha (by omega)) han _, ?_⟩
    rw [mul_comm]
    exact iter b (ihb (by omega)) hbn _

def F (j n : ℕ) : ℤ := ∑ i ∈ range (j + 1), (-1) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n

lemma F_rec (j n : ℕ) : F (j + 1) (n + 1) = (j + 1) * (F (j + 1) n + F j n) := by
  have key : F (j + 1) (n + 1) - (j + 1) * F (j + 1) n = (j + 1) * F j n := by
    unfold F
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_range_succ]
    have last : (-1 : ℤ) ^ (j + 1 + (j + 1)) * ((j+1).choose (j+1) : ℤ) * ((j+1 : ℕ) : ℤ) ^ (n+1)
        - (j + 1) * ((-1) ^ (j + 1 + (j + 1)) * ((j+1).choose (j+1) : ℤ) * ((j+1 : ℕ) : ℤ) ^ n)
        = 0 := by
      push_cast; ring
    rw [last, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j + 1 := le_of_lt (mem_range.1 hi)
    have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_mul_succ_eq j i)
    simp only [Nat.cast_mul, Nat.cast_sub hi'] at h
    push_cast at h
    have e : (-1 : ℤ) ^ (j + 1 + i) = -(-1) ^ (j + i) := by
      rw [show j + 1 + i = (j + i) + 1 by omega, pow_succ]; ring
    rw [e]
    linear_combination (-(-1 : ℤ) ^ (j + i) * (i : ℤ) ^ n) * h
  linear_combination key

lemma F_eq : ∀ n j : ℕ, F j n = (j.factorial : ℤ) * (S2 n j : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp [F, S2]
    | succ j =>
      have h := Int.alternating_sum_range_choose_of_ne (n := j + 1) (by omega)
      have : F (j+1) 0 = (-1) ^ (j+1) *
          ∑ i ∈ range (j + 1 + 1), (-1 : ℤ) ^ i * ((j+1).choose i : ℤ) := by
        unfold F
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_add]; ring
      rw [this, h]
      simp [S2]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [F, S2]
    | succ j =>
      rw [F_rec, ih, ih]
      simp only [S2, Nat.factorial_succ]
      push_cast; ring

end BdrA004123

open BdrA004123

public theorem solution : type_of% @_root_.OeisA004123.a_eventually_periodic := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  have trunc : ∀ m : ℕ, (a m : ZMod k)
      = ∑ j ∈ range k, (2 : ZMod k) ^ j * ((F j m : ℤ) : ZMod k) := by
    intro m
    have h1 : (a m : ZMod k)
        = ∑ j ∈ range (m + 1 + k), (2 : ZMod k) ^ j * ((F j m : ℤ) : ZMod k) := by
      have S2z : ∀ n j : ℕ, n < j → S2 n j = 0 := by
        intro n
        induction n with
        | zero =>
          intro j hj
          cases j with
          | zero => omega
          | succ j => simp [S2]
        | succ n ih =>
          intro j hj
          cases j with
          | zero => omega
          | succ j => simp [S2, ih (j+1) (by omega), ih j (by omega)]
      unfold a
      push_cast
      rw [← sum_subset (range_mono (Nat.le_add_right (m+1) k))]
      · refine sum_congr rfl fun j _ => ?_
        rw [F_eq]; push_cast; ring
      · intro j _ hj
        rw [mem_range] at hj
        rw [F_eq, S2z m j (by omega)]
        simp
    rw [h1]
    symm
    apply sum_subset (range_mono (Nat.le_add_left k (m+1)))
    intro j _ hj
    rw [mem_range] at hj
    have : (j.factorial : ZMod k) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hk (by omega))
    rw [F_eq]; push_cast; rw [this]; ring
  rw [← ZMod.natCast_eq_natCast_iff, trunc, trunc]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  unfold F
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (pow_period k hk i n hn)
  push_cast at this
  rw [this]
