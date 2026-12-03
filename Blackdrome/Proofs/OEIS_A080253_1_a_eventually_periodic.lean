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
public import Blackdrome.Statements.OEIS_A080253_1
import Blackdrome.Statements.OEIS_A080253_1

open Finset OeisA080253

namespace BdrAux

def T (m j : ℕ) : ℤ := ∑ i ∈ range (j + 1), (-1) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ m

lemma T_zero (j : ℕ) : T 0 j = (0 : ℤ) ^ j := by
  have h := add_pow (1 : ℤ) (-1) j
  rw [add_neg_cancel] at h
  rw [h]
  unfold T
  refine sum_congr rfl fun i _ => ?_
  simp

lemma T_rec (m j : ℕ) : T (m + 1) (j + 1) = ((j : ℤ) + 1) * (T m (j + 1) + T m j) := by
  have h2 : ∑ i ∈ range (j + 1 + 1), (-1 : ℤ) ^ (j + 1 - i) * (j.choose i : ℤ) * (i : ℤ) ^ m
      = - T m j := by
    rw [sum_range_succ, Nat.choose_succ_self]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    unfold T
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    rw [Nat.succ_sub hi', pow_succ]
    ring
  have h1 : T (m + 1) (j + 1) = ((j : ℤ) + 1) * T m (j + 1)
      - ((j : ℤ) + 1) * ∑ i ∈ range (j + 1 + 1),
          (-1 : ℤ) ^ (j + 1 - i) * (j.choose i : ℤ) * (i : ℤ) ^ m := by
    unfold T
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j + 1 := by simpa [Nat.lt_succ_iff] using hi
    have hc := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_mul_succ_eq j i)
    simp only [Nat.cast_mul, Nat.cast_sub hi', Nat.cast_add, Nat.cast_one] at hc
    rw [pow_succ]
    linear_combination ((-1 : ℤ) ^ (j + 1 - i) * (i : ℤ) ^ m) * hc
  rw [h1, h2]
  ring

lemma surj (m : ℕ) : ∀ j, (j.factorial : ℤ) * (S2 m j : ℤ) = T m j := by
  induction m with
  | zero =>
    intro j
    rw [T_zero]
    cases j with
    | zero => simp [S2]
    | succ j => simp [S2]
  | succ m ih =>
    intro j
    cases j with
    | zero => simp [S2, T]
    | succ j =>
      rw [T_rec, ← ih (j + 1), ← ih j]
      simp only [S2, Nat.factorial_succ]
      push_cast
      ring

lemma S2_eq_zero (m : ℕ) : ∀ j, m < j → S2 m j = 0 := by
  induction m with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => simp [S2]
  | succ m ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp [S2, ih (j + 1) (by omega), ih j (by omega)]

lemma fub_mod (k m : ℕ) (hk : 0 < k) : (fub m : ZMod k) = ∑ j ∈ range k, (T m j : ZMod k) := by
  have e : ∀ j, (T m j : ZMod k) = ((j.factorial * S2 m j : ℕ) : ZMod k) := by
    intro j
    rw [← surj]
    push_cast
    ring
  simp_rw [e]
  unfold fub
  rw [Nat.cast_sum]
  have A : ∑ j ∈ range (m + 1), ((j.factorial * S2 m j : ℕ) : ZMod k)
      = ∑ j ∈ range (m + 1 + k), ((j.factorial * S2 m j : ℕ) : ZMod k) := by
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [S2_eq_zero m j (by simp at hj; omega)]
    simp
  have B : ∑ j ∈ range k, ((j.factorial * S2 m j : ℕ) : ZMod k)
      = ∑ j ∈ range (m + 1 + k), ((j.factorial * S2 m j : ℕ) : ZMod k) := by
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial hk (by simpa using hj)) _
  rw [A, B]

lemma a_mod (k n : ℕ) (hk : 0 < k) : (a n : ZMod k) =
    ∑ j ∈ range k, ∑ i ∈ range (j + 1),
      (-1) ^ (j - i) * (j.choose i : ZMod k) * ((2 * i + 1 : ℕ) : ZMod k) ^ n := by
  have h1 : a n = ∑ m ∈ range (n + 1), n.choose m * 2 ^ m * fub m := by
    unfold a
    rw [← sum_range_reflect (fun m => n.choose m * 2 ^ m * fub m) (n + 1)]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ≤ n := by simpa [Nat.lt_succ_iff] using ht
    have : n + 1 - 1 - t = n - t := by omega
    rw [this, Nat.choose_symm ht']
  have h2 : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ZMod k) ^ n
      = ∑ m ∈ range (n + 1), (n.choose m : ZMod k) * 2 ^ m * (i : ZMod k) ^ m := by
    intro i
    push_cast
    rw [add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_pow]
    ring
  rw [h1]
  push_cast [fub_mod k _ hk]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold T
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have := h2 i
  push_cast at this
  rw [this, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

lemma pow_per (k x n : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    x ^ (n + Nat.totient k) ≡ x ^ n [MOD k] := by
  have key : k ∣ x ^ n * (x ^ Nat.totient k - 1) := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    by_cases hx : p ∣ x
    · apply dvd_mul_of_dvd_left
      have he : e ≤ n := by
        have h1 : p ^ e ≤ k := Nat.le_of_dvd hk hpe
        have h2 : e < p ^ e := Nat.lt_pow_self hp.one_lt
        omega
      exact (pow_dvd_pow_of_dvd hx e).trans (pow_dvd_pow x he)
    · apply dvd_mul_of_dvd_right
      have hc : Nat.Coprime x (p ^ e) :=
        Nat.Coprime.pow_right e (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hx))
      have h1 := Nat.ModEq.pow_totient hc
      obtain ⟨d, hd⟩ := Nat.totient_dvd_of_dvd hpe
      have h2 : x ^ Nat.totient k ≡ 1 [MOD p ^ e] := by
        rw [hd, pow_mul]
        simpa using h1.pow d
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hx (h ▸ dvd_zero p))
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx0)).1 h2.symm
  rcases Nat.eq_zero_or_pos x with h | hx0
  · subst h
    rw [zero_pow (by omega), zero_pow (by omega)]
  · refine ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hx0 (by omega))).2 ?_).symm
    rw [pow_add]
    rwa [Nat.mul_sub_one] at key

end BdrAux

public theorem solution : type_of% @_root_.OeisA080253.a_eventually_periodic := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, BdrAux.a_mod k _ hk, BdrAux.a_mod k _ hk]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (BdrAux.pow_per k (2 * i + 1) n hk hn)
  rw [Nat.cast_pow, Nat.cast_pow] at h
  rw [h]
