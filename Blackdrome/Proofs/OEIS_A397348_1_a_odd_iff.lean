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

public import Blackdrome.Statements.OEIS_A397348_1
import Blackdrome.Statements.OEIS_A397348_1

open OeisA397348 Finset

namespace BdrSol

lemma step_eq (L : List ℚ) : step L = L ++ [3 * L.length * L.getD (L.length - 1) 0 +
    L.length * ∑ j ∈ Finset.Icc 2 (L.length - 1),
      (((3 * j ^ 2 - 1 : ℚ)) / j) * L.getD j 0 * L.getD (L.length - j) 0] := rfl

lemma len (k : ℕ) : ((step^[k]) [1, 1]).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp [step_eq, ih]

lemma stab (k i : ℕ) (h : i < k + 2) : ((step^[k]) [1, 1]).getD i 0 = a i := by
  induction k with
  | zero =>
    unfold a
    interval_cases i <;> rfl
  | succ k ih =>
    by_cases hi : i < k + 2
    · rw [← ih hi, Function.iterate_succ_apply']
      rw [step_eq, List.getD_append]
      rw [len]; exact hi
    · have : i = k + 2 := by omega
      subst this
      unfold a
      have : k + 2 - 1 = k + 1 := by omega
      rw [this]

lemma rec_a (n : ℕ) (hn : 2 ≤ n) : a n = 3 * n * a (n - 1) +
    n * ∑ j ∈ Finset.Icc 2 (n - 1), (((3 * j ^ 2 - 1 : ℚ)) / j) * a j * a (n - j) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : a (k + 2) = ((step^[k + 1]) [1, 1]).getD (k + 2) 0 := by
    rw [stab (k+1) (k+2) (by omega)]
  rw [h1, Function.iterate_succ_apply']
  rw [step_eq]
  rw [List.getD_append_right _ _ _ _ (by rw [len])]
  simp only [len, Nat.sub_self, List.getD_cons_zero]
  have hsum : ∑ j ∈ Finset.Icc 2 (k + 2 - 1), (((3 * j ^ 2 - 1 : ℚ)) / j) *
        ((step^[k]) [1, 1]).getD j 0 * ((step^[k]) [1, 1]).getD (k + 2 - j) 0
      = ∑ j ∈ Finset.Icc 2 (k + 2 - 1), (((3 * j ^ 2 - 1 : ℚ)) / j) * a j * a (k + 2 - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [stab k j (by omega), stab k (k + 2 - j) (by omega)]
  rw [hsum, stab k (k + 2 - 1) (by omega)]

lemma integ (n : ℕ) : 1 ≤ n → ∃ c : ℤ, a n = n * c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this
      exact ⟨1, by rw [a_1]; simp⟩
    · have h2' : 2 ≤ n := by omega
      choose! c hc using ih
      refine ⟨3 * (((n-1 : ℕ) : ℤ) * c (n-1)) +
        ∑ j ∈ Finset.Icc 2 (n - 1), (3 * (j:ℤ) ^ 2 - 1) * c j * (((n - j : ℕ) : ℤ) * c (n - j)), ?_⟩
      rw [rec_a n h2']
      have e1 : a (n-1) = ((n-1 : ℕ) : ℚ) * (c (n-1) : ℚ) := hc (n-1) (by omega) (by omega)
      have e2 : ∑ j ∈ Finset.Icc 2 (n - 1), (((3 * j ^ 2 - 1 : ℚ)) / j) * a j * a (n - j)
          = ∑ j ∈ Finset.Icc 2 (n - 1),
            (3 * (j:ℚ) ^ 2 - 1) * (c j : ℚ) * (((n - j : ℕ) : ℚ) * (c (n - j) : ℚ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [hc j (by omega) (by omega), hc (n-j) (by omega) (by omega)]
        have : (j:ℚ) ≠ 0 := by
          have : j ≠ 0 := by omega
          exact_mod_cast this
        field_simp
      rw [e1, e2]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_pow,
        Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
      ring

noncomputable def c (n : ℕ) : ℤ := if h : 1 ≤ n then (integ n h).choose else 0

lemma hc (n : ℕ) (h : 1 ≤ n) : a n = n * c n := by
  unfold c
  rw [dif_pos h]
  exact (integ n h).choose_spec

lemma c_one : c 1 = 1 := by
  have := hc 1 le_rfl
  rw [a_1] at this
  simp at this
  exact_mod_cast this.symm

lemma c_rec (n : ℕ) (h2 : 2 ≤ n) : c n = 3 * (((n-1 : ℕ) : ℤ) * c (n-1)) +
    ∑ j ∈ Finset.Icc 2 (n - 1), (3 * (j:ℤ) ^ 2 - 1) * c j * (((n - j : ℕ) : ℤ) * c (n - j)) := by
  have key : (n:ℚ) * (c n : ℚ) = (n:ℚ) * ((3 * (((n-1 : ℕ) : ℤ) * c (n-1)) +
    ∑ j ∈ Finset.Icc 2 (n - 1), (3 * (j:ℤ) ^ 2 - 1) * c j * (((n - j : ℕ) : ℤ) * c (n - j)) : ℤ) : ℚ) := by
    rw [← hc n (by omega), rec_a n h2]
    have e1 : a (n-1) = ((n-1 : ℕ) : ℚ) * (c (n-1) : ℚ) := hc (n-1) (by omega)
    have e2 : ∑ j ∈ Finset.Icc 2 (n - 1), (((3 * j ^ 2 - 1 : ℚ)) / j) * a j * a (n - j)
        = ∑ j ∈ Finset.Icc 2 (n - 1),
          (3 * (j:ℚ) ^ 2 - 1) * (c j : ℚ) * (((n - j : ℕ) : ℚ) * (c (n - j) : ℚ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [hc j (by omega), hc (n-j) (by omega)]
      have : (j:ℚ) ≠ 0 := by
        have : j ≠ 0 := by omega
        exact_mod_cast this
      field_simp
    rw [e1, e2]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
    ring
  have hn : (n:ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have := mul_left_cancel₀ hn key
  exact_mod_cast this

noncomputable def e (n : ℕ) : ZMod 2 := (c n : ZMod 2)

lemma e_rec (n : ℕ) (h2 : 2 ≤ n) : e n = ((n-1 : ℕ) : ZMod 2) * e (n-1) +
    ∑ j ∈ Finset.Icc 2 (n - 1), ((j:ZMod 2) + 1) * e j * (((n - j : ℕ) : ZMod 2) * e (n - j)) := by
  unfold e
  conv_lhs => rw [c_rec n h2]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
  have h3 : (3 : ZMod 2) = 1 := by decide
  have hq : ∀ x : ZMod 2, 1 * x ^ 2 - 1 = x + 1 := by decide
  simp only [h3, hq, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have := hq (j : ZMod 2)
  rw [one_mul] at this
  try rw [this]

lemma two0 : (2 : ZMod 2) = 0 := by decide

lemma e_even (i : ℕ) : e (2 * i + 2) = e (2 * i + 1) := by
  rw [e_rec _ (by omega)]
  have h1 : 2 * i + 2 - 1 = 2 * i + 1 := by omega
  rw [Finset.sum_eq_zero, add_zero, h1]
  · simp [two0]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hz : ((j:ZMod 2) + 1) * ((2 * i + 2 - j : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have : ∀ x y : ZMod 2, (x + 1) * (2 * y + 2 - x) = 0 := by decide
      exact this _ _
    linear_combination (e j * e (2 * i + 2 - j)) * hz

lemma sum_evens (f : ℕ → ZMod 2) (hf : ∀ i, f (2 * i + 1) = 0) (m : ℕ) :
    ∑ j ∈ Finset.Icc 2 (2 * m), f j = ∑ i ∈ Finset.range m, f (2 * i + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [this, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
        Finset.sum_range_succ, hf, add_zero]

noncomputable def d (m : ℕ) : ZMod 2 := e (2 * m + 1)

lemma d_rec (m : ℕ) (hm : 1 ≤ m) : d m = ∑ i ∈ Finset.range m, d i * d (m - 1 - i) := by
  unfold d
  rw [e_rec _ (by omega)]
  have h1 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [h1]
  have h0 : ((2 * m : ℕ) : ZMod 2) = 0 := by push_cast; simp [two0]
  rw [h0, zero_mul, zero_add, sum_evens]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have h2 : 2 * m + 1 - (2 * i + 2) = 2 * (m - 1 - i) + 1 := by omega
    rw [h2, e_even]
    push_cast
    simp [two0]
  · intro i
    have : ((2 * i + 1 : ℕ) : ZMod 2) + 1 = 0 := by
      push_cast
      have : ∀ y : ZMod 2, 2 * y + 1 + 1 = 0 := by decide
      exact this _
    rw [this]; simp

lemma d_even (t : ℕ) (ht : 1 ≤ t) : d (2 * t) = 0 := by
  rw [d_rec _ (by omega)]
  refine Finset.sum_involution (fun i _ => 2 * t - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    have : 2 * t - 1 - (2 * t - 1 - i) = i := by omega
    simp only [this]
    rw [mul_comm (d (2 * t - 1 - i))]
    exact CharTwo.add_self_eq_zero _
  · intro i hi _
    rw [Finset.mem_range] at hi
    omega
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega

lemma d_odd (t : ℕ) : d (2 * t + 1) = d t := by
  rw [d_rec _ (by omega)]
  have hmem : t ∈ Finset.range (2 * t + 1) := by rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have h1 : 2 * t + 1 - 1 - t = t := by omega
  have hz : ∑ i ∈ (Finset.range (2 * t + 1)).erase t, d i * d (2 * t + 1 - 1 - i) = 0 := by
    refine Finset.sum_involution (fun i _ => 2 * t - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi
      have a1 : 2 * t + 1 - 1 - (2 * t - i) = i := by omega
      have a2 : 2 * t + 1 - 1 - i = 2 * t - i := by omega
      simp only [a1, a2]
      rw [mul_comm (d (2 * t - i))]
      exact CharTwo.add_self_eq_zero _
    · intro i hi _
      rw [Finset.mem_erase, Finset.mem_range] at hi
      omega
    · intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi ⊢
      omega
    · intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi
      omega
  rw [hz, add_zero, h1]
  have : ∀ x : ZMod 2, x * x = x := by decide
  exact this _

lemma d_iff (m : ℕ) : d m = 1 ↔ ∃ k : ℕ, m + 1 = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos t with h | h
      · subst h
        constructor
        · intro _; exact ⟨0, rfl⟩
        · intro _; simp [d, e, c_one]
      · rw [d_even t h]
        constructor
        · intro h'; exact absurd h' (by decide)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k => rw [pow_succ] at hk; omega
    · rw [d_odd, ih t (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩

end BdrSol

open BdrSol in
public theorem solution : type_of% @_root_.OeisA397348.a_odd_iff := by
  intro n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [a_0]
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; simp
  have hnum : (a n).num = (n : ℤ) * c n := by
    have : a n = (((n : ℤ) * c n : ℤ) : ℚ) := by
      rw [hc n h]; push_cast; ring
    rw [this, Rat.num_intCast]
  have hpar : (a n).num % 2 = 1 ↔ (((a n).num : ℤ) : ZMod 2) = 1 := by
    rw [← Int.odd_iff, ZMod.intCast_eq_one_iff_odd]
  rw [hpar, hnum]
  push_cast
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have h0 : ((2 * t : ℕ) : ZMod 2) = 0 := by push_cast; simp [two0]
    rw [h0, zero_mul]
    constructor
    · intro h'; exact absurd h' (by decide)
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k => rw [pow_succ] at hk; omega
  · have h1 : ((2 * t + 1 : ℕ) : ZMod 2) = 1 := by push_cast; simp [two0]
    rw [h1, one_mul]
    change d t = 1 ↔ _
    rw [d_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [pow_succ]; omega⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
