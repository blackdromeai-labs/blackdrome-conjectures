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
import Blackdrome.Statements.OEIS_A397345_1

open OeisA397345

namespace BdrA397345

def c : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 5 * ((n : ℤ) + 1) * c (n + 1) +
      ∑ j ∈ (Finset.Icc 2 (n + 1)).attach,
        (5 * (j.1 : ℤ) ^ 2 - 1) * c j.1 * (((n + 2 - j.1 : ℕ) : ℤ) * c (n + 2 - j.1))
  termination_by n => n
  decreasing_by
  · omega
  · have := Finset.mem_Icc.mp j.2; omega
  · have := Finset.mem_Icc.mp j.2; omega

lemma c_one : c 1 = 1 := by rw [c]

lemma c_rec (n : ℕ) : c (n + 2) = 5 * ((n : ℤ) + 1) * c (n + 1) +
    ∑ j ∈ Finset.Icc 2 (n + 1),
      (5 * (j : ℤ) ^ 2 - 1) * c j * (((n + 2 - j : ℕ) : ℤ) * c (n + 2 - j)) := by
  rw [c]
  congr 1
  exact Finset.sum_attach (Finset.Icc 2 (n + 1))
    (fun j => (5 * (j : ℤ) ^ 2 - 1) * c j * (((n + 2 - j : ℕ) : ℤ) * c (n + 2 - j)))

lemma step_length (L : List ℚ) : (step L).length = L.length + 1 := by
  simp [step]

lemma iter_length (m : ℕ) : ((step^[m]) [1, 1]).length = m + 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', step_length, ih]

lemma step_getD_lt (L : List ℚ) (i : ℕ) (h : i < L.length) :
    (step L).getD i 0 = L.getD i 0 := by
  unfold step
  exact List.getD_append _ _ _ _ h

lemma iter_getD (m i : ℕ) (h : i < m + 2) : ((step^[m]) [1, 1]).getD i 0 = a i := by
  induction m with
  | zero =>
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · unfold a; simp
    · unfold a; simp
  | succ m ih =>
    by_cases h' : i < m + 2
    · rw [Function.iterate_succ_apply', step_getD_lt _ _ (by rw [iter_length]; exact h'), ih h']
    · have : i = m + 2 := by omega
      subst this
      unfold a
      rw [show m + 2 - 1 = m + 1 by omega]

lemma step_getD_last (L : List ℚ) :
    (step L).getD L.length 0 = 5 * (L.length : ℚ) * L.getD (L.length - 1) 0 +
      (L.length : ℚ) * ∑ j ∈ Finset.Icc 2 (L.length - 1),
        (((5 * j ^ 2 - 1 : ℚ)) / j) * L.getD j 0 * L.getD (L.length - j) 0 := by
  unfold step
  simp only []
  rw [List.getD_append_right _ _ _ _ (le_refl _)]
  simp

lemma a_rec (n : ℕ) : a (n + 2) = 5 * ((n + 2 : ℕ) : ℚ) * a (n + 1) +
    ((n + 2 : ℕ) : ℚ) * ∑ j ∈ Finset.Icc 2 (n + 1),
      (((5 * j ^ 2 - 1 : ℚ)) / j) * a j * a (n + 2 - j) := by
  have hl := iter_length n
  have h1 : a (n + 2) = (step ((step^[n]) [1, 1])).getD ((step^[n]) [1, 1]).length 0 := by
    rw [hl]
    unfold a
    rw [show n + 2 - 1 = n + 1 by omega, Function.iterate_succ_apply']
  rw [h1, step_getD_last, hl, show n + 2 - 1 = n + 1 by omega, iter_getD n (n + 1) (by omega)]
  congr 2
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have := Finset.mem_Icc.mp hj
  rw [iter_getD n j (by omega), iter_getD n (n + 2 - j) (by omega)]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (((n : ℤ) * c n : ℤ) : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ =>
      rw [c_one]
      have : a 1 = 1 := by decide +kernel
      simp [this]
    | m + 2, _ =>
      rw [a_rec, c_rec, ih (m + 1) (by omega) (by omega)]
      have hs : ∑ j ∈ Finset.Icc 2 (m + 1),
            (((5 * j ^ 2 - 1 : ℚ)) / j) * a j * a (m + 2 - j)
          = ((∑ j ∈ Finset.Icc 2 (m + 1),
            (5 * (j : ℤ) ^ 2 - 1) * c j * (((m + 2 - j : ℕ) : ℤ) * c (m + 2 - j)) : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have := Finset.mem_Icc.mp hj
        rw [ih j (by omega) (by omega), ih (m + 2 - j) (by omega) (by omega)]
        have hj0 : (j : ℚ) ≠ 0 := by
          have : j ≠ 0 := by omega
          exact_mod_cast this
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_one]
        field_simp
      rw [hs]
      generalize (∑ j ∈ Finset.Icc 2 (m + 1),
        (5 * (j : ℤ) ^ 2 - 1) * c j * (((m + 2 - j : ℕ) : ℤ) * c (m + 2 - j)) : ℤ) = S
      push_cast
      ring

lemma two_zero : (2 : ZMod 2) = 0 := by decide

lemma even_case (m : ℕ) : (c (2 * m + 2) : ZMod 2) = (c (2 * m + 1) : ZMod 2) := by
  rw [c_rec]
  rw [Int.cast_add, Int.cast_sum]
  rw [Finset.sum_eq_zero]
  · push_cast
    have h5 : (5 : ZMod 2) = 1 := by decide
    simp [h5, two_zero]
  · intro j hj
    have := Finset.mem_Icc.mp hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have : 2 * m + 2 - 2 * i = 2 * (m + 1 - i) := by omega
      rw [this]
      push_cast
      simp [two_zero]
    · have h4 : (5 * (((2 * i + 1 : ℕ)) : ℤ) ^ 2 - 1) = 2 * (10 * (i:ℤ)^2 + 10 * i + 2) := by
        push_cast; ring
      rw [h4]
      push_cast
      simp [two_zero]

lemma split_sum (f : ℕ → ZMod 2) (hf : ∀ i, f (2 * i + 1) = 0) (m : ℕ) :
    ∑ j ∈ Finset.Icc 2 (2 * m + 2), f j = ∑ i ∈ Finset.range (m + 1), f (2 * i + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), show 2 * m + 3 = (2 * m + 2) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (m + 1),
      show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, hf, add_zero]

def d (m : ℕ) : ZMod 2 := (c (2 * m + 1) : ZMod 2)

lemma d_conv (m : ℕ) : d (m + 1) = ∑ i ∈ Finset.range (m + 1), d i * d (m - i) := by
  unfold d
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, c_rec, Int.cast_add, Int.cast_sum]
  have h0 : ((5 * (((2 * m + 1 : ℕ) : ℤ) + 1) * c (2 * m + 1 + 1) : ℤ) : ZMod 2) = 0 := by
    have : (5 * (((2 * m + 1 : ℕ) : ℤ) + 1) * c (2 * m + 1 + 1))
        = 2 * (5 * ((m:ℤ) + 1) * c (2 * m + 1 + 1)) := by push_cast; ring
    rw [this, Int.cast_mul]
    simp [two_zero]
  rw [h0, zero_add, show 2 * m + 1 + 1 = 2 * m + 2 by omega, split_sum]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    have h1 : 2 * m + 1 + 2 - (2 * i + 2) = 2 * (m - i) + 1 := by omega
    have h2 : (5 * (((2 * i + 2 : ℕ)) : ℤ) ^ 2 - 1) = 2 * (10 * (i:ℤ)^2 + 20 * i + 9) + 1 := by
      push_cast; ring
    rw [h1, h2]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, two_zero, zero_mul, zero_add,
      one_mul, even_case]
  · intro i
    have h4 : (5 * (((2 * i + 1 : ℕ)) : ℤ) ^ 2 - 1) = 2 * (10 * (i:ℤ)^2 + 10 * i + 2) := by
      push_cast; ring
    rw [h4]
    simp [two_zero]

lemma d_odd (k : ℕ) : d (2 * k + 1) = d k := by
  rw [d_conv]
  have hk : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ hk]
  have h0 : ∑ i ∈ (Finset.range (2 * k + 1)).erase k, d i * d (2 * k - i) = 0 := by
    refine Finset.sum_involution (fun i _ => 2 * k - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      rw [show 2 * k - (2 * k - i) = i by omega, mul_comm (d (2 * k - i))]
      exact CharTwo.add_self_eq_zero _
    · intro i hi _
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      have := Finset.ne_of_mem_erase hi
      omega
    · intro i hi
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      have := Finset.ne_of_mem_erase hi
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · intro i hi
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      omega
  rw [h0, zero_add, show 2 * k - k = k by omega]
  have : ∀ x : ZMod 2, x * x = x := by decide
  exact this _

lemma d_even (k : ℕ) : d (2 * k + 2) = 0 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, d_conv]
  refine Finset.sum_involution (fun i _ => 2 * k + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2 * k + 1 - (2 * k + 1 - i) = i by omega, mul_comm (d (2 * k + 1 - i))]
    exact CharTwo.add_self_eq_zero _
  · intro i hi _
    omega
  · intro i hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have := Finset.mem_range.mp hi
    omega

lemma not_pow (k j : ℕ) : 2 * k + 3 ≠ 2 ^ j := by
  intro h
  cases j with
  | zero => simp at h
  | succ j => rw [pow_succ] at h; omega

lemma pow_half (k : ℕ) : (∃ j, 2 * k + 2 = 2 ^ j) ↔ ∃ j, k + 1 = 2 ^ j := by
  constructor
  · rintro ⟨j, h⟩
    cases j with
    | zero => simp at h
    | succ j => exact ⟨j, by rw [pow_succ] at h; omega⟩
  · rintro ⟨j, h⟩
    exact ⟨j + 1, by rw [pow_succ]; omega⟩

lemma d_iff (m : ℕ) : d m = 1 ↔ ∃ j, m + 1 = 2 ^ j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · cases k with
      | zero =>
        refine ⟨fun _ => ⟨0, rfl⟩, fun _ => ?_⟩
        simp [d, c_one]
      | succ k =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, d_even]
        refine ⟨fun h => absurd h (by decide), fun ⟨j, h⟩ => ?_⟩
        exact absurd h (not_pow k j)
    · rw [d_odd, ih k (by omega), show 2 * k + 1 + 1 = 2 * k + 2 by omega, pow_half]

lemma int_odd_iff (z : ℤ) : z % 2 = 1 ↔ (z : ZMod 2) = 1 := by
  rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff']
  norm_num

theorem main (n : ℕ) : (a n).num % 2 = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : a 0 = 1 := by decide +kernel
    rw [this]
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp⟩
  rw [a_eq n hn, Rat.num_intCast, int_odd_iff]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    constructor
    · intro h
      push_cast at h
      simp [two_zero] at h
    · rintro ⟨j, h⟩
      exact absurd (show 2 * m + 3 = 2 ^ j by omega) (not_pow m j)
  · have : (((((2 * k + 1 : ℕ)) : ℤ) * c (2 * k + 1) : ℤ) : ZMod 2) = d k := by
      unfold d
      push_cast
      simp [two_zero]
    rw [this, d_iff, show 2 * k + 1 + 1 = 2 * k + 2 by omega, pow_half]

end BdrA397345

theorem solution : type_of% @_root_.OeisA397345.a_odd_iff := BdrA397345.main
