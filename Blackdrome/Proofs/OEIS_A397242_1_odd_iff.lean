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
import Blackdrome.Statements.OEIS_A397242_1

namespace BdrSol
open OeisA397242

lemma aList_succ (N : ℕ) : aList (N+2) = aList (N+1) ++
    [((N + 2 : ℕ) : ℚ) * (aList (N+1))[N + 1]! +
      ((N + 2 : ℕ) : ℚ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℚ) * ((k : ℚ) + 2) / ((k : ℚ) + 1)) *
        (aList (N+1))[k + 1]! * (aList (N+1))[N - k + 1]!] := by
  rw [aList, aList, show N + 2 - 1 = N + 1 by omega, show N + 1 - 1 = N by omega,
    List.range_succ, List.foldl_append]
  rfl

lemma aList_length (N : ℕ) : (aList (N+1)).length = N + 2 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [aList_succ, List.length_append, ih]; simp

lemma aList_stable (N n : ℕ) (h : n ≤ N + 1) : (aList (N+2))[n]! = (aList (N+1))[n]! := by
  have hl := aList_length N
  rw [aList_succ]
  rw [getElem!_pos (aList (N+1)) n (by omega), getElem!_pos _ n (by simp; omega)]
  rw [List.getElem_append_left]

noncomputable def A (n : ℕ) : ℚ := (aList n)[n]!

lemma aList_eq_A (N n : ℕ) (h : n ≤ N) : (aList N)[n]! = A n := by
  induction N with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; rfl
    · cases N with
      | zero => obtain rfl : n = 0 := by omega
                rfl
      | succ N => rw [aList_stable N n (by omega)]; exact ih (by omega)

lemma A_succ (i : ℕ) : A (i+2) = ((i + 2 : ℕ) : ℚ) * A (i + 1) +
      ((i + 2 : ℕ) : ℚ) * ∑ k ∈ Finset.Icc 1 i, ((k : ℚ) * ((k : ℚ) + 2) / ((k : ℚ) + 1)) *
        A (k + 1) * A (i - k + 1) := by
  have hl := aList_length i
  have e : A (i+2) = (aList (i+2))[(aList (i+1)).length]! := by rw [hl]; rfl
  rw [e, aList_succ, getElem!_pos _ _ (by simp), List.getElem_append_right (by simp)]
  simp only [Nat.sub_self, List.getElem_cons_zero]
  rw [aList_eq_A _ _ le_rfl]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [aList_eq_A _ _ (by omega), aList_eq_A _ _ (by omega)]

lemma A_zero : A 0 = 1 := rfl
lemma A_one : A 1 = 1 := rfl

def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (i+2) => ((i + 1 : ℕ) : ℤ) * b (i+1) +
      ∑ k : Fin i, (((k + 1) * (k + 3) * (i - k) : ℕ) : ℤ) * b (k + 2) * b (i - k)
decreasing_by all_goals (try have := k.isLt); omega

lemma b_succ (i : ℕ) : b (i+2) = ((i + 1 : ℕ) : ℤ) * b (i+1) +
      ∑ k ∈ Finset.range i, (((k + 1) * (k + 3) * (i - k) : ℕ) : ℤ) * b (k + 2) * b (i - k) := by
  rw [b, Fin.sum_univ_eq_sum_range (fun k => (((k + 1) * (k + 3) * (i - k) : ℕ) : ℤ) * b (k + 2) * b (i - k))]

lemma A_eq (n : ℕ) : A (n+1) = ((n + 1 : ℕ) : ℚ) * (b (n+1) : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [A_one, b]
    | i + 1, ih =>
      rw [A_succ, b_succ, ih i (by omega)]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [show i + 1 - 1 = i by omega]
      push_cast
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show 1 + k + 1 = k + 1 + 1 by omega, ih (k+1) (by omega),
          show i - (1 + k) + 1 = (i - k - 1) + 1 by omega, ih (i - k - 1) (by omega),
          show i - k - 1 + 1 = i - k by omega]
        push_cast [Nat.cast_sub hk.le]
        field_simp
        ring

lemma a_eq (n : ℕ) : a (n+1) = ((n + 1 : ℕ) : ℤ) * b (n+1) := by
  have h : (aList (n+1))[n+1]! = (((n + 1 : ℕ) : ℤ) * b (n+1) : ℤ) := by
    rw [aList_eq_A _ _ le_rfl, A_eq]; push_cast; ring
  unfold a
  rw [h, Rat.num_intCast]

lemma two_zmod : ∀ x : ZMod 2, x + x = 0 := by decide
lemma sq_zmod : ∀ x : ZMod 2, x * x = x := by decide

lemma split_sum (f : ℕ → ZMod 2) (m : ℕ) : ∑ k ∈ Finset.range (2*m+1), f k =
    ∑ t ∈ Finset.range (m+1), f (2*t) + ∑ t ∈ Finset.range m, f (2*t+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun t => f (2*t)) (m+1), Finset.sum_range_succ (fun t => f (2*t+1)) m]
    rw [show 2*m+1+1 = 2*(m+1) by ring]
    abel

lemma b_even (j : ℕ) : ((b (2*j+2) : ℤ) : ZMod 2) = ((b (2*j+1) : ℤ) : ZMod 2) := by
  rw [b_succ]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  rw [Finset.sum_eq_zero, add_zero]
  · rw [(ZMod.natCast_eq_one_iff_odd).2 ⟨j, by ring⟩, one_mul]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [(ZMod.natCast_eq_zero_iff_even).2, zero_mul, zero_mul]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (Nat.even_mul.2 (Or.inr ⟨j - t, by omega⟩))
    · exact (Nat.even_mul.2 (Or.inl (Nat.even_mul.2 (Or.inl ⟨t+1, by omega⟩))))

lemma b_odd (m : ℕ) : ((b (2*m+3) : ℤ) : ZMod 2) = ∑ t ∈ Finset.range (m+1),
    ((b (2*t+1) : ℤ) : ZMod 2) * ((b (2*(m-t)+1) : ℤ) : ZMod 2) := by
  rw [show 2*m+3 = (2*m+1)+2 by ring, b_succ]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  rw [(ZMod.natCast_eq_zero_iff_even).2 ⟨m+1, by ring⟩, zero_mul, zero_add, split_sum]
  rw [Finset.sum_eq_zero (s := Finset.range m), add_zero]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [(ZMod.natCast_eq_one_iff_odd).2, one_mul, b_even, show 2*m+1-2*t = 2*(m-t)+1 by omega]
    refine Nat.odd_mul.2 ⟨Nat.odd_mul.2 ⟨⟨t, by ring⟩, ⟨t+1, by ring⟩⟩, ⟨m-t, by omega⟩⟩
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [(ZMod.natCast_eq_zero_iff_even).2, zero_mul, zero_mul]
    exact Nat.even_mul.2 (Or.inl (Nat.even_mul.2 (Or.inl ⟨t+1, by ring⟩)))

lemma cat_sum (c : ℕ → ZMod 2) (m : ℕ) :
    ∑ t ∈ Finset.range (m+1), c t * c (m - t) = if Even m then c (m/2) else 0 := by
  split_ifs with hm
  · obtain ⟨r, rfl⟩ := hm
    have hr : r ∈ Finset.range (r + r + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hr, show (r + r) / 2 = r by omega, show r + r - r = r by omega,
      sq_zmod]
    rw [Finset.sum_involution (fun t _ => r + r - t), add_zero]
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      rw [show r + r - (r + r - t) = t by omega, mul_comm (c (r+r-t)), two_zmod]
    · intro t ht _
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      omega
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht ⊢
      omega
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      omega
  · apply Finset.sum_involution (fun t _ => m - t)
    · intro t ht
      simp only [Finset.mem_range] at ht
      rw [show m - (m - t) = t by omega, mul_comm (c (m-t)), two_zmod]
    · intro t ht _
      simp only [Finset.mem_range] at ht
      rcases Nat.even_or_odd m with h | ⟨r, hr⟩
      · exact absurd h hm
      · omega
    · intro t ht
      simp only [Finset.mem_range] at ht ⊢
      omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      omega

lemma pow2_double (r : ℕ) : (∃ k, 2 * r + 2 = 2 ^ k) ↔ (∃ k, r + 1 = 2 ^ k) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [pow_succ]; omega⟩

lemma pow2_odd (r : ℕ) : ¬ ∃ k, 2 * r + 3 = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk
  | succ k => rw [pow_succ] at hk; omega

lemma c_char (m : ℕ) : ((b (2*m+1) : ℤ) : ZMod 2) = 1 ↔ ∃ k, m + 1 = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp [b]⟩
    | m + 1, ih =>
      rw [show 2*(m+1)+1 = 2*m+3 by ring, b_odd,
        cat_sum (fun t => ((b (2*t+1) : ℤ) : ZMod 2)) m]
      split_ifs with hm
      · obtain ⟨r, rfl⟩ := hm
        rw [show (r + r) / 2 = r by omega, ih r (by omega), show r + r + 1 + 1 = 2 * r + 2 by ring,
          pow2_double]
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 hm
        rw [show 2 * r + 1 + 1 + 1 = 2 * r + 3 by ring]
        simp only [zero_ne_one, false_iff]
        exact pow2_odd r

end BdrSol

theorem solution : type_of% @_root_.OeisA397242.odd_iff := by
  intro n
  rcases n with _ | n
  · rw [OeisA397242.a_0]; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => odd_one⟩
  rw [BdrSol.a_eq, Int.odd_mul, Int.odd_coe_nat]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rw [show r + r + 1 = 2 * r + 1 by ring, ← ZMod.intCast_eq_one_iff_odd, BdrSol.c_char,
      show 2 * r + 1 + 1 = 2 * r + 2 by ring, BdrSol.pow2_double]
    exact ⟨fun h => h.2, fun h => ⟨⟨r, rfl⟩, h⟩⟩
  · subst hr
    rw [show 2 * r + 1 + 1 + 1 = 2 * r + 3 by ring]
    simp only [BdrSol.pow2_odd, iff_false, not_and]
    intro h
    exact absurd h (by rw [Nat.not_odd_iff_even]; exact ⟨r+1, by ring⟩)
