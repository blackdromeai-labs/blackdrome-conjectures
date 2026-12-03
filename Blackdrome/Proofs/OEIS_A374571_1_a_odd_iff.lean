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
import Blackdrome.Statements.OEIS_A374571_1

namespace BdrA374571

open OeisA374571

lemma len_iter (n : ℕ) : ((step^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma iter_succ (n : ℕ) : (step^[n+1]) [1] = (step^[n]) [1] ++
    [if (n+1) % 2 = 0 then ((step^[n]) [1]).getD ((n+1) / 2) 0
     else -∑ i ∈ Finset.range (n / 2 + 1),
        ((step^[n]) [1]).getD i 0 * ((step^[n]) [1]).getD (n / 2 - i) 0] := by
  rw [Function.iterate_succ_apply']
  simp only [step, len_iter]
  rfl

lemma getD_iter (n : ℕ) : ∀ i ≤ n, ((step^[n]) [1]).getD i 0 = a i := by
  induction n with
  | zero => intro i hi; interval_cases i; rfl
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n+1) with h | h
    · rw [iter_succ, List.getD_append _ _ _ _ (by rw [len_iter]; exact h)]
      exact ih i (by omega)
    · have : i = n + 1 := by omega
      subst this; rfl

lemma a_succ (n : ℕ) : a (n+1) =
    if (n+1) % 2 = 0 then a ((n+1) / 2)
    else -∑ i ∈ Finset.range (n / 2 + 1), a i * a (n / 2 - i) := by
  have h1 : a (n+1) = ((step^[n+1]) [1]).getD (n+1) 0 := rfl
  rw [h1, iter_succ, List.getD_append_right _ _ _ _ (by rw [len_iter])]
  simp only [len_iter, Nat.sub_self, List.getD_cons_zero]
  split_ifs with h
  · exact getD_iter n _ (by omega)
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [getD_iter n i (by omega), getD_iter n _ (by omega)]

lemma a_even (m : ℕ) : a (2 * m) = a m := by
  rcases m with _ | m
  · rfl
  · have := a_succ (2 * m + 1)
    rw [show 2 * (m+1) = 2 * m + 1 + 1 by ring, this, if_pos (by omega)]
    congr 1; omega

lemma a_odd (h : ℕ) : a (2 * h + 1) = -∑ i ∈ Finset.range (h + 1), a i * a (h - i) := by
  rw [a_succ, if_neg (by omega)]
  have : 2 * h / 2 = h := by omega
  rw [this]

open Finset

lemma sum_odd (f : ℕ → ℤ) (k : ℕ) : ∑ i ∈ range (2*k+1+1), f i * f (2*k+1-i)
    = 2 * ∑ i ∈ range (k+1), f i * f (2*k+1-i) := by
  have h2 : ∑ x ∈ range (k+1), f (k+1+x) * f (2*k+1-(k+1+x))
      = ∑ i ∈ range (k+1), f i * f (2*k+1-i) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [show k + 1 + (k + 1 - 1 - j) = 2*k+1-j by omega, show 2*k+1-(2*k+1-j) = j by omega,
      mul_comm]
  rw [show 2*k+1+1 = (k+1)+(k+1) by ring, Finset.sum_range_add, h2]
  ring

lemma sum_even (f : ℕ → ℤ) (k : ℕ) : ∑ i ∈ range (2*k+1), f i * f (2*k-i)
    = 2 * ∑ i ∈ range k, f i * f (2*k-i) + f k * f k := by
  have h2 : ∑ x ∈ range k, f (k+(x+1)) * f (2*k-(k+(x+1)))
      = ∑ i ∈ range k, f i * f (2*k-i) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [show k + (k - 1 - j + 1) = 2*k-j by omega, show 2*k-(2*k-j) = j by omega, mul_comm]
  rw [show 2*k+1 = k+(k+1) by ring, Finset.sum_range_add, Finset.sum_range_succ', h2]
  simp only [add_zero, show 2*k-k = k by omega]
  ring

def F (n : ℕ) : Prop := ∀ i, ¬ (n.testBit i = true ∧ n.testBit (i+1) = true)

lemma F_iff (n : ℕ) : n &&& (n >>> 1) = 0 ↔ F n := by
  constructor
  · intro h i ⟨h1, h2⟩
    have := congrArg (fun m => m.testBit i) h
    simp [Nat.testBit_shiftRight, h1, h2, add_comm] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.zero_testBit]
    have := h i
    rw [add_comm 1 i]
    cases h1 : n.testBit i <;> cases h2 : n.testBit (i+1) <;> simp_all

lemma F_step (n : ℕ) : F n ↔ ¬ (n % 2 = 1 ∧ (n/2) % 2 = 1) ∧ F (n/2) := by
  unfold F
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h 0
      simpa [Nat.testBit_zero, Nat.testBit_succ] using this
    · have := h (i+1)
      simpa [Nat.testBit_succ] using this
  · rintro ⟨h0, h⟩ i
    rcases i with _ | i
    · simpa [Nat.testBit_zero, Nat.testBit_succ] using h0
    · simpa [Nat.testBit_succ] using h i

lemma main (n : ℕ) : a n % 2 = 1 ↔ F n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc : n = 0 ∨ (0 < n / 2 ∧ n = 2 * (n / 2)) ∨ n = 4 * (n / 4) + 1 ∨
      n = 4 * (n / 4) + 3 := by omega
  rcases hc with h | ⟨hm, h⟩ | h | h
  · subst h
    have : a 0 = 1 := rfl
    simp [this, F]
  · rw [h, a_even, F_step, ih _ (by omega)]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, h⟩
    have e1 : a (4 * k + 1) = -(2 * ∑ i ∈ range k, a i * a (2*k-i) + a k * a k) := by
      rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, a_odd, sum_even]
    have e2 : F (4 * k + 1) ↔ F k := by
      rw [F_step, show (4 * k + 1) / 2 = 2 * k by omega, F_step (2 * k),
        show 2 * k / 2 = k by omega]
      simp [Nat.mul_mod_right]
    rw [e1, e2, ← ih k (by omega), ← Int.odd_iff, ← Int.odd_iff]
    simp [parity_simps, Int.odd_mul]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, h⟩
    have e1 : a (4 * k + 3) = -(2 * ∑ i ∈ range (k+1), a i * a (2*k+1-i)) := by
      rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, a_odd, sum_odd]
    have e2 : ¬ F (4 * k + 3) := by
      rw [F_step, show (4 * k + 3) / 2 = 2 * k + 1 by omega]
      omega
    rw [e1]
    simp only [e2, iff_false]
    omega

end BdrA374571

theorem solution : type_of% @_root_.OeisA374571.a_odd_iff := by
  intro n _
  rw [BdrA374571.F_iff]
  exact BdrA374571.main n
