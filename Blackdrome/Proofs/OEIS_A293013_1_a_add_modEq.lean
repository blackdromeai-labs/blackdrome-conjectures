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
import Blackdrome.Statements.OEIS_A293013_1

namespace OeisA293013Sol

open Finset OeisA293013

def T (n m : ℕ) : ℕ := n.choose m * (n * (n - m)).ascFactorial m

lemma T_periodic (n m k : ℕ) : (T (n + k) m : ZMod k) = T n m := by
  set C : ℕ → ℕ := fun x => (x * (x - m)).ascFactorial m / m.factorial with hCdef
  have hB : ∀ x, (x * (x - m)).ascFactorial m = m.factorial * C x := fun x =>
    (Nat.mul_div_cancel' (Nat.factorial_dvd_ascFactorial _ _)).symm
  have hA : (((n + k).descFactorial m : ℕ) : ZMod k) = (n.descFactorial m : ℕ) := by
    rw [← descPochhammer_eval_eq_descFactorial, ← descPochhammer_eval_eq_descFactorial]
    push_cast
    simp
  have hBper : ((n.choose m * ((n + k) * (n + k - m)).ascFactorial m : ℕ) : ZMod k)
      = ((n.choose m * (n * (n - m)).ascFactorial m : ℕ) : ZMod k) := by
    by_cases hnm : m ≤ n
    · push_cast
      congr 1
      rw [← ascPochhammer_nat_eq_ascFactorial, ← ascPochhammer_nat_eq_ascFactorial,
        ascPochhammer_eval_cast, ascPochhammer_eval_cast]
      congr 1
      have : n + k - m = (n - m) + k := by omega
      rw [this]
      push_cast
      simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < m)]
  calc (T (n + k) m : ZMod k)
      = (((n + k).choose m * (m.factorial * C (n + k)) : ℕ) : ZMod k) := by
        rw [T, hB]
    _ = (((n + k).descFactorial m * C (n + k) : ℕ) : ZMod k) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    _ = ((n.descFactorial m : ℕ) : ZMod k) * (C (n + k) : ZMod k) := by
        push_cast [hA]; rw [← hA]
    _ = ((n.choose m * (m.factorial * C (n + k)) : ℕ) : ZMod k) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    _ = ((n.choose m * ((n + k) * (n + k - m)).ascFactorial m : ℕ) : ZMod k) := by
        rw [← hB]
    _ = T n m := hBper

lemma T_big (n m k : ℕ) (h : k ≤ m) (hk : 1 ≤ k) : (T n m : ZMod k) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Dvd.dvd.mul_left ((Nat.dvd_factorial (by omega) h).trans
    (Nat.factorial_dvd_ascFactorial _ _)) _

lemma term_eq (n j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    (n.factorial / j.factorial) * ((n - 1) * (j + 1)).choose (j * n - 1) = T n (n - j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
  have e0 : i + 1 + m - m = i + 1 := by omega
  have e1 : i + 1 + m - (i + 1) = m := by omega
  have e2 : i + 1 + m - m = i + 1 := by omega
  have e3 : (i + 1 + m - 1) * (i + 1 + 1) = (i * i + 2 * i + i * m + m) + m := by
    rw [show i + 1 + m - 1 = i + m by omega]; ring
  have e4 : (i + 1) * (i + 1 + m) - 1 = i * i + 2 * i + i * m + m := by
    rw [show (i + 1) * (i + 1 + m) = (i * i + 2 * i + i * m + m) + 1 by ring]; simp
  have e5 : (i + 1 + m) * (i + 1) = (i * i + 2 * i + i * m + m) + 1 := by ring
  have hd : (i + 1 + m).factorial / (i + 1).factorial = m.factorial * (i + 1 + m).choose m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_div (by omega), e0]
  rw [T, e1, e2, e3, e4, e5, hd, Nat.ascFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
  ring

lemma a_eq (n : ℕ) : a n = ∑ m ∈ range (n + 1), T n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, T]
  · rw [a, if_neg (by omega), sum_range_succ]
    have hT : T n n = 0 := by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      simp [T, Nat.zero_ascFactorial]
    rw [hT, add_zero]
    refine Finset.sum_nbij' (fun j => n - j) (fun m => n - m) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj; simp; omega
    · intro m hm; simp only [mem_range] at hm; simp; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro m hm; simp only [mem_range] at hm; omega
    · intro j hj
      simp only [mem_Icc] at hj
      exact term_eq n j hj.1 hj.2

lemma a_cast (n k : ℕ) (hk : 1 ≤ k) : (a n : ZMod k) = ∑ m ∈ range k, (T n m : ZMod k) := by
  rw [a_eq]
  have hsub : ∑ m ∈ range (n + 1), T n m = ∑ m ∈ range (k + n), T n m := by
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x _ hx
      simp at hx
      simp [T, Nat.choose_eq_zero_of_lt (by omega : n < x)]
  rw [hsub]
  push_cast
  rw [sum_range_add]
  have : ∑ x ∈ range n, (T n (k + x) : ZMod k) = 0 :=
    Finset.sum_eq_zero (fun x _ => T_big n (k + x) k (by omega) hk)
  rw [this, add_zero]

end OeisA293013Sol

open OeisA293013Sol in
theorem solution : type_of% @_root_.OeisA293013.a_add_modEq := by
  intro n k hk
  rw [← ZMod.natCast_eq_natCast_iff, a_cast _ _ (by omega), a_cast _ _ (by omega)]
  exact Finset.sum_congr rfl (fun m _ => T_periodic n m k)
