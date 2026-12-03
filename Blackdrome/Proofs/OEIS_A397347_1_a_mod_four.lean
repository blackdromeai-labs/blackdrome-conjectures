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
import Blackdrome.Statements.OEIS_A397347_1

namespace OeisA397347Sol

open OeisA397347

def L (m : ℕ) : List (ℕ × ℕ) := step^[m] [(1, 1)]

lemma L_succ (m : ℕ) : L (m + 1) = step (L m) := by
  unfold L
  rw [Function.iterate_succ_apply']

lemma L_len (m : ℕ) : (L m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L_succ]; simp [step, ih]

lemma L_stable (i m : ℕ) (h : i ≤ m) : (L m).getD i (0, 0) = (L i).getD i (0, 0) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [L_succ, ← ih]
    unfold step
    rw [List.getD_append]
    rw [L_len]; omega

def e (i : ℕ) : ℕ × ℕ := (L i).getD i (0, 0)

lemma e_succ (m : ℕ) : e (m + 1) =
    ((2 * (m + 2) ^ 2 - 1) * ∑ i ∈ Finset.range (m + 1), (e i).1 * (e (m - i)).2,
     2 * (m + 2) * ∑ i ∈ Finset.range (m + 1), (e i).1 * (e (m - i)).2) := by
  have hS : ∑ k ∈ Finset.Icc 1 ((L m).length + 1 - 1),
      ((L m).getD (k - 1) (0, 0)).1 * ((L m).getD ((L m).length + 1 - k - 1) (0, 0)).2
      = ∑ i ∈ Finset.range (m + 1), (e i).1 * (e (m - i)).2 := by
    rw [L_len, show m + 1 + 1 - 1 = m + 1 by omega, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by simp)
    intro i hi
    rw [Finset.mem_range] at hi
    unfold e
    rw [show 1 + i - 1 = i by omega, show m + 1 + 1 - (1 + i) - 1 = m - i by omega,
      L_stable i m (by omega), L_stable (m - i) m (by omega)]
  rw [show e (m + 1) = (L (m + 1)).getD (m + 1) (0, 0) from rfl, L_succ]
  unfold step
  simp only
  rw [hS, List.getD_append_right _ _ _ _ (by rw [L_len])]
  simp only [L_len, Nat.sub_self, List.getD_cons_zero]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (e (n - 1)).1 := by
  unfold a e
  rw [← L_stable (n - 1) n (by omega)]
  rfl

def cA (i : ℕ) : ZMod 4 := if i % 4 = 0 then 1 else 3
def cB (j : ℕ) : ZMod 4 := if j = 0 then 1 else if j % 2 = 1 then 0 else 2

lemma sumB (m : ℕ) : ∑ j ∈ Finset.range m, cB (j + 1) = if m % 4 < 2 then 0 else 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases this with h | h | h | h
    · have h1 : (m + 1) % 4 = 1 := by omega
      have h2 : (m + 1) % 2 = 1 := by omega
      simp [cB, h, h1, h2]
    · have h1 : (m + 1) % 4 = 2 := by omega
      have h2 : (m + 1) % 2 = 0 := by omega
      simp [cB, h, h1, h2]
    · have h1 : (m + 1) % 4 = 3 := by omega
      have h2 : (m + 1) % 2 = 1 := by omega
      simp [cB, h, h1, h2]
    · have h1 : (m + 1) % 4 = 0 := by omega
      have h2 : (m + 1) % 2 = 0 := by omega
      simp [cB, h, h1, h2]; decide

lemma cA_mul (i j : ℕ) (hj : j ≠ 0) : cA i * cB j = cB j := by
  unfold cA cB
  split_ifs <;> first | simp | decide

lemma sumAB (m : ℕ) : ∑ i ∈ Finset.range (m + 1), cA i * cB (m - i)
    = cA m + if m % 4 < 2 then 0 else 2 := by
  rw [Finset.sum_range_succ, Nat.sub_self, add_comm]
  congr 1
  · simp [cB]
  · rw [← sumB m, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [cA_mul _ _ (by omega)]
    congr 1
    omega

lemma inv (i : ℕ) : ((e i).1 : ZMod 4) = cA i ∧ ((e i).2 : ZMod 4) = cB i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => exact ⟨by simp [e, L, cA], by simp [e, L, cB]⟩
    | m + 1 =>
      have hS : ((∑ i ∈ Finset.range (m + 1), (e i).1 * (e (m - i)).2 : ℕ) : ZMod 4)
          = cA m + if m % 4 < 2 then 0 else 2 := by
        rw [← sumAB]
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [(ih i (by omega)).1, (ih (m - i) (by omega)).2]
      have hc : 2 * (m + 2) ^ 2 - 1 = 2 * m ^ 2 + 8 * m + 7 := by
        apply Nat.sub_eq_of_eq_add; ring
      rw [e_succ, hc]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hS]
      have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases this with h | h | h | h
      · have h1 : (m + 1) % 4 = 1 := by omega
        have h2 : (m + 1) % 2 = 1 := by omega
        have hm : (m : ZMod 4) = 0 := by rw [← ZMod.natCast_mod, h]; rfl
        simp [cA, cB, h, h1, h2, hm]; constructor <;> decide
      · have h1 : (m + 1) % 4 = 2 := by omega
        have h2 : (m + 1) % 2 = 0 := by omega
        have hm : (m : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h]; rfl
        simp [cA, cB, h, h1, h2, hm]; constructor <;> decide
      · have h1 : (m + 1) % 4 = 3 := by omega
        have h2 : (m + 1) % 2 = 1 := by omega
        have hm : (m : ZMod 4) = 2 := by rw [← ZMod.natCast_mod, h]; rfl
        simp [cA, cB, h, h1, h2, hm]; constructor <;> decide
      · have h1 : (m + 1) % 4 = 0 := by omega
        have h2 : (m + 1) % 2 = 0 := by omega
        have hm : (m : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h]; rfl
        simp [cA, cB, h, h1, h2, hm]; constructor <;> decide

end OeisA397347Sol

open OeisA397347Sol in
theorem solution : type_of% @_root_.OeisA397347.a_mod_four := by
  intro n hn
  rw [a_eq n hn]
  have h := (inv (n - 1)).1
  unfold cA at h
  by_cases hc : (n - 1) % 4 = 0
  · rw [if_pos hc] at h
    have h' := (ZMod.natCast_eq_natCast_iff' (e (n - 1)).1 1 4).1 (by rw [h]; simp)
    rw [if_pos (by omega)]; simpa using h'
  · rw [if_neg hc] at h
    have h' := (ZMod.natCast_eq_natCast_iff' (e (n - 1)).1 3 4).1 (by rw [h]; simp)
    rw [if_neg (by omega)]; simpa using h'
