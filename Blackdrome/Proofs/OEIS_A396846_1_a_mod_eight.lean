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
import Blackdrome.Statements.OEIS_A396846_1

namespace BdrA396846

open OeisA396846

def L (m : ℕ) : List (ℕ × ℕ) := (step^[m]) [(1, 1)]

def P (i : ℕ) : ℕ × ℕ := (L i).getD i (0, 0)

lemma L_succ (m : ℕ) : L (m + 1) = step (L m) := by
  simp only [L, Function.iterate_succ_apply']

lemma L_len (m : ℕ) : (L m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L_succ]; simp [step, ih]

lemma L_getD_succ (m i : ℕ) (h : i ≤ m) : (L (m + 1)).getD i (0, 0) = (L m).getD i (0, 0) := by
  rw [L_succ]
  simp only [step]
  rw [List.getD_append _ _ _ _ (by rw [L_len]; omega)]

lemma L_getD (m i : ℕ) (h : i ≤ m) : (L m).getD i (0, 0) = P i := by
  induction m with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_ge i (m + 1) with h' | h'
    · rw [L_getD_succ m i (by omega), ih (by omega)]
    · have : i = m + 1 := by omega
      subst this; rfl

lemma P_succ (m : ℕ) :
    P (m + 1) = ((4 * (m + 2) ^ 2 - 1) * ∑ k ∈ Finset.range (m + 1), (P k).1 * (P (m - k)).2,
                 4 * (m + 2) * ∑ k ∈ Finset.range (m + 1), (P k).1 * (P (m - k)).2) := by
  have hS : ∑ x ∈ Finset.Icc 1 (m + 1),
      ((L m).getD (x - 1) (0, 0)).1 * ((L m).getD (m + 1 + 1 - x - 1) (0, 0)).2
      = ∑ k ∈ Finset.range (m + 1), (P k).1 * (P (m - k)).2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr (by simp)
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [show 1 + k - 1 = k by omega, show m + 1 + 1 - (1 + k) - 1 = m - k by omega,
      L_getD m k (by omega), L_getD m (m - k) (by omega)]
  have h1 : P (m + 1) = (L (m + 1)).getD (m + 1) (0, 0) := rfl
  rw [h1, L_succ]
  simp only [step, Nat.add_sub_cancel]
  rw [List.getD_append_right _ _ _ _ (by rw [L_len]), L_len, hS]
  simp

def fa (x : ZMod 8) : ZMod 8 := if x.val % 4 = 0 then 1 else if x.val % 4 = 2 then 5 else 7
def gb (x : ZMod 8) : ZMod 8 := if x.val % 2 = 0 then 4 else 0
def hs (x : ZMod 8) : ZMod 8 := if x.val % 4 = 0 ∨ x.val % 4 = 1 then 0 else 4
def gb0 (i : ℕ) : ZMod 8 := if i = 0 then 1 else gb (i : ZMod 8)

lemma hs_step : ∀ x : ZMod 8, hs x + gb (x + 1) = hs (x + 1) := by decide
lemma fa_gb : ∀ x y : ZMod 8, fa x * gb y = gb y := by decide
lemma key_a : ∀ x : ZMod 8, (4 * (x + 2) ^ 2 - 1) * (fa x + hs x) = fa (x + 1) := by decide
lemma key_b : ∀ x : ZMod 8, 4 * (x + 2) * (fa x + hs x) = gb (x + 1) := by decide
lemma fa_val : ∀ x : ZMod 8,
    (fa x).val = if (x.val + 1) % 4 = 1 then 1 else if (x.val + 1) % 4 = 3 then 5 else 7 := by
  decide

lemma sum_gb (m : ℕ) : ∑ k ∈ Finset.range m, gb ((k : ZMod 8) + 1) = hs (m : ZMod 8) := by
  induction m with
  | zero => decide
  | succ m ih => rw [Finset.sum_range_succ, ih, hs_step]; push_cast; rfl

lemma main (m : ℕ) : ∀ i ≤ m, ((P i).1 : ZMod 8) = fa (i : ZMod 8) ∧ ((P i).2 : ZMod 8) = gb0 i := by
  induction m with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    decide
  | succ m ih =>
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h' | h'
    · exact ih i (by omega)
    have : i = m + 1 := by omega
    subst this
    have hS : ((∑ k ∈ Finset.range (m + 1), (P k).1 * (P (m - k)).2 : ℕ) : ZMod 8)
        = fa (m : ZMod 8) + hs (m : ZMod 8) := by
      push_cast
      rw [Finset.sum_range_succ, Nat.sub_self, (ih m le_rfl).1, (ih 0 (Nat.zero_le _)).2]
      have : ∑ k ∈ Finset.range m, ((P k).1 : ZMod 8) * ((P (m - k)).2 : ZMod 8)
          = ∑ k ∈ Finset.range m, gb (((m - 1 - k : ℕ) : ZMod 8) + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_range] at hk
        rw [(ih k (by omega)).1, (ih (m - k) (by omega)).2, gb0, if_neg (by omega), fa_gb]
        congr 1
        rw [show m - k = (m - 1 - k) + 1 by omega]
        push_cast; rfl
      rw [this, Finset.sum_range_reflect (fun j => gb ((j : ZMod 8) + 1)) m, sum_gb]
      simp [gb0]
      ring
    have h4 : 1 ≤ 4 * (m + 2) ^ 2 := by nlinarith
    rw [P_succ]
    refine ⟨?_, ?_⟩
    · simp only
      rw [Nat.cast_mul, hS, Nat.cast_sub h4]
      push_cast
      rw [key_a]
    · simp only
      rw [Nat.cast_mul, hS, gb0, if_neg (by omega)]
      push_cast
      rw [key_b]

end BdrA396846

open BdrA396846 in
theorem solution : type_of% @_root_.OeisA396846.a_mod_eight := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ha : OeisA396846.a (k + 1) = (P k).1 := by
    show ((L (k + 1)).getD (k + 1 - 1) (0, 0)).1 = _
    rw [Nat.add_sub_cancel, L_getD (k + 1) k (by omega)]
  have h := (main k k le_rfl).1
  rw [← ha] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, fa_val, ZMod.val_natCast] at hv
  rw [hv]
  have : (k % 8 + 1) % 4 = (k + 1) % 4 := by omega
  rw [this]
