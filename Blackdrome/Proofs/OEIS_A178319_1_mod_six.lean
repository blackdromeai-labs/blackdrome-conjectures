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
import Blackdrome.Statements.OEIS_A178319_1

namespace OeisA178319Sol

open OeisA178319

def c : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℕ) : ℤ) * 3 ^ ((k + 1) * (k + 1 + 1) / 2 - 1)
        - ((n.choose (k + 1) : ℕ) : ℤ) * 3 ^ ((k + 1) * (k + 1 + 1) / 2)) * c (n - k)
  termination_by n => n
  decreasing_by omega

lemma c_succ (n : ℕ) : c (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℕ) : ℤ) * 3 ^ ((k + 1) * (k + 1 + 1) / 2 - 1)
        - ((n.choose (k + 1) : ℕ) : ℤ) * 3 ^ ((k + 1) * (k + 1 + 1) / 2)) * c (n - k) := by
  rw [c]

lemma bList_succ (N : ℕ) : bList (N + 1) = bList N ++
    [(∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) : ℚ) / 3 - ((N - k : ℕ) : ℚ)) * f (k + 1)
      * (bList N)[N - k]!) / ((N + 1 : ℕ) : ℚ)] := by
  simp only [bList, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma bList_length (N : ℕ) : (bList N).length = N + 1 := by
  induction N with
  | zero => simp [bList]
  | succ N ih => rw [bList_succ]; simp [ih]

lemma term_eq (n k : ℕ) (hk : k ≤ n) (C : ℤ) :
    (((k + 1 : ℕ) : ℚ) / 3 - ((n - k : ℕ) : ℚ)) * f (k + 1) * ((C : ℚ) / ((n - k).factorial : ℚ))
      / ((n + 1 : ℕ) : ℚ)
    = (((((n.choose k : ℕ) : ℤ) * 3 ^ ((k + 1) * (k + 1 + 1) / 2 - 1)
        - ((n.choose (k + 1) : ℕ) : ℤ) * 3 ^ ((k + 1) * (k + 1 + 1) / 2)) * C : ℤ) : ℚ)
      / ((n + 1).factorial : ℚ) := by
  have hE : 1 ≤ (k + 1) * (k + 1 + 1) / 2 := by
    apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr
    nlinarith
  obtain ⟨P, hP⟩ : ∃ P, (k + 1) * (k + 1 + 1) / 2 = P + 1 := ⟨_, (Nat.sub_add_cancel hE).symm⟩
  have h1 : ((n.choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) := by
    have := Nat.choose_succ_right_eq n k
    exact_mod_cast this
  have h2 : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hc : (0 : ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hnkf : (0 : ℚ) < (n - k).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold f
  rw [hP, Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [← h2]
  field_simp
  linear_combination (3:ℚ) ^ (P + 1) * 3 * (C : ℚ) * h1

lemma get_app (l : List ℚ) (x : ℚ) (i : ℕ) (h : i < l.length) : (l ++ [x])[i]! = l[i]! := by
  rw [getElem!_pos (l ++ [x]) i (by simp; omega), getElem!_pos l i h, List.getElem_append_left]

lemma get_last (l : List ℚ) (x : ℚ) : (l ++ [x])[l.length]! = x := by
  simp

lemma bList_get (N : ℕ) : ∀ i ≤ N, (bList N)[i]! = (c i : ℚ) / (i.factorial : ℚ) := by
  induction N with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [bList, c]
  | succ N ih =>
    intro i hi
    rw [bList_succ]
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · rw [get_app _ _ _ (by rw [bList_length]; exact h)]
      exact ih i (by omega)
    · obtain rfl : i = N + 1 := by omega
      have hl : N + 1 = (bList N).length := by rw [bList_length]
      rw [hl, get_last, ← hl, c_succ, Int.cast_sum, Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ih (N - k) (by omega)]
      exact term_eq N k (by omega) _

lemma a_eq (n : ℕ) : a n = c n := by
  unfold a
  rw [bList_get n n le_rfl, mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos n).ne')]
  exact Rat.num_intCast _

lemma c_mod2 (n : ℕ) : (c n : ZMod 2) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [c]
    | succ n =>
      have h3 : (3 : ZMod 2) = 1 := by decide
      rw [c_succ]
      push_cast
      rw [h3]
      simp only [one_pow, mul_one]
      rw [Finset.sum_congr rfl (g := fun k => ((n.choose k : ℕ) : ZMod 2) - ((n.choose (k + 1) : ℕ) : ZMod 2))]
      · rw [Finset.sum_range_sub']
        simp
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [ih (n - k) (by omega), mul_one]

lemma c_mod3 (n : ℕ) : (c n : ZMod 3) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [c]
    | succ n =>
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [c_succ]
      push_cast
      rw [h3, Finset.sum_range_succ']
      rw [Finset.sum_eq_zero]
      · simp [ih n (by omega)]
      · intro k hk
        have hE : 3 ≤ (k + 1 + 1) * (k + 1 + 1 + 1) / 2 := by
          apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr
          nlinarith
        generalize (k + 1 + 1) * (k + 1 + 1 + 1) / 2 = E at hE ⊢
        rw [zero_pow (by omega), zero_pow (by omega)]
        ring

end OeisA178319Sol

theorem solution : type_of% @_root_.OeisA178319.mod_six := by
  intro n
  rw [OeisA178319Sol.a_eq]
  have h2 : OeisA178319Sol.c n ≡ 1 [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp (by simpa using OeisA178319Sol.c_mod2 n)
  have h3 : OeisA178319Sol.c n ≡ 1 [ZMOD 3] :=
    (ZMod.intCast_eq_intCast_iff _ _ 3).mp (by simpa using OeisA178319Sol.c_mod3 n)
  unfold Int.ModEq at *
  omega
