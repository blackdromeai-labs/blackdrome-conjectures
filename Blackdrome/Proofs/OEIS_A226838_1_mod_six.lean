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
import Blackdrome.Statements.OEIS_A226838_1

namespace BdrA226838

open OeisA226838

lemma fact_pow_dvd (a : ℕ) : ∀ b : ℕ, (a.factorial) ^ b ∣ (a * b).factorial
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul_right (fact_pow_dvd a b) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma g1 : g 1 = 1 := by decide +kernel

lemma six_dvd_g (m : ℕ) (hm : 2 ≤ m) : 6 ∣ g m := by
  unfold g
  split_ifs with h
  · obtain ⟨_, hj⟩ := h
    set j := Nat.sqrt m with hjdef
    have hj1 : 2 ≤ j := by
      by_contra hc
      interval_cases j <;> omega
    rw [← hj]
    by_cases hj4 : 4 ≤ j
    · obtain ⟨c, hc⟩ := fact_pow_dvd j j
      have hfj : j.factorial = j * (j - 1).factorial := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        congr 1
        omega
      rw [hc, hfj, mul_pow, mul_assoc,
        Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
      apply Dvd.dvd.mul_right
      have h6 : 6 ∣ (j - 1).factorial :=
        (show (3:ℕ).factorial ∣ (j - 1).factorial from Nat.factorial_dvd_factorial (by omega))
      exact h6.trans (dvd_pow_self _ (by omega))
    · have : j = 2 ∨ j = 3 := by omega
      rcases this with h2 | h3
      · rw [h2]; decide +kernel
      · rw [h3]; decide +kernel
  · exact dvd_zero 6

lemma egfList_succ (N : ℕ) : egfList g (N + 1) = egfList g N ++
    [∑ k ∈ Finset.range (N + 1), N.choose k * g (k + 1) * (egfList g N)[N - k]!] := by
  unfold egfList
  rw [List.range_succ, List.foldl_append]
  rfl

lemma egfList_length (N : ℕ) : (egfList g N).length = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [egfList_succ, List.length_append, ih]; rfl

lemma inv (N : ℕ) : ∀ m ≤ N, (egfList g N)[m]! % 6 = 1 := by
  induction N with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this; decide
  | succ N ih =>
    intro m hm
    rw [egfList_succ]
    have hlen := egfList_length N
    rcases Nat.lt_or_ge m (N + 1) with hlt | hge
    · rw [getElem!_pos (egfList g N ++ _) m (by simp [hlen]; omega),
        List.getElem_append_left (by omega), ← getElem!_pos]
      exact ih m (by omega)
    · have hmN : m = N + 1 := by omega
      subst hmN
      rw [getElem!_pos (egfList g N ++ _) (N + 1) (by simp [hlen]),
        List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
      rw [Finset.sum_range_succ']
      have hd : 6 ∣ ∑ k ∈ Finset.range N,
          N.choose (k + 1) * g (k + 1 + 1) * (egfList g N)[N - (k + 1)]! := by
        apply Finset.dvd_sum
        intro k _
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (six_dvd_g _ (by omega)) _) _
      obtain ⟨q, hq⟩ := hd
      rw [hq, g1, Nat.choose_zero_right, Nat.sub_zero, one_mul, one_mul,
        Nat.mul_add_mod_self_left]
      exact ih N le_rfl

end BdrA226838

theorem solution : type_of% @_root_.OeisA226838.mod_six := by
  intro n
  exact BdrA226838.inv n n le_rfl
