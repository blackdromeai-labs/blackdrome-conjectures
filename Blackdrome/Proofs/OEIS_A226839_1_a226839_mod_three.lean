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
import Blackdrome.Statements.OEIS_A226839_1

open OeisA226839

lemma dvd_fact_div (j t : ℕ) (hj : j < t) : ∀ m, t ≤ m → t ∣ m.factorial / j.factorial := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]
    exact Dvd.intro _ rfl
  | succ m hm ih =>
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]
    exact Dvd.dvd.mul_left ih _

lemma c_mod (m : ℕ) (hm : 2 ≤ m) : c m % 3 = 0 := by
  unfold c
  dsimp only
  split_ifs with h
  · obtain ⟨hj, he⟩ := h
    generalize (Nat.sqrt (8 * m + 1) - 1) / 2 = j at hj he
    apply Nat.mod_eq_zero_of_dvd
    by_cases h2 : j = 2
    · subst h2; simp at he; subst he; decide
    · have h1 : j ≠ 1 := by rintro rfl; omega
      have h3 : 3 ≤ j := by omega
      have : j + 3 ≤ m := by
        rw [← he]; apply (Nat.le_div_iff_mul_le (by norm_num)).2; nlinarith
      obtain ⟨q, hq⟩ : ∃ q, j < 3 * q ∧ 3 * q ≤ j + 3 := ⟨j / 3 + 1, by omega, by omega⟩
      exact (Dvd.intro _ rfl : 3 ∣ 3 * q).trans (dvd_fact_div j _ hq.1 m (by omega))
  · simp

theorem solution : type_of% @_root_.OeisA226839.a226839_mod_three := by
  intro n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have hg : (aux n)[0]?.getD 0 = a n := by
      unfold a; cases aux n <;> simp
    have : a (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * c (k + 1) * (aux n).getD k 0 := by
      simp [a, aux]
    rw [this, Finset.sum_range_succ', Nat.add_mod]
    rw [Finset.sum_nat_mod, Finset.sum_eq_zero (fun k _ => ?_)]
    · have : c 1 = 1 := by decide +kernel
      simp [this, hg, ih]
    · rw [Nat.mul_mod, Nat.mul_mod (n.choose (k+1)), c_mod (k+1+1) (by omega)]; simp
