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
import Blackdrome.Statements.OEIS_A226890_1

namespace OeisA226890Sol
open OeisA226890

lemma key (j : ℕ) (hj : 6 ≤ j) : j ^ j * 30 ∣ (j * j).factorial := by
  have h1 : (j.factorial) ^ j ∣ (j * j).factorial := by
    have := Nat.prod_factorial_dvd_factorial_sum (Finset.range j) (fun _ => j)
    simpa [Finset.prod_const, Finset.sum_const] using this
  have h2 : 30 ∣ (j - 1).factorial := by
    have : (5 : ℕ).factorial ∣ (j - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    exact dvd_trans (by decide) this
  have h3 : j.factorial = j * (j - 1).factorial := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  refine dvd_trans ?_ h1
  rw [h3, mul_pow]
  exact Nat.mul_dvd_mul_left _ (dvd_trans h2 (dvd_pow_self _ (by omega)))

lemma g4 : 30 ∣ g 4 := by decide +kernel
lemma g9 : 30 ∣ g 9 := by decide +kernel
lemma g16 : 30 ∣ g 16 := by decide +kernel
lemma g25 : 30 ∣ g 25 := by decide +kernel
lemma g1 : g 1 = 1 := by decide +kernel

lemma g_dvd (k : ℕ) (hk : 2 ≤ k) : 30 ∣ g k := by
  by_cases hsm : k = 4 ∨ k = 9 ∨ k = 16 ∨ k = 25
  · rcases hsm with h | h | h | h <;> subst h
    · exact g4
    · exact g9
    · exact g16
    · exact g25
  unfold g
  generalize hj : Nat.sqrt k = j
  split_ifs with h
  · obtain ⟨_, hs⟩ := h
    subst hs
    have hj6 : 6 ≤ j := by
      by_contra hc
      have : j ≤ 5 := by omega
      interval_cases j <;> simp_all
    rw [Nat.mul_div_assoc _ (dvd_of_mul_right_dvd (key j hj6))]
    exact Dvd.dvd.mul_left (Nat.dvd_div_of_mul_dvd (key j hj6)) _
  · exact dvd_zero _

lemma egf_succ (N : ℕ) : egfList g (N + 1) = egfList g N ++
    [∑ k ∈ Finset.range (N + 1), N.choose k * g (k + 1) * (egfList g N)[N - k]!] := by
  simp only [egfList, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma inv (N : ℕ) : (egfList g N).length = N + 1 ∧ ∀ x ∈ egfList g N, x % 30 = 1 := by
  induction N with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro x hx
    have : egfList g 0 = [1] := rfl
    rw [this] at hx
    simp at hx
    subst hx; rfl
  | succ N ih =>
    obtain ⟨hlen, hmod⟩ := ih
    rw [egf_succ]
    refine ⟨by simp [hlen], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hmod x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      rw [Finset.sum_range_succ']
      have hN : N < (egfList g N).length := by omega
      have hmem : (egfList g N)[N]! ∈ egfList g N := by
        rw [getElem!_pos (egfList g N) N hN]
        exact List.getElem_mem hN
      have hy := hmod _ hmem
      have hS : 30 ∣ ∑ i ∈ Finset.range N,
          N.choose (i + 1) * g (i + 1 + 1) * (egfList g N)[N - (i + 1)]! := by
        apply Finset.dvd_sum
        intro i _
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (g_dvd (i + 1 + 1) (by omega)) _) _
      obtain ⟨c, hc⟩ := hS
      rw [hc]
      simp only [Nat.choose_zero_right, Nat.sub_zero, zero_add, g1, one_mul]
      omega

end OeisA226890Sol

theorem solution : type_of% @_root_.OeisA226890.mod_thirty := by
  intro n
  obtain ⟨hlen, hmod⟩ := OeisA226890Sol.inv n
  have hn : n < (OeisA226890.egfList OeisA226890.g n).length := by omega
  show OeisA226890.a n % 30 = 1 % 30
  unfold OeisA226890.a
  rw [getElem!_pos _ n hn]
  exact hmod _ (List.getElem_mem hn)
