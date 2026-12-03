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
import Blackdrome.Statements.OEIS_A363151_1

open Finset

namespace BdrA363151

lemma sum_den_dvd_common {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma bernoulli_even_den_dvd (k N : ℕ) (hk : 2 * k + 1 ≤ N) :
    (bernoulli (2 * k)).den ∣ primorial N := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  have hB : bernoulli (2 * k) = (z : ℚ) - ∑ p ∈ range (2 * k + 2) with p.Prime ∧ (p - 1) ∣ 2 * k,
      (1 : ℚ) / p := by
    rw [hz]; ring
  rw [hB]
  refine (Rat.sub_den_dvd_lcm _ _).trans ?_
  rw [Rat.den_intCast, Nat.lcm_one_left]
  apply sum_den_dvd_common
  intro p hp
  simp only [mem_filter, mem_range] at hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.2.1.ne_zero
  have : ((1 : ℚ) / p).den = p := by
    rw [one_div]
    have := Rat.inv_natCast_den p
    simpa [hp.2.1.ne_zero] using this
  rw [this]
  exact hp.2.1.dvd_primorial_iff.2 (by omega)

lemma bernoulli'_den_dvd (j N : ℕ) (hj : j + 2 ≤ N) :
    (bernoulli' j).den ∣ primorial N := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | hodd
  · have h1 : k + k ≠ 1 := by omega
    rw [← bernoulli_eq_bernoulli'_of_ne_one h1, ← two_mul]
    exact bernoulli_even_den_dvd k N (by omega)
  · by_cases h1 : j = 1
    · subst h1
      rw [bernoulli'_one]
      have : ((1 : ℚ) / 2).den = 2 := by decide +kernel
      rw [this]
      exact Nat.prime_two.dvd_primorial_iff.2 (by omega)
    · rw [bernoulli'_eq_zero_of_odd hodd (by rcases hodd with ⟨m, rfl⟩; omega)]
      simp

end BdrA363151

open BdrA363151 in
theorem solution : type_of% @_root_.OeisA363151.a_cubefree := by
  intro n p hp h
  unfold OeisA363151.a at h
  set D := primorial (n + 2) with hD
  have hden : (∑ j ∈ Finset.range (n + 1), bernoulli' j * bernoulli' (n - j)).den ∣ D * D := by
    apply sum_den_dvd_common
    intro j hj
    simp only [mem_range] at hj
    exact (Rat.mul_den_dvd _ _).trans
      (Nat.mul_dvd_mul (bernoulli'_den_dvd j _ (by omega)) (bernoulli'_den_dvd (n - j) _ (by omega)))
  have h3 : p ^ 3 ∣ D * D := h.trans hden
  have hsq : Squarefree D := squarefree_primorial _
  have hD0 : D ≠ 0 := hsq.ne_zero
  have hle : D.factorization p ≤ 1 := hsq.natFactorization_le_one p
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hD0 hD0),
    Nat.factorization_mul hD0 hD0] at h3
  simp at h3
  omega
