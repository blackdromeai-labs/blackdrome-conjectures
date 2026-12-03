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
import Blackdrome.Statements.OEIS_A121860_1

namespace BdrA121860

theorem term_dvd (k n d e : ℕ) (hk : 1 ≤ k) (h : d + e + k ≤ n) :
    k ∣ Nat.factorial n / (Nat.factorial d * Nat.factorial e) := by
  have h1 : Nat.factorial n =
      Nat.choose n (d + e) * Nat.choose (d + e) d * Nat.factorial (n - (d + e)) *
        (Nat.factorial d * Nat.factorial e) := by
    have hA := Nat.choose_mul_factorial_mul_factorial (show d + e ≤ n by omega)
    have hB := Nat.choose_mul_factorial_mul_factorial (show d ≤ d + e by omega)
    rw [show d + e - d = e by omega] at hB
    rw [← hA, ← hB]
    ring
  have hpos : 0 < Nat.factorial d * Nat.factorial e :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [h1, Nat.mul_div_cancel _ hpos]
  apply Dvd.dvd.mul_left
  exact Nat.dvd_factorial (by omega) (by omega)

end BdrA121860

theorem solution : type_of% @_root_.OeisA121860.eventually_two_mod := by
  intro k hk
  refine ⟨2 * k + 4, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  set f : ℕ → ℕ := fun d => Nat.factorial n / (Nat.factorial d * Nat.factorial (n / d)) with hf
  have hmem1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hmemn : n ∈ (n.divisors.erase 1) :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n (by omega)⟩
  have hsplit : OeisA121860.a n = f 1 + (f n + ∑ d ∈ (n.divisors.erase 1).erase n, f d) := by
    unfold OeisA121860.a
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmemn]
  have hf1 : f 1 = 1 := by
    simp only [hf, Nat.div_one, Nat.factorial_one, one_mul]
    exact Nat.div_self (Nat.factorial_pos n)
  have hfn : f n = 1 := by
    simp only [hf, Nat.div_self hn0, Nat.factorial_one, mul_one]
    exact Nat.div_self (Nat.factorial_pos n)
  have hS : k ∣ ∑ d ∈ (n.divisors.erase 1).erase n, f d := by
    apply Finset.dvd_sum
    intro d hd
    simp only [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hdn, hd1, ⟨c, hc⟩, -⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
    have hcpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
    have hnd : n / d = c := by rw [hc, Nat.mul_div_cancel_left _ hdpos]
    have hd2 : 2 ≤ d := by omega
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have : c = 1 := by omega
      subst this; simp at hc; omega
    have key : (d - 2) * (c - 2) + 2 * d + 2 * c = d * c + 4 := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have hle : d + c + k ≤ n := by
      have := Nat.zero_le ((d - 2) * (c - 2))
      rw [hc]; rw [hc] at hn; nlinarith
    show k ∣ Nat.factorial n / (Nat.factorial d * Nat.factorial (n / d))
    rw [hnd]
    exact BdrA121860.term_dvd k n d c (by omega) hle
  rw [hsplit, hf1, hfn]
  have h2 := (Nat.modEq_zero_iff_dvd.mpr hS).add_left 2
  rw [← add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
  exact h2
