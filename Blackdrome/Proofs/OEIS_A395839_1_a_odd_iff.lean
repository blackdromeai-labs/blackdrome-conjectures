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
import Blackdrome.Statements.OEIS_A395839_1

open Finset

theorem bd_symA (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2*m+1+1), f i * f (2*m+1-i) = 2 * ∑ i ∈ range (m+1), f i * f (2*m+1-i) := by
  rw [show 2*m+1+1 = (m+1)+(m+1) by ring, Finset.sum_range_add]
  have hB : ∑ k ∈ range (m+1), f (m+1+k) * f (2*m+1-(m+1+k))
      = ∑ i ∈ range (m+1), f i * f (2*m+1-i) := by
    rw [← Finset.sum_range_reflect (fun i => f i * f (2*m+1-i)) (m+1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    have h1 : 2*m+1-(m+1+k) = m+1-1-k := by omega
    have h2 : 2*m+1-(m+1-1-k) = m+1+k := by omega
    rw [h1, h2, mul_comm]
  rw [hB]; ring

theorem bd_symB (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2*m+1), f i * f (2*m-i) = 2 * ∑ i ∈ range m, f i * f (2*m-i) + f m * f m := by
  rw [show 2*m+1 = m+(m+1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have hB : ∑ k ∈ range m, f (m+(k+1)) * f (2*m-(m+(k+1)))
      = ∑ i ∈ range m, f i * f (2*m-i) := by
    rw [← Finset.sum_range_reflect (fun i => f i * f (2*m-i)) m]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    have h1 : 2*m-(m+(k+1)) = m-1-k := by omega
    have h2 : 2*m-(m-1-k) = m+(k+1) := by omega
    rw [h1, h2, mul_comm]
  rw [hB, show 2*m-(m+0) = m by omega, show m + 0 = m from rfl]; ring

theorem bd_cat_rec (n : ℕ) :
    catalan (n+1) = ∑ i ∈ range (n+1), catalan i * catalan (n-i) := by
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i))]

theorem bd_pow2_even (m : ℕ) : (∃ k : ℕ, 2*m+1+1 = 2^k) ↔ ∃ k : ℕ, m+1 = 2^k := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [pow_succ]; omega⟩

theorem bd_pow2_odd (m : ℕ) : ¬ ∃ k : ℕ, 2*m+1+1+1 = 2^k := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk
  · rw [pow_succ] at hk; omega

theorem bd_cat_odd (n : ℕ) : Odd (catalan n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [catalan_zero]; exact ⟨0, rfl⟩
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [bd_cat_rec (2*m), bd_symB, bd_pow2_even, ← ih m (by omega)]
      simp only [Nat.odd_iff]
      rw [Nat.add_mod, Nat.mul_mod_right, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one (catalan m) with h | h <;> simp [h]
    · rw [bd_cat_rec (2*m+1), bd_symA]
      constructor
      · intro h; exfalso
        rw [Nat.odd_iff, Nat.mul_mod_right] at h; omega
      · intro h; exact absurd h (bd_pow2_odd m)

theorem bd_cat_eq (n : ℕ) : OeisA395839.cat n = (catalan n : ℤ) := by
  unfold OeisA395839.cat
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

theorem solution : type_of% @_root_.OeisA395839.a_odd_iff := by
  intro n
  unfold OeisA395839.a
  rw [bd_cat_eq, bd_cat_eq, ← bd_cat_odd n, Int.odd_iff, Nat.odd_iff]
  omega
