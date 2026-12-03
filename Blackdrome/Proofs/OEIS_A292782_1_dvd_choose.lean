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
import Blackdrome.Statements.OEIS_A292782_1

namespace BdrA292782

open Finset

def g (e k : ℕ) : ℤ := (-1) ^ k * (k : ℤ) ^ e

lemma shift_dvd (e r k : ℕ) : (r : ℤ) ∣ g e (r + k) - (-1) ^ r * g e k := by
  have h : g e (r + k) - (-1) ^ r * g e k = (-1) ^ (r + k) * (((r : ℤ) + k) ^ e - (k : ℤ) ^ e) := by
    unfold g; push_cast; ring
  rw [h]
  apply Dvd.dvd.mul_left
  have := sub_dvd_pow_sub_pow ((r : ℤ) + k) (k : ℤ) e
  simpa using this

lemma half_dvd (e : ℕ) : ∀ r : ℕ, (r : ℤ) ∣ ∑ k ∈ range (2 * r), g e k := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rw [two_mul, Finset.sum_range_add]
    have hd : (r : ℤ) ∣ ∑ k ∈ range r, (g e (r + k) - (-1) ^ r * g e k) :=
      Finset.dvd_sum (fun k _ => shift_dvd e r k)
    have hsplit : ∑ k ∈ range r, g e k + ∑ k ∈ range r, g e (r + k)
        = (1 + (-1) ^ r) * ∑ k ∈ range r, g e k
          + ∑ k ∈ range r, (g e (r + k) - (-1) ^ r * g e k) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsplit]
    refine dvd_add ?_ hd
    rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp
      have := ih s (by omega)
      rw [show (-1 : ℤ) ^ (2 * s) = 1 by rw [pow_mul]; norm_num]
      push_cast
      exact mul_dvd_mul_left 2 this
    · rw [show (-1 : ℤ) ^ (2 * s + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      simp

lemma refl_dvd (e m : ℕ) (he : Even e) (hm : Odd m) :
    (m : ℤ) ∣ ∑ k ∈ range (m + 1), g e k := by
  have hrefl := Finset.sum_range_reflect (g e) (m + 1)
  have h2 : (m : ℤ) ∣ ∑ j ∈ range (m + 1), (g e j + g e (m + 1 - 1 - j)) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' : j ≤ m := by simp at hj; omega
    have hc : ((m + 1 - 1 - j : ℕ) : ℤ) = (m : ℤ) - j := by
      rw [show m + 1 - 1 - j = m - j by omega]; push_cast [hj']; ring
    have hsign : (-1 : ℤ) ^ (m + 1 - 1 - j) = -(-1) ^ j := by
      have : (-1 : ℤ) ^ (m + 1 - 1 - j) * (-1) ^ j = -1 := by
        rw [← pow_add, show m + 1 - 1 - j + j = m by omega]; exact hm.neg_one_pow
      have hsq : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (m + 1 - 1 - j)
          = (-1) ^ (m + 1 - 1 - j) * ((-1) ^ j * (-1) ^ j) := by rw [hsq, mul_one]
        _ = -(-1) ^ j := by rw [← mul_assoc, this]; ring
    have hpow : ((m : ℤ) - j) ^ e = ((j : ℤ) - m) ^ e := by
      rw [show (m : ℤ) - j = -((j : ℤ) - m) by ring]; exact he.neg_pow _
    have heq : g e j + g e (m + 1 - 1 - j)
        = -((-1) ^ j * (((j : ℤ) - m) ^ e - (j : ℤ) ^ e)) := by
      unfold g; rw [hsign, hc, hpow]; ring
    rw [heq]
    apply Dvd.dvd.neg_right
    apply Dvd.dvd.mul_left
    have := sub_dvd_pow_sub_pow ((j : ℤ) - m) (j : ℤ) e
    rw [show (j : ℤ) - m - j = -(m : ℤ) by ring] at this
    exact (neg_dvd).mp this
  rw [Finset.sum_add_distrib, hrefl] at h2
  have hcop : IsCoprime (m : ℤ) 2 := by
    obtain ⟨t, rfl⟩ := hm
    refine ⟨1, -(t : ℤ), ?_⟩
    push_cast; ring
  rw [← two_mul] at h2
  exact hcop.dvd_of_dvd_mul_left h2

lemma g_dvd (e r : ℕ) (he : 1 ≤ e) (c : ℕ) : (r : ℤ) ∣ g e (c * r) := by
  unfold g
  apply Dvd.dvd.mul_left
  push_cast
  exact Dvd.dvd.pow (Dvd.intro_left _ rfl) (by omega)

end BdrA292782

open BdrA292782 in
theorem solution : type_of% @_root_.OeisA292782.dvd_choose := by
  intro n hn
  unfold OeisA292782.a
  apply Dvd.dvd.mul_left
  set e := 2 * n with he_def
  have he1 : 1 ≤ e := by omega
  have heven : Even e := ⟨n, by omega⟩

  have hconv : ∑ k ∈ Finset.Ico 1 n, (-1 : ℤ) ^ (k + 1) * (k : ℤ) ^ e
      = -∑ k ∈ Finset.range n, g e k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
    have h0 : g e 0 = 0 := by unfold g; simp; omega
    rw [h0, zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold g; ring
  rw [hconv]
  apply Dvd.dvd.neg_right
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  ·
    have hr : 1 ≤ r := by omega
    have hN : ((2 * r * (2 * r - 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((2 * r - 1 : ℕ) : ℤ) := by
      rw [show 2 * r * (2 * r - 1) = 2 * (r * (2 * r - 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
      push_cast; ring
    rw [hN]
    have hcop : IsCoprime (r : ℤ) ((2 * r - 1 : ℕ) : ℤ) := by
      refine ⟨2, -1, ?_⟩
      push_cast [show 1 ≤ 2 * r by omega]; ring
    apply hcop.mul_dvd
    · exact half_dvd e r
    · have := refl_dvd e (2 * r - 1) heven ⟨r - 1, by omega⟩
      rwa [show 2 * r - 1 + 1 = 2 * r by omega] at this
  ·
    have hr : 1 ≤ r := by omega
    have hN : (((2 * r + 1) * (2 * r + 1 - 1) / 2 : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) * (r : ℤ) := by
      rw [show (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ (by norm_num)]
      push_cast; ring
    rw [hN]
    have hcop : IsCoprime ((2 * r + 1 : ℕ) : ℤ) (r : ℤ) := by
      refine ⟨1, -2, ?_⟩
      push_cast; ring
    apply hcop.mul_dvd
    · have h1 := refl_dvd e (2 * r + 1) heven ⟨r, rfl⟩
      rw [Finset.sum_range_succ] at h1
      have h2 := g_dvd e (2 * r + 1) he1 1
      rw [one_mul] at h2
      have := dvd_sub h1 h2
      simpa using this
    · rw [Finset.sum_range_succ]
      refine dvd_add (half_dvd e r) ?_
      have := g_dvd e r he1 2
      exact this
