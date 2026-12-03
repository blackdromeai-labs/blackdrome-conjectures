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
import Blackdrome.Statements.OEIS_A357509_1

open Finset

namespace A357509Aux

lemma expand {R : Type*} [CommRing R] (x : ℕ → R) (n : ℕ) :
    ∃ e1 e2 : R, 2 * e2 = e1 ^ 2 - ∑ i ∈ range n, x i ^ 2 ∧ e1 = ∑ i ∈ range n, x i ∧
      ∀ y : R, y ^ 3 = 0 → ∏ i ∈ range n, (1 + y * x i) = 1 + y * e1 + y ^ 2 * e2 := by
  induction n with
  | zero => exact ⟨0, 0, by simp, by simp, fun y _ => by simp⟩
  | succ n ih =>
    obtain ⟨e1, e2, h2, h1, h⟩ := ih
    refine ⟨e1 + x n, e2 + e1 * x n, ?_, ?_, ?_⟩
    · rw [sum_range_succ]
      linear_combination h2
    · rw [sum_range_succ, h1]
    · intro y hy
      rw [prod_range_succ, h y hy]
      linear_combination (e2 * x n) * hy

lemma pair_prod (g : ℕ → ℕ) (h : ℕ) :
    ∏ i ∈ range (h + h), g i = ∏ i ∈ range h, g i * g (h + h - 1 - i) := by
  rw [prod_range_add, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect (fun i => g (h + i)) h]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  congr 1
  omega

lemma key (h t p : ℕ) (hp : p = 2 * h + 1) :
    ∏ i ∈ range h, ((i + 1) * (2 * h - i) + t * (t + 1) * p ^ 2)
      = (2 * h).factorial * (t * p + 2 * h).choose (2 * h) := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  have e : 2 * h = h + h := by omega
  conv_rhs => rw [e, pair_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  obtain ⟨d, hd⟩ : ∃ d, h = i + 1 + d := ⟨h - i - 1, by omega⟩
  have e1 : 2 * h - i = i + 2 * d + 2 := by omega
  have e2 : h + h - 1 - i = i + 2 * d + 1 := by omega
  rw [e1, e2, hp, hd]
  ring

lemma half_sum (p h k : ℕ) [Fact p.Prime] (hp : p = 2 * h + 1) (hk : Even k) (hk0 : k ≠ 0)
    (hkp : k < p - 1) :
    ∑ i ∈ range h, (((i + 1 : ℕ) : ZMod p)⁻¹) ^ k = 0 := by
  have hpp : p.Prime := Fact.out
  set f : ℕ → ZMod p := fun j => ((j : ZMod p)⁻¹) ^ k with hf
  have hall : ∑ j ∈ range p, f j = 0 := by
    have h1 : ∑ x : ZMod p, (x⁻¹) ^ k = 0 := by
      have := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x ^ k)
      simp only [Equiv.inv_apply] at this
      rw [this]
      apply FiniteField.sum_pow_lt_card_sub_one
      rwa [ZMod.card]
    rw [← h1]
    refine Finset.sum_bij' (fun j _ => (j : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact mem_univ _
    · intro a _; exact mem_range.mpr (ZMod.val_lt a)
    · intro a ha; exact ZMod.val_cast_of_lt (mem_range.mp ha)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro a _; rfl
  have e : p = (h + h) + 1 := by omega
  replace hall : ∑ j ∈ range (h + h + 1), f j = 0 := by rw [← e]; exact hall
  rw [sum_range_succ', sum_range_add] at hall
  have h0 : f 0 = 0 := by simp [hf, zero_pow hk0]
  have hrefl : ∑ i ∈ range h, f (h + i + 1) = ∑ i ∈ range h, f (i + 1) := by
    rw [← sum_range_reflect (fun i => f (h + i + 1)) h]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hs : (h + (h - 1 - i) + 1) + (i + 1) = p := by omega
    have : ((h + (h - 1 - i) + 1 : ℕ) : ZMod p) = - ((i + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hs, ZMod.natCast_self]
    simp only [hf]
    rw [this, inv_neg, hk.neg_pow]
  rw [hrefl, h0, add_zero, ← two_mul] at hall
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hc
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast hc
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  exact (mul_eq_zero.mp hall).resolve_left h2

lemma main (p h : ℕ) (hpp : p.Prime) (h7 : 7 ≤ p) (hp : p = 2 * h + 1) :
    (((2 * p + 2 * h).choose (2 * h) : ℕ) : ZMod (p ^ 5))
      - 3 * (((1 * p + 2 * h).choose (2 * h) : ℕ) : ZMod (p ^ 5)) + 2 = 0 := by
  haveI : Fact p.Prime := ⟨hpp⟩
  set b : ℕ → ℕ := fun i => (i + 1) * (2 * h - i) with hb
  have hcop : ∀ i ∈ range h, (b i).Coprime p := by
    intro i hi
    have hi' := mem_range.mp hi
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.coprime_of_lt_prime (by omega) (by omega) hpp).symm
    · exact (Nat.coprime_of_lt_prime (by omega) (by omega) hpp).symm
  set x : ℕ → ZMod (p ^ 5) := fun i => ((b i : ℕ) : ZMod (p ^ 5))⁻¹ with hx
  have hbx : ∀ i ∈ range h, ((b i : ℕ) : ZMod (p ^ 5)) * x i = 1 := by
    intro i hi
    exact ZMod.coe_mul_inv_eq_one _ ((hcop i hi).pow_right 5)
  obtain ⟨e1, e2, h2, h1, hexp⟩ := expand x h
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]

  have hdvd : p ∣ p ^ 5 := dvd_pow_self p (by norm_num)
  set φ := ZMod.castHom hdvd (ZMod p) with hφ
  have hφx : ∀ i ∈ range h, φ (x i) = - ((((i + 1 : ℕ) : ZMod p))⁻¹) ^ 2 := by
    intro i hi
    have hi' := mem_range.mp hi
    have hm := congrArg φ (hbx i hi)
    rw [map_mul, map_one, map_natCast] at hm
    have hbp : ((b i : ℕ) : ZMod p) = - ((i + 1 : ℕ) : ZMod p) ^ 2 := by
      have hs : (2 * h - i) + (i + 1) = p := by omega
      have : ((2 * h - i : ℕ) : ZMod p) = - ((i + 1 : ℕ) : ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, hs, ZMod.natCast_self]
      simp only [hb]
      rw [Nat.cast_mul, this]
      ring
    rw [hbp] at hm
    rw [eq_inv_of_mul_eq_one_right hm, inv_neg, inv_pow]
  have hs2 := half_sum p h 2 hp (by decide) (by norm_num) (by omega)
  have hs4 := half_sum p h 4 hp (by decide) (by norm_num) (by omega)
  have hφe1 : φ e1 = 0 := by
    rw [h1, map_sum, sum_congr rfl hφx, sum_neg_distrib, hs2, neg_zero]
  have hφx2 : ∑ i ∈ range h, φ (x i) ^ 2 = 0 := by
    rw [← hs4]
    refine sum_congr rfl fun i hi => ?_
    rw [hφx i hi]
    ring
  have hφe2 : φ e2 = 0 := by
    have := congrArg φ h2
    rw [map_mul, map_sub, map_pow, map_sum] at this
    simp only [map_pow] at this
    rw [hφe1, hφx2, map_ofNat] at this
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro hc
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast hc
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have h' : (2 : ZMod p) * φ e2 = 0 := by rw [this]; ring
    exact (mul_eq_zero.mp h').resolve_left h20
  have hpe2 : (p : ZMod (p ^ 5)) ^ 4 * e2 = 0 := by
    haveI : NeZero (p ^ 5) := ⟨pow_ne_zero _ hpp.ne_zero⟩
    have hv : ((e2.val : ℕ) : ZMod p) = 0 := by
      have : φ ((e2.val : ℕ) : ZMod (p ^ 5)) = 0 := by
        rw [ZMod.natCast_zmod_val]; exact hφe2
      rwa [map_natCast] at this
    rw [ZMod.natCast_eq_zero_iff] at hv
    obtain ⟨c, hc⟩ := hv
    rw [← ZMod.natCast_zmod_val e2, hc, Nat.cast_mul]
    linear_combination (c : ZMod (p ^ 5)) * hp5

  set B : ZMod (p ^ 5) := ∏ i ∈ range h, ((b i : ℕ) : ZMod (p ^ 5)) with hB
  have hF : ∀ t : ℕ, (((2 * h).factorial : ℕ) : ZMod (p ^ 5))
        * (((t * p + 2 * h).choose (2 * h) : ℕ) : ZMod (p ^ 5))
      = B * (1 + ((t * (t + 1) : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) ^ 2 * e1
          + (((t * (t + 1) : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) ^ 2) ^ 2 * e2) := by
    intro t
    set y : ZMod (p ^ 5) := ((t * (t + 1) : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) ^ 2 with hy
    have hy3 : y ^ 3 = 0 := by
      rw [hy]
      linear_combination (((t * (t + 1) : ℕ) : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5))) * hp5
    rw [← hexp y hy3, hB, ← prod_mul_distrib, ← Nat.cast_mul, ← key h t p hp, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have := hbx i hi
    rw [Nat.cast_add, Nat.cast_mul (t * (t + 1)), Nat.cast_pow]
    change ((b i : ℕ) : ZMod (p ^ 5)) + y = _
    linear_combination (-y) * this
  have hF0 := hF 0
  have hF1 := hF 1
  have hF2 := hF 2
  simp only [zero_mul, zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_zero,
    zero_pow (two_ne_zero), add_zero] at hF0
  have e6 : ((2 * (2 + 1) : ℕ) : ZMod (p ^ 5)) = 6 := by norm_num
  have e2' : ((1 * (1 + 1) : ℕ) : ZMod (p ^ 5)) = 2 := by norm_num
  rw [e6] at hF2
  rw [e2'] at hF1
  have hunit : IsUnit (((2 * h).factorial : ℕ) : ZMod (p ^ 5)) := by
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right 5 ?_
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (by
      rw [Nat.Prime.dvd_factorial hpp]; omega)))
  apply hunit.mul_right_eq_zero.mp
  linear_combination hF2 - 3 * hF1 + 2 * hF0 + (24 * B) * hpe2

end A357509Aux

theorem solution : type_of% @_root_.OeisA357509.a_prime_supercongruence := by
  intro p hp h7
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := hp.odd_of_ne_two (by omega)
  have hm := A357509Aux.main p h hp h7 hh
  have hc : ∀ t : ℕ, ((t + 1) * p).choose p = (t + 1) * (t * p + 2 * h).choose (2 * h) := by
    intro t
    have := Nat.add_one_mul_choose_eq (t * p + 2 * h) (2 * h)
    have e1 : t * p + 2 * h + 1 = (t + 1) * p := by rw [add_mul]; omega
    have e2 : 2 * h + 1 = p := hh.symm
    rw [e1, e2] at this
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← this]
    ring
  have c3 := hc 2
  have c2 := hc 1
  norm_num only at c3 c2
  rw [OeisA357509.a_1, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  unfold OeisA357509.a
  rw [c3, c2]
  push_cast
  linear_combination 6 * hm
