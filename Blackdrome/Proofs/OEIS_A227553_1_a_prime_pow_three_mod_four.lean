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
import Blackdrome.Statements.OEIS_A227553_1

open Finset

theorem bd_a_eq (n : ℕ) [NeZero n] :
    OeisA227553.a n = ((Finset.univ : Finset (ZMod n × ZMod n × ZMod n)).filter
      (fun t => t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1)).card := by
  unfold OeisA227553.a
  apply Finset.card_nbij' (fun t => ((t.1 : ZMod n), (t.2.1 : ZMod n), (t.2.2 : ZMod n)))
    (fun t => (t.1.val, t.2.1.val, t.2.2.val))
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr ht.2
    push_cast at this
    linear_combination this
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    linear_combination ht
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := ht
    simp [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2, ZMod.val_cast_of_lt h3]
  · intro t _
    simp

theorem bd_pair_count {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (w : R) (hw : 2 * w = 1) (c : Rˣ) :
    ((Finset.univ : Finset (R × R)).filter (fun t => t.1 ^ 2 - t.2 ^ 2 = (c : R))).card
      = Fintype.card Rˣ := by
  rw [← Finset.card_univ]
  have hc : (c : R) * ((c⁻¹ : Rˣ) : R) = 1 := by simp
  refine Finset.card_bij'
    (fun t ht => Units.mkOfMulEqOne (t.1 - t.2) ((t.1 + t.2) * ((c⁻¹ : Rˣ) : R)) (by
      have hS : t.1 ^ 2 - t.2 ^ 2 = (c : R) := by simpa using ht
      linear_combination ((c⁻¹ : Rˣ) : R) * hS + hc))
    (fun u _ => (w * ((u : R) + c * ((u⁻¹ : Rˣ) : R)), w * (c * ((u⁻¹ : Rˣ) : R) - u)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u _
    have huv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    linear_combination (c : R) * (2 * w + 1) * (u : R) * ((u⁻¹ : Rˣ) : R) * hw + (c : R) * huv
  · intro t ht
    have hS : t.1 ^ 2 - t.2 ^ 2 = (c : R) := by simpa using ht
    have hinv : (((Units.mkOfMulEqOne (t.1 - t.2) ((t.1 + t.2) * ((c⁻¹ : Rˣ) : R)) (by
        linear_combination ((c⁻¹ : Rˣ) : R) * hS + hc))⁻¹ : Rˣ) : R)
        = (t.1 + t.2) * ((c⁻¹ : Rˣ) : R) := rfl
    ext
    · simp only [hinv, Units.val_mkOfMulEqOne]
      linear_combination t.1 * hw + w * (t.1 + t.2) * hc
    · simp only [hinv, Units.val_mkOfMulEqOne]
      linear_combination t.2 * hw + w * (t.1 + t.2) * hc
  · intro u _
    ext
    simp only [Units.val_mkOfMulEqOne]
    linear_combination (u : R) * hw

theorem solution : type_of% @_root_.OeisA227553.a_prime_pow_three_mod_four := by
  intro p s hp h hs
  haveI := Fact.mk hp
  set q := p ^ s with hq
  have hq0 : 0 < q := pow_pos hp.pos s
  haveI : NeZero q := ⟨hq0.ne'⟩
  rw [bd_a_eq]

  have h2 : IsUnit ((2 : ℕ) : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_primes Nat.prime_two hp]
    omega
  obtain ⟨u2, hu2⟩ := h2
  have hw : (2 : ZMod q) * ((u2⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    have : ((2 : ℕ) : ZMod q) = 2 := by norm_num
    rw [← this, ← hu2]; simp

  have hunit : ∀ z : ZMod q, IsUnit (1 + z ^ 2) := by
    intro z
    have hz : (1 + z ^ 2) = ((1 + z.val ^ 2 : ℕ) : ZMod q) := by
      push_cast; simp
    rw [hz, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have : ((1 + z.val ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this
    have hsq : IsSquare (-1 : ZMod p) := ⟨(z.val : ZMod p), by linear_combination -this⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
    exact hsq h
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ z : ZMod q,
      ((Finset.univ.filter (fun t : ZMod q × ZMod q × ZMod q =>
        t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1)).filter (fun t => t.2.2 = z)).card
      = Fintype.card (ZMod q)ˣ := by
    intro z
    rw [← bd_pair_count _ hw (hunit z).unit]
    apply Finset.card_nbij' (fun t => (t.1, t.2.1)) (fun t => (t.1, t.2, z))
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at ht ⊢
      rw [IsUnit.unit_spec, ← ht.2]
      linear_combination ht.1
    · intro t ht
      have ht' : t.1 ^ 2 - t.2 ^ 2 = 1 + z ^ 2 := by rw [← IsUnit.unit_spec (hunit z)]; exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      linear_combination ht'
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at ht
      ext <;> simp [ht.2]
    · intro t _
      rfl
  rw [Finset.sum_congr rfl (fun z _ => hfib z), Finset.sum_const, Finset.card_univ,
    ZMod.card, ZMod.card_units_eq_totient, smul_eq_mul, hq,
    Nat.totient_prime_pow hp (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [this, Nat.add_sub_cancel]
  ring
