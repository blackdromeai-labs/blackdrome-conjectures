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

namespace BdrA227553

lemma bdA_a_eq (n : ℕ) [NeZero n] :
    OeisA227553.a n =
      (univ.filter (fun t : ZMod n × ZMod n × ZMod n =>
        t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1)).card := by
  unfold OeisA227553.a
  have key : ∀ x y z : ℕ, ((n : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2 - (z : ℤ) ^ 2 - 1) ↔
      ((x : ZMod n) ^ 2 - (y : ZMod n) ^ 2 - (z : ZMod n) ^ 2 = 1) := by
    intro x y z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
  refine Finset.card_bij' (fun t _ => ((t.1 : ZMod n), (t.2.1 : ZMod n), (t.2.2 : ZMod n)))
    (fun t _ => (t.1.val, t.2.1.val, t.2.2.val)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact (key _ _ _).1 ht.2
  · intro t ht
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_range] at ht ⊢
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩, (key _ _ _).2 ?_⟩
    simpa only [ZMod.natCast_zmod_val] using ht
  · intro t ht
    simp only [mem_filter, mem_product, mem_range] at ht
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := ht
    simp only [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2, ZMod.val_natCast_of_lt h3]
  · intro t _
    simp only [ZMod.natCast_zmod_val]

section ring
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

def bdAM (c : R) : ℕ := (univ.filter (fun w : R × R => w.1 * w.2 = c)).card

lemma bdA_count_eq_sum (i h : R) (hi : i ^ 2 = -1) (hh : 2 * h = 1) :
    (univ.filter (fun t : R × R × R => t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1)).card
      = ∑ x : R, bdAM (x ^ 2 - 1) := by
  have h1 : (univ.filter (fun t : R × R × R => t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1)).card
      = (univ.filter (fun t : R × R × R => t.2.1 * t.2.2 = t.1 ^ 2 - 1)).card := by
    refine Finset.card_bij' (fun t _ => (t.1, t.2.1 + i * t.2.2, t.2.1 - i * t.2.2))
      (fun t _ => (t.1, h * (t.2.1 + t.2.2), -(i * h * (t.2.1 - t.2.2)))) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      linear_combination -ht - t.2.2 ^ 2 * hi
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      have e : (h * (t.2.1 + t.2.2)) ^ 2 + (-(i * h * (t.2.1 - t.2.2))) ^ 2
          = t.2.1 * t.2.2 := by
        linear_combination (h ^ 2 * (t.2.1 - t.2.2) ^ 2) * hi
          + (t.2.1 * t.2.2 * (2 * h + 1)) * hh
      linear_combination -e - ht
    · rintro ⟨x, y, z⟩ _
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show h * (y + i * z + (y - i * z)) = y
        linear_combination y * hh
      · show -(i * h * (y + i * z - (y - i * z))) = z
        linear_combination (-(2 * h * z)) * hi + z * hh
    · rintro ⟨x, u, v⟩ _
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show h * (u + v) + i * -(i * h * (u - v)) = u
        linear_combination (-(h * (u - v))) * hi + u * hh
      · show h * (u + v) - i * -(i * h * (u - v)) = v
        linear_combination (h * (u - v)) * hi + v * hh
  rw [h1, card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [bdAM, card_filter]

lemma bdA_M_unit_mul (w : Rˣ) (c : R) : bdAM ((w : R) * c) = bdAM c := by
  unfold bdAM
  refine Finset.card_bij' (fun t _ => (((w⁻¹ : Rˣ) : R) * t.1, t.2))
    (fun t _ => ((w : R) * t.1, t.2)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    rw [mul_assoc, ht, Units.inv_mul_cancel_left]
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    rw [mul_assoc, ht]
  · intro t _
    simp
  · intro t _
    simp

lemma bdA_sum_M : ∑ c : R, bdAM c = Fintype.card R * Fintype.card R := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun w : R × R => w.1 * w.2)
    (s := univ) (t := univ) (by simp)
  rw [card_univ, Fintype.card_prod] at this
  exact this.symm

end ring

end BdrA227553

open BdrA227553 in
theorem solution : type_of% @_root_.OeisA227553.a_prime_pow_one_mod_four := by
  intro p s hp h4 hs
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega

  obtain ⟨i, hi⟩ : ∃ i : ZMod (p ^ s), i ^ 2 = -1 := by
    obtain ⟨g, hg⟩ : IsSquare (-1 : ZMod p) :=
      ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
    have h1 : (p : ℤ) ∣ (g.val : ℤ) ^ 2 - (-1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hg]
      ring
    have h2 := dvd_sub_pow_of_dvd_sub h1 (s - 1)
    have hodd : Odd (p ^ (s - 1)) := (hp.odd_of_ne_two (by omega)).pow
    rw [Nat.sub_add_cancel hs, hodd.neg_one_pow] at h2
    refine ⟨(g.val : ZMod (p ^ s)) ^ (p ^ (s - 1)), ?_⟩
    have h3 : (((g.val : ℤ) ^ 2) ^ (p ^ (s - 1)) - (-1) : ZMod (p ^ s)) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).2
        (show ((p ^ s : ℕ) : ℤ) ∣ ((g.val : ℤ) ^ 2) ^ (p ^ (s - 1)) - (-1) by
          push_cast at h2 ⊢; exact h2)
      push_cast at this ⊢
      exact this
    push_cast at h3
    rw [← pow_mul, mul_comm, pow_mul]
    linear_combination h3
  obtain ⟨half, hhalf⟩ : ∃ h : ZMod (p ^ s), 2 * h = 1 := by
    have hc : Nat.Coprime 2 (p ^ s) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
    refine ⟨(((ZMod.unitOfCoprime 2 hc)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)), ?_⟩
    have := (ZMod.unitOfCoprime 2 hc).mul_inv
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  rw [bdA_a_eq, bdA_count_eq_sum i half hi hhalf]

  have hdvd : p ∣ p ^ s := dvd_pow_self p (by omega)
  let π : ZMod (p ^ s) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  have hunit : ∀ x : ZMod (p ^ s), IsUnit x ↔ π x ≠ 0 := by
    intro x
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
  set U := (univ.filter (fun x : ZMod (p ^ s) => π x ≠ 0)).card with hU
  have hUtot : U = p ^ (s - 1) * (p - 1) := by
    rw [← Nat.totient_prime_pow hp (by omega), ← ZMod.card_units_eq_totient, hU]
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (u : (ZMod (p ^ s))ˣ) _ => (u : ZMod (p ^ s))) ?_ ?_ ?_
    · intro u _
      simp only [mem_filter, mem_univ, true_and]
      exact (hunit _).1 u.isUnit
    · intro u _ v _ huv
      exact Units.ext huv
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨u, hu⟩ := (hunit x).2 hx
      exact ⟨u, mem_univ _, hu⟩
  have hMunit : ∀ c : ZMod (p ^ s), π c ≠ 0 → bdAM c = bdAM (1 : ZMod (p ^ s)) := by
    intro c hc
    obtain ⟨u, hu⟩ := (hunit c).2 hc
    rw [← hu, ← mul_one (u : ZMod (p ^ s)), bdA_M_unit_mul]
  have hM1 : bdAM (1 : ZMod (p ^ s)) = U := by
    rw [hU]
    unfold bdAM
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact (hunit _).1 (IsUnit.of_mul_eq_one _ hw)
    · intro v hv w hw hvw
      simp only [mem_filter, mem_univ, true_and] at hv hw
      refine Prod.ext hvw ?_
      calc v.2 = (w.1 * w.2) * v.2 := by rw [hw, one_mul]
        _ = (v.1 * v.2) * w.2 := by rw [hvw]; ring
        _ = w.2 := by rw [hv, one_mul]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨u, hu⟩ := (hunit x).2 hx
      refine ⟨(x, ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← hu, Units.mul_inv]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h11 : (1 : ZMod p) ≠ -1 := by
    intro e
    apply h2ne
    linear_combination e

  set Z := univ.filter (fun x : ZMod (p ^ s) => π x = 0) with hZ
  have hZU : Z.card + U = p ^ s := by
    rw [hZ, hU, Finset.card_filter_add_card_filter_not, card_univ, ZMod.card]
  have shift : ∀ c : ZMod (p ^ s), ∀ f : ZMod (p ^ s) → ℕ,
      ∑ x ∈ univ.filter (fun x => π x = π c), f (x - c) = ∑ t ∈ Z, f t := by
    intro c f
    refine Finset.sum_bij' (fun x _ => x - c) (fun t _ => t + c) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hZ, mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro t ht
      simp only [hZ, mem_filter, mem_univ, true_and] at ht ⊢
      rw [map_add, ht, zero_add]
    · intro x _; ring
    · intro t _; ring
    · intro x _; rfl
  set A := univ.filter (fun x : ZMod (p ^ s) => π x = π 1) with hA
  set B := univ.filter (fun x : ZMod (p ^ s) => π x = π (-1)) with hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [hA, hB, mem_filter, mem_univ, true_and, map_one, map_neg] at hxA hxB
    exact h11 (hxA.symm.trans hxB)
  have hSA : ∑ x ∈ A, bdAM (x ^ 2 - 1) = ∑ t ∈ Z, bdAM t := by
    rw [← shift 1 bdAM]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and, map_one] at hx
    have : π (x + 1) ≠ 0 := by
      rw [map_add, map_one, hx, one_add_one_eq_two]; exact h2ne
    obtain ⟨u, hu⟩ := (hunit _).2 this
    rw [show x ^ 2 - 1 = (u : ZMod (p ^ s)) * (x - 1) by rw [hu]; ring, bdA_M_unit_mul]
  have hSB : ∑ x ∈ B, bdAM (x ^ 2 - 1) = ∑ t ∈ Z, bdAM t := by
    rw [← shift (-1) bdAM]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and, map_neg, map_one] at hx
    have : π (x - 1) ≠ 0 := by
      rw [map_sub, map_one, hx]
      intro e
      apply h2ne
      linear_combination -e
    obtain ⟨u, hu⟩ := (hunit _).2 this
    rw [show x ^ 2 - 1 = (u : ZMod (p ^ s)) * (x - -1) by rw [hu]; ring, bdA_M_unit_mul]
  have hcardA : A.card = Z.card := by
    have := shift 1 (fun _ => 1)
    simpa only [← card_eq_sum_ones] using this
  have hcardB : B.card = Z.card := by
    have := shift (-1) (fun _ => 1)
    simpa only [← card_eq_sum_ones] using this
  set C := univ \ (A ∪ B) with hC
  have hCcard : C.card + (Z.card + Z.card) = p ^ s := by
    have := Finset.card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    rwa [card_union_of_disjoint hAB, hcardA, hcardB, card_univ, ZMod.card] at this
  have hSC : ∑ x ∈ C, bdAM (x ^ 2 - 1) = C.card * U := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [hC, hA, hB, mem_sdiff, mem_union, mem_filter, mem_univ, true_and, map_neg,
      map_one, not_or] at hx
    rw [hMunit, hM1]
    rw [map_sub, map_pow, map_one]
    intro e
    have : (π x - 1) * (π x + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h' | h'
    · exact hx.1 (sub_eq_zero.1 h')
    · exact hx.2 (eq_neg_of_add_eq_zero_left h')
  have htotal : ∑ x : ZMod (p ^ s), bdAM (x ^ 2 - 1) = C.card * U + 2 * ∑ t ∈ Z, bdAM t := by
    rw [← Finset.sum_sdiff (f := fun x : ZMod (p ^ s) => bdAM (x ^ 2 - 1)) (subset_univ (A ∪ B)),
      ← hC, sum_union hAB, hSA, hSB, hSC, two_mul]
  have hK : ∑ t ∈ Z, bdAM t + U * U = p ^ s * p ^ s := by
    have h1 : ∑ t ∈ univ.filter (fun x : ZMod (p ^ s) => π x ≠ 0), bdAM t = U * U := by
      rw [Finset.sum_congr rfl (g := fun _ => U), sum_const, smul_eq_mul, ← hU]
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [hMunit x hx, hM1]
    rw [← h1, hZ, Finset.sum_filter_add_sum_filter_not, bdA_sum_M, ZMod.card]

  rw [htotal]
  obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hn : p ^ s = p ^ m * (r + 2) := by rw [hm, pow_succ, ← hr]
  have hU' : U = p ^ m * (r + 1) := by
    rw [hUtot]
    congr 2
    · omega
    · omega
  have hZ' : Z.card = p ^ m := by
    have e : Z.card + U = p ^ m * (r + 1) + p ^ m := hZU.trans (hn.trans (by ring))
    rw [hU'] at e
    omega
  have hC' : C.card = p ^ m * r := by
    have e : C.card + (Z.card + Z.card) = p ^ m * r + (p ^ m + p ^ m) :=
      hCcard.trans (hn.trans (by ring))
    rw [hZ'] at e
    omega
  have hK' : ∑ t ∈ Z, bdAM t = p ^ m * p ^ m * (2 * r + 3) := by
    have e : ∑ t ∈ Z, bdAM t + U * U = p ^ m * p ^ m * (2 * r + 3) + U * U :=
      hK.trans (by rw [hn, hU']; ring)
    omega
  rw [hC', hK', hU', show 2 * s - 1 = m + m + 1 by omega, pow_succ, pow_add,
    show p ^ m * p ^ m * p = p ^ m * p ^ m * (r + 2) by rw [← hr],
    show p + 1 = r + 3 by omega]
  ring
