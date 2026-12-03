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
import Blackdrome.Statements.OEIS_A225611_1

namespace Det6Sol

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma sum_cube_sub (hneg : quadraticChar F (-1) = -1) :
    ∑ v : F, quadraticChar F (v ^ 3 - v) = 0 := by
  have h : ∑ v : F, quadraticChar F (v ^ 3 - v) = ∑ v : F, quadraticChar F ((-v) ^ 3 - (-v)) :=
    (Fintype.sum_equiv (Equiv.neg F) _ _ (fun v => rfl)).symm
  have h2 : ∀ v : F, quadraticChar F ((-v) ^ 3 - (-v)) = - quadraticChar F (v ^ 3 - v) := by
    intro v
    have : (-v) ^ 3 - (-v) = (-1) * (v ^ 3 - v) := by ring
    rw [this, map_mul, hneg]; ring
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

lemma sum_shift (hF : ringChar F ≠ 2) (c : F) : ∑ u : F, quadraticChar F (u + c) = 0 := by
  rw [Fintype.sum_equiv (Equiv.addRight c) (fun u => quadraticChar F (u + c))
    (fun u => quadraticChar F u) (fun u => rfl)]
  exact quadraticChar_sum_zero hF

lemma two_ne (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := Ring.two_ne_zero hF

lemma sq_mul (a b : F) (ha : a ≠ 0) : quadraticChar F (a ^ 2 * b) = quadraticChar F b := by
  rw [map_mul, quadraticChar_sq_one' ha, one_mul]

lemma sum_C (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) :
    ∑ u : F, quadraticChar F (u + 6) * quadraticChar F (u ^ 2 - 4) = 0 := by
  have h2 := two_ne hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  let e : F ≃ F := (Equiv.mulLeft₀ (4 : F) h4).trans (Equiv.subRight 2)
  rw [← Fintype.sum_equiv e (fun v => quadraticChar F (v ^ 3 - v)) _ ?_]
  · exact sum_cube_sub hneg
  intro v
  simp only [e, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply]
  rw [← map_mul]
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have : (4 * v - 2 + 6) * ((4 * v - 2) ^ 2 - 4) = (8 : F) ^ 2 * (v ^ 3 - v) := by ring
  rw [this, sq_mul _ _ h8]

lemma sum_pairs (hF : ringChar F ≠ 2) :
    ∑ t ∈ univ.filter (fun t : F => t ≠ 0), quadraticChar F (t + t⁻¹ + 6)
      = ∑ u : F, quadraticChar F (u + 6) * (1 + quadraticChar F (u ^ 2 - 4)) := by
  have h2 := two_ne hF
  have hc : ∀ u : F, (1 + quadraticChar F (u ^ 2 - 4)) =
      ((univ.filter (fun s : F => s ^ 2 = u ^ 2 - 4)).card : ℤ) := by
    intro u
    rw [add_comm, ← quadraticChar_card_sqrts hF]
    congr 2
    ext s; simp
  simp_rw [hc]
  have : ∀ u : F, quadraticChar F (u + 6) * ((univ.filter (fun s : F => s ^ 2 = u ^ 2 - 4)).card : ℤ)
      = ∑ s ∈ univ.filter (fun s : F => s ^ 2 = u ^ 2 - 4), quadraticChar F (u + 6) := by
    intro u; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [this]
  rw [← Finset.sum_finset_product' (univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 2 - 4))
    univ (fun u => univ.filter (fun s : F => s ^ 2 = u ^ 2 - 4))
    (by intro p; simp) (f := fun u _ => quadraticChar F (u + 6))]
  refine Finset.sum_nbij' (fun t => (t + t⁻¹, t - t⁻¹)) (fun p => (p.1 + p.2) / 2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    field_simp; ring
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    intro h0
    have : p.1 = -p.2 := by
      field_simp at h0; linear_combination h0
    rw [this] at hp
    have : (4 : F) = 0 := by linear_combination hp
    exact h2 (mul_self_eq_zero.mp (by linear_combination this))
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    simp only
    field_simp; ring
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hne : p.1 + p.2 ≠ 0 := by
      intro h0
      have : p.1 = -p.2 := by linear_combination h0
      rw [this] at hp
      have : (4 : F) = 0 := by linear_combination hp
      exact h2 (mul_self_eq_zero.mp (by linear_combination this))
    have hsum : p.1 ^ 2 - p.2 ^ 2 = 4 := by linear_combination -hp
    ext
    · simp only
      field_simp
      linear_combination (-1 : F) * hsum
    · simp only
      field_simp
      linear_combination hsum
  · intro t ht
    rfl

lemma sum_S (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) :
    ∑ t : F, quadraticChar F (t * (t ^ 2 + 6 * t + 1)) = 0 := by
  rw [← Finset.sum_filter_of_ne (p := fun t : F => t ≠ 0) (fun t _ h => by rintro rfl; simp at h)]
  rw [Finset.sum_congr rfl (g := fun t => quadraticChar F (t + t⁻¹ + 6))]
  · rw [sum_pairs hF]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_shift hF, sum_C hF hneg, add_zero]
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have : t * (t ^ 2 + 6 * t + 1) = t ^ 2 * (t + t⁻¹ + 6) := by field_simp; ring
    rw [this, sq_mul _ _ ht]

lemma row_zero (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) (x : F) (hx : x ≠ 0) :
    ∑ y : F, quadraticChar F (x ^ 2 + 6 * x * y + y ^ 2) * quadraticChar F y = 0 := by
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ x hx)
    (fun t => quadraticChar F x * quadraticChar F (t * (t ^ 2 + 6 * t + 1))) _ ?_]
  · rw [← Finset.mul_sum, sum_S hF hneg, mul_zero]
  intro t
  simp only [Equiv.mulLeft₀_apply]
  rw [← map_mul, ← map_mul]
  have : (x ^ 2 + 6 * x * (x * t) + (x * t) ^ 2) * (x * t) = x ^ 2 * (x * (t * (t ^ 2 + 6 * t + 1))) := by
    ring
  rw [this, sq_mul _ _ hx]

end Det6Sol

namespace Det6Sol
open Finset

lemma leg_eq (p : ℕ) [Fact p.Prime] (a : ℤ) :
    OeisA225611.leg p a = quadraticChar (ZMod p) (a : ZMod p) := by
  unfold OeisA225611.leg
  have key : (∃ x ∈ Finset.range p, ((x : ℤ) ^ 2 - a) % (p : ℤ) = 0) ↔ IsSquare (a : ZMod p) := by
    constructor
    · rintro ⟨x, -, hx⟩
      have h1 : (((x : ℤ) ^ 2 - a : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero hx)
      push_cast at h1
      exact ⟨(x : ZMod p), by rw [← sq]; linear_combination -h1⟩
    · rintro ⟨r, hr⟩
      refine ⟨r.val, Finset.mem_range.mpr (ZMod.val_lt r), Int.emod_emod_of_dvd _ (dvd_refl _) ▸ ?_⟩
      apply Int.emod_eq_zero_of_dvd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val, hr]; ring
  split_ifs with h1 h2
  · have : (a : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h1)
    rw [this]; simp
  · have ha : (a : ZMod p) ≠ 0 := by
      intro h0; exact h1 (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
    rw [quadraticChar_apply, quadraticCharFun, if_neg ha, if_pos (key.mp h2)]
  · have ha : (a : ZMod p) ≠ 0 := by
      intro h0; exact h1 (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
    rw [quadraticChar_apply, quadraticCharFun, if_neg ha, if_neg (fun h => h2 (key.mpr h))]

lemma sum_zmod (p : ℕ) [NeZero p] (g : ZMod p → ℤ) :
    ∑ y : ZMod p, g y = ∑ n ∈ range p, g (n : ZMod p) := by
  refine Finset.sum_bij' (fun y _ => y.val) (fun n _ => (n : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro n _; exact mem_univ _
  · intro y _; exact ZMod.natCast_zmod_val y
  · intro n hn; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
  · intro y _; rw [ZMod.natCast_zmod_val]

lemma sum_fin_pred (p : ℕ) [NeZero p] (g : ZMod p → ℤ) (h0 : g 0 = 0) :
    ∑ j : Fin (p - 1), g (((j : ℕ) : ZMod p) + 1) = ∑ y : ZMod p, g y := by
  rw [sum_zmod, Fin.sum_univ_eq_sum_range (fun n => g ((n : ZMod p) + 1))]
  have hp : p = (p - 1) + 1 := by have := NeZero.ne p; omega
  rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp], Finset.sum_range_succ']
  simp [h0]

theorem main (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : OeisA225611.det6 p = 0 := by
  have := Fact.mk hp
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.card]; exact ZMod.χ₄_nat_three_mod_four h
  have hp3 : 3 ≤ p := by omega
  unfold OeisA225611.det6
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => quadraticChar (ZMod p) (((j : ℕ) : ZMod p) + 1), ?_, ?_⟩
  · intro hv
    have := congrFun hv ⟨0, by omega⟩
    simp at this
  · funext i
    simp only [Matrix.mulVec, dotProduct, OeisA225611.M1, Matrix.of_apply, leg_eq, Pi.zero_apply]
    push_cast
    have hx : ((i : ℕ) : ZMod p) + 1 ≠ 0 := by
      have : ((i : ℕ) : ZMod p) + 1 = (((i : ℕ) + 1 : ℕ) : ZMod p) := by push_cast; rfl
      rw [this, Ne]
      first | rw [ZMod.natCast_eq_zero_iff_dvd] | rw [ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      have := i.isLt
      omega
    rw [sum_fin_pred p (fun y => quadraticChar (ZMod p) ((((i : ℕ) : ZMod p) + 1) ^ 2 +
      6 * (((i : ℕ) : ZMod p) + 1) * y + 1 * y ^ 2) * quadraticChar (ZMod p) y) (by simp)]
    simp only [one_mul]
    exact row_zero hF hneg _ hx

end Det6Sol

theorem solution : type_of% @_root_.OeisA225611.det6_eq_zero := by
  exact Det6Sol.main
