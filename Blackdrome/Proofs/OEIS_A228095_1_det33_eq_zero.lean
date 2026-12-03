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
module

public import Blackdrome.Statements.OEIS_A228095_1
import Blackdrome.Statements.OEIS_A228095_1

open OeisA228095

lemma leg_eq_quadraticChar (p : ℕ) [Fact p.Prime] (a : ℤ) :
    leg p a = quadraticChar (ZMod p) (a : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h0 : a % (p : ℤ) = 0 ↔ (a : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  have h1 : (∃ x ∈ Finset.range p, ((x : ℤ) ^ 2 - a) % (p : ℤ) = 0) ↔ IsSquare (a : ZMod p) := by
    constructor
    · rintro ⟨x, -, hx⟩
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      push_cast at hx
      refine ⟨(x : ZMod p), ?_⟩
      rw [← sq]
      exact (sub_eq_zero.mp hx).symm
    · rintro ⟨y, hy⟩
      refine ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hy, sq, sub_self]
  unfold leg
  rw [quadraticChar_apply, quadraticCharFun]
  simp only [h0, h1]

lemma key_sum (p : ℕ) [Fact p.Prime] (h : p % 6 = 5) (x : ZMod p) :
    ∑ j : ZMod p, quadraticChar (ZMod p) (x ^ 2 + 3 * x * j + 3 * j ^ 2)
      * quadraticChar (ZMod p) j = 0 := by
  set χ := quadraticChar (ZMod p) with hχ
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hsum : ∑ j : ZMod p, χ j = 0 := quadraticChar_sum_zero hchar
  have hsq : ∀ y : ZMod p, y ≠ 0 → χ (y ^ 2) = 1 := fun y hy =>
    quadraticChar_sq_one' hy
  by_cases hx : x = 0
  · subst hx
    have : ∀ j : ZMod p, χ (0 ^ 2 + 3 * 0 * j + 3 * j ^ 2) * χ j = χ 3 * χ j := by
      intro j
      have e : (0 : ZMod p) ^ 2 + 3 * 0 * j + 3 * j ^ 2 = 3 * j ^ 2 := by ring
      rw [e, map_mul]
      by_cases hj : j = 0
      · subst hj; simp [MulChar.map_zero]
      · rw [hsq j hj, mul_one]
    simp only [this]
    rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)]
    have step1 : ∀ s : ZMod p,
        χ (x ^ 2 + 3 * x * (x * s) + 3 * (x * s) ^ 2) * χ (x * s)
          = χ x * χ (s * (3 * s ^ 2 + 3 * s + 1)) := by
      intro s
      have e : x ^ 2 + 3 * x * (x * s) + 3 * (x * s) ^ 2 = x ^ 2 * (3 * s ^ 2 + 3 * s + 1) := by
        ring
      rw [e, map_mul, hsq x hx, one_mul, map_mul, map_mul]
      ring
    simp only [Equiv.mulLeft₀_apply, step1]
    rw [← Finset.mul_sum]
    have : ∑ s : ZMod p, χ (s * (3 * s ^ 2 + 3 * s + 1)) = 0 := by
      rw [← Equiv.sum_comp (Equiv.inv (ZMod p))]
      have step2 : ∀ t : ZMod p,
          χ (t⁻¹ * (3 * t⁻¹ ^ 2 + 3 * t⁻¹ + 1)) = χ ((t + 1) ^ 3 - 1) := by
        intro t
        by_cases ht : t = 0
        · subst ht; simp
        · have e : t⁻¹ * (3 * t⁻¹ ^ 2 + 3 * t⁻¹ + 1)
              = ((t + 1) ^ 3 - 1) * (t⁻¹ ^ 2) ^ 2 := by
            field_simp
            ring
          rw [e, map_mul, hsq _ (pow_ne_zero _ (inv_ne_zero ht)), mul_one]
      simp only [Equiv.inv_apply, step2]
      have cube_inj : Function.Injective (fun y : ZMod p => y ^ 3) := by
        have hinv : Function.LeftInverse (fun y : ZMod p => y ^ (4 * (p / 6) + 3))
            (fun y : ZMod p => y ^ 3) := by
          intro y
          have e : 3 * (4 * (p / 6) + 3) = p + (p - 1) := by omega
          simp only
          rw [← pow_mul, e, pow_add, ZMod.pow_card, ← pow_succ']
          have e2 : p - 1 + 1 = p := by omega
          rw [e2, ZMod.pow_card]
        exact hinv.injective
      have inj : Function.Injective (fun t : ZMod p => (t + 1) ^ 3 - 1) := by
        intro a b hab
        have := cube_inj (sub_left_injective hab)
        exact add_right_cancel this
      have bij := Finite.injective_iff_bijective.mp inj
      rw [← hsum]
      exact Equiv.sum_comp (Equiv.ofBijective _ bij) (fun u => χ u)
    rw [this, mul_zero]

public theorem solution : type_of% @_root_.OeisA228095.det33_eq_zero := by
  intro p hp h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  unfold det33
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  let v : Fin (n + 1) → ℤ := fun j => quadraticChar (ZMod (n + 1)) (j : ZMod (n + 1))
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have h1 := congrFun hv (1 : ZMod (n + 1))
    have h2 : v (1 : ZMod (n + 1)) = 1 := by
      show quadraticChar (ZMod (n + 1)) (1 : ZMod (n + 1)) = 1
      exact map_one _
    rw [h2] at h1
    exact one_ne_zero h1
  · funext i
    have hcast : ∀ k : Fin (n + 1), (((k : ℕ)) : ZMod (n + 1)) = (k : ZMod (n + 1)) :=
      fun k => Fin.cast_val_eq_self k
    have := key_sum (n + 1) h (i : ZMod (n + 1))
    refine Eq.trans ?_ this
    show ∑ j : Fin (n + 1), M0 (n + 1) 3 3 i j * v j = _
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show leg (n + 1) _ * _ = _
    rw [leg_eq_quadraticChar]
    push_cast
    rw [hcast i, hcast j]
