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

import Blackdrome.Statements.OEIS_A196523_1
public import Blackdrome.Statements.OEIS_A196523_1

open PowerSeries OeisA196523

namespace BdrSol

variable {R : Type*} [CommRing R]

noncomputable def icomp (A : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | k + 1 => A.subst (icomp A k)

lemma cmp_const (A : PowerSeries R) (hA : constantCoeff A = 0) :
    ∀ k, constantCoeff (icomp A k) = 0
  | 0 => by simp [icomp]
  | k + 1 => by
    have ih := cmp_const A hA k
    exact PowerSeries.constantCoeff_subst_eq_zero ih A hA

lemma agree_subst (n : ℕ) (A B f g : PowerSeries R)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hAB : X ^ n ∣ A - B) (hfg : X ^ n ∣ f - g) :
    X ^ n ∣ A.subst f - B.subst g := by
  have sf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have sg : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h1 : X ^ n ∣ A.subst f - B.subst f := by
    obtain ⟨C, hC⟩ := hAB
    have : A.subst f - B.subst f = f ^ n * C.subst f := by
      rw [← coe_substAlgHom sf, ← map_sub, hC, map_mul, map_pow, substAlgHom_X]
    rw [this]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) n) _
  have h2 : X ^ n ∣ B.subst f - B.subst g := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_subst' sf, coeff_subst' sg, sub_eq_zero]
    apply finsum_congr
    intro d
    have : X ^ n ∣ f ^ d - g ^ d := hfg.trans (sub_dvd_pow_sub_pow f g d)
    have := X_pow_dvd_iff.mp this m hm
    rw [map_sub, sub_eq_zero] at this
    rw [this]
  have := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at this

lemma agree_cmp (n : ℕ) (A B : PowerSeries R)
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) (hAB : X ^ n ∣ A - B) :
    ∀ k, X ^ n ∣ icomp A k - icomp B k
  | 0 => by simp [icomp]
  | k + 1 => agree_subst n A B _ _ (cmp_const A hA k) (cmp_const B hB k) hAB
      (agree_cmp n A B hA hB hAB k)

lemma uniq (A B : PowerSeries R)
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0)
    (eA : A = X + X * icomp A 4) (eB : B = X + X * icomp B 4) : ∀ n, X ^ n ∣ A - B
  | 0 => by simp
  | n + 1 => by
    have ih := uniq A B hA hB eA eB n
    have h := agree_cmp n A B hA hB ih 4
    have e : A - B = X * (icomp A 4 - icomp B 4) := by
      conv_lhs => rw [eA, eB]
      ring
    rw [e, pow_succ']
    exact mul_dvd_mul_left X h

lemma cmp_geom (G : PowerSeries R) (hG : constantCoeff G = 0) (e : G * (1 - X) = X) :
    ∀ k : ℕ, icomp G k * (1 - (k : PowerSeries R) * X) = X
  | 0 => by simp [icomp]
  | k + 1 => by
    have ih := cmp_geom G hG e k
    have sh : HasSubst (icomp G k) := HasSubst.of_constantCoeff_zero' (cmp_const G hG k)
    have hs := congrArg (substAlgHom sh) e
    rw [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hs
    change icomp G (k+1) * (1 - icomp G k) = icomp G k at hs
    push_cast
    linear_combination (1 - (k : PowerSeries R) * X) * hs + (icomp G (k+1) + 1) * ih

end BdrSol

open BdrSol

public theorem solution : type_of% @_root_.OeisA196523.coeff_mod := by
  intro A hA n hn
  let φ := Int.castRingHom (ZMod 3)
  have hc : ∀ k, PowerSeries.map φ (comp A k) = icomp (PowerSeries.map φ A) k := by
    intro k
    induction k with
    | zero => simp [comp, icomp]
    | succ k ih =>
      have h0 : constantCoeff (comp A k) = 0 := by
        have : ∀ j, constantCoeff (comp A j) = 0 := by
          intro j
          induction j with
          | zero => simp [comp]
          | succ j ihj => exact PowerSeries.constantCoeff_subst_eq_zero ihj A hA.1
        exact this k
      have sh : HasSubst (comp A k) := HasSubst.of_constantCoeff_zero' h0
      simp only [comp, icomp]
      rw [← ih]
      exact PowerSeries.map_subst sh (h := φ) A
  set B := PowerSeries.map φ A with hBdef
  have hB0 : constantCoeff B = 0 := by
    rw [hBdef, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hA.1, map_zero]
  have eB : B = X + X * icomp B 4 := by
    have := congrArg (PowerSeries.map φ) hA.2
    rwa [map_add, map_mul, map_X, hc] at this
  let G : PowerSeries (ZMod 3) := X * PowerSeries.mk 1
  have hG0 : constantCoeff G = 0 := by simp [G]
  have eG : G * (1 - X) = X := by
    simp only [G]
    rw [mul_assoc, mk_one_mul_one_sub_eq_one, mul_one]
  have h4 : icomp G 4 = G := by
    have h := cmp_geom G hG0 eG 4
    have h3 : ((4 : ℕ) : PowerSeries (ZMod 3)) = 1 := by
      have : ((4 : ℕ) : ZMod 3) = 1 := by decide
      rw [← map_natCast (C (R := ZMod 3)), this, map_one]
    rw [h3, one_mul] at h
    have u : (1 - X : PowerSeries (ZMod 3)) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp at this
    have hu : IsUnit (1 - X : PowerSeries (ZMod 3)) :=
      IsUnit.of_mul_eq_one_right _ (mk_one_mul_one_sub_eq_one (ZMod 3))
    exact hu.mul_right_cancel (h.trans eG.symm)
  have eG' : G = X + X * icomp G 4 := by
    rw [h4]
    linear_combination eG
  have hd := uniq B G hB0 hG0 eB eG' (n+1)
  have := X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at this
  have hGn : coeff n G = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [G, coeff_succ_X_mul]
  rw [hGn, hBdef, coeff_map] at this
  refine (ZMod.intCast_eq_intCast_iff _ _ 3).mp ?_
  simpa [φ] using this
