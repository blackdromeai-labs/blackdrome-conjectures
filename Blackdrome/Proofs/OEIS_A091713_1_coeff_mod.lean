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
import Blackdrome.Statements.OEIS_A091713_1

namespace BdrA091713

open PowerSeries

noncomputable def it {R : Type} [CommRing R] (A : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | k + 1 => A.subst (it A k)

theorem comp_eq_it (A : PowerSeries ℤ) (k : ℕ) : OeisA091713.comp A k = it A k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OeisA091713.comp, it, ih]

theorem it_cc {R : Type} [CommRing R] (A : PowerSeries R) (hA : constantCoeff A = 0) (k : ℕ) :
    constantCoeff (it A k) = 0 := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    simp only [it]
    exact constantCoeff_subst_eq_zero ih A hA

theorem it_map {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (A : PowerSeries R)
    (hA : constantCoeff A = 0) (k : ℕ) :
    (it A k).map h = it (A.map h) k := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    simp only [it]
    rw [← ih]
    exact map_subst (HasSubst.of_constantCoeff_zero' (it_cc A hA k)) A

theorem dvd_subst_left {R : Type} [CommRing R] (m : ℕ) (F G f : PowerSeries R)
    (hf : constantCoeff f = 0) (h : X ^ m ∣ F - G) : X ^ m ∣ F.subst f - G.subst f := by
  have ha := HasSubst.of_constantCoeff_zero' hf
  obtain ⟨H, hH⟩ := h
  rw [← subst_sub ha, hH, subst_mul ha, subst_pow ha, subst_X ha]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) m) _

theorem dvd_subst_right {R : Type} [CommRing R] (m : ℕ) (F f g : PowerSeries R)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : X ^ m ∣ f - g) :
    X ^ m ∣ F.subst f - F.subst g := by
  have ha := HasSubst.of_constantCoeff_zero' hf
  have hb := HasSubst.of_constantCoeff_zero' hg
  have hT : X ^ m ∣ F - (trunc m F : PowerSeries R) := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp [coeff_trunc, hi]
  obtain ⟨H, hH⟩ := hT
  have hF : F = (trunc m F : PowerSeries R) + X ^ m * H := by rw [← hH]; ring
  rw [hF, subst_add ha, subst_add hb, subst_mul ha, subst_mul hb, subst_pow ha, subst_pow hb,
    subst_X ha, subst_X hb, subst_coe ha, subst_coe hb]
  have h1 : f - g ∣ Polynomial.aeval f (trunc m F) - Polynomial.aeval g (trunc m F) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have h2 : X ^ m ∣ f ^ m := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) m
  have h3 : X ^ m ∣ g ^ m := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) m
  have e : Polynomial.aeval f (trunc m F) + f ^ m * subst f H -
      (Polynomial.aeval g (trunc m F) + g ^ m * subst g H) =
      (Polynomial.aeval f (trunc m F) - Polynomial.aeval g (trunc m F)) +
      f ^ m * subst f H - g ^ m * subst g H := by ring
  rw [e]
  exact dvd_sub (dvd_add (h.trans h1) (h2.mul_right _)) (h3.mul_right _)

theorem uniq {R : Type} [CommRing R] (B C : PowerSeries R) (hB0 : constantCoeff B = 0)
    (hC0 : constantCoeff C = 0) (hB : B = X + X * it B 3) (hC : C = X + X * it C 3) :
    B = C := by
  have key : ∀ m, X ^ m ∣ B - C := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hk : ∀ k, X ^ m ∣ it B k - it C k := by
        intro k
        induction k with
        | zero => simp [it]
        | succ k ihk =>
          simp only [it]
          have e : B.subst (it B k) - C.subst (it C k) =
              (B.subst (it B k) - C.subst (it B k)) + (C.subst (it B k) - C.subst (it C k)) := by
            ring
          rw [e]
          exact dvd_add (dvd_subst_left m B C _ (it_cc B hB0 k) ih)
            (dvd_subst_right m C _ _ (it_cc B hB0 k) (it_cc C hC0 k) ihk)
      have e : B - C = X * (it B 3 - it C 3) := by
        conv_lhs => rw [hB, hC]
        ring
      rw [e, pow_succ']
      exact mul_dvd_mul_left _ (hk 3)
  ext n
  have := X_pow_dvd_iff.mp (key (n + 1)) n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

noncomputable def U : PowerSeries (ZMod 2) := mk 1
noncomputable def Cs : PowerSeries (ZMod 2) := X * U

theorem hU : U * (1 - X) = 1 := mk_one_mul_one_sub_eq_one (ZMod 2)

theorem Cs_cc : constantCoeff Cs = 0 := by simp [Cs]

theorem two_eq : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : PowerSeries (ZMod 2)) = C (1 + 1 : ZMod 2) := by
    rw [map_add, map_one]; norm_num
  rw [h]
  rw [show (1 + 1 : ZMod 2) = 0 from rfl]
  simp

theorem Cs_subst_Cs : Cs.subst Cs = X := by
  have ha := HasSubst.of_constantCoeff_zero' Cs_cc
  have h1 : U.subst Cs * (1 - Cs) = 1 := by
    have := congrArg (fun F => F.subst Cs) hU
    rw [subst_mul ha, subst_sub ha, subst_X ha] at this
    have e1 : (1 : PowerSeries (ZMod 2)).subst Cs = 1 := by
      rw [← Polynomial.coe_one, subst_coe ha]
      simp
    rw [e1] at this
    exact this
  have h2 : (1 - X) * (1 - Cs) = 1 := by
    have : (1 - X) * (1 - Cs) = 1 - 2 * X + X * (1 - U * (1 - X)) := by
      simp only [Cs]; ring
    rw [this, hU, two_eq]; ring
  have h3 : U.subst Cs = 1 - X := by
    linear_combination (1 - X) * h1 - U.subst Cs * h2
  rw [show Cs.subst Cs = (X * U).subst Cs from rfl, subst_mul ha, subst_X ha, h3]
  simp only [Cs]
  rw [mul_assoc, hU, mul_one]

theorem it_Cs_3 : it Cs 3 = Cs := by
  simp only [it]
  rw [X_subst, Cs_subst_Cs, X_subst]

theorem Cs_spec : Cs = X + X * it Cs 3 := by
  rw [it_Cs_3]
  have := hU
  simp only [Cs]
  linear_combination X * this

theorem coeff_Cs (n : ℕ) (hn : 1 ≤ n) : coeff n Cs = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [Cs, U, coeff_succ_X_mul]

end BdrA091713

open PowerSeries BdrA091713 in
theorem solution : type_of% @_root_.OeisA091713.coeff_mod := by
  intro A hA n hn
  obtain ⟨h0, hs⟩ := hA
  let φ := Int.castRingHom (ZMod 2)
  have hB0 : constantCoeff (A.map φ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0]
    simp
  have hB : A.map φ = X + X * it (A.map φ) 3 := by
    rw [← it_map φ A h0, ← comp_eq_it]
    conv_lhs => rw [hs]
    simp
  have hBC := uniq _ _ hB0 Cs_cc hB Cs_spec
  have := congrArg (coeff n) hBC
  rw [coeff_map, coeff_Cs n hn] at this
  apply (ZMod.intCast_eq_intCast_iff (coeff n A) 1 2).mp
  simpa [φ] using this
