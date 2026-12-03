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
import Blackdrome.Statements.OEIS_A378576_1

open PowerSeries

namespace OeisA378576Sol

noncomputable def compR {R : Type} [CommRing R] (A : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | k + 1 => A.subst (compR A k)

lemma comp_eq (A : PowerSeries ℤ) (k : ℕ) : OeisA378576.comp A k = compR A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show A.subst (OeisA378576.comp A k) = A.subst (compR A k)
    rw [ih]

lemma cc_compR {R : Type} [CommRing R] (A : PowerSeries R) (hA : constantCoeff A = 0) (k : ℕ) :
    constantCoeff (compR A k) = 0 := by
  induction k with
  | zero => simp [compR]
  | succ k ih =>
    show constantCoeff (A.subst (compR A k)) = 0
    exact constantCoeff_subst_eq_zero ih A hA

lemma coeff_subst_congr {R : Type} [CommRing R] {n m : ℕ} (hm : m < n)
    {f f' H H' : PowerSeries R} (hH : constantCoeff H = 0) (hH' : constantCoeff H' = 0)
    (hf : X ^ n ∣ f - f') (hHd : X ^ n ∣ H - H') :
    coeff m (f.subst H) = coeff m (f'.subst H') := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hH),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hH')]
  apply finsum_congr
  intro d
  have h1 : coeff m (H ^ d) = coeff m (H' ^ d) := by
    have := X_pow_dvd_iff.mp (dvd_trans hHd (sub_dvd_pow_sub_pow H H' d)) m hm
    rwa [map_sub, sub_eq_zero] at this
  rw [h1]
  by_cases hd : d < n
  · have := X_pow_dvd_iff.mp hf d hd
    rw [map_sub, sub_eq_zero] at this
    rw [this]
  · have : coeff m (H' ^ d) = 0 := by
      have hX : (X : PowerSeries R) ∣ H' := X_dvd_iff.mpr hH'
      exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX d) m (by omega)
    simp [this]

lemma compR_congr {R : Type} [CommRing R] {n : ℕ} {B B' : PowerSeries R}
    (hB : constantCoeff B = 0) (hB' : constantCoeff B' = 0) (h : X ^ n ∣ B - B') (k : ℕ) :
    X ^ n ∣ compR B k - compR B' k := by
  induction k with
  | zero => simp [compR]
  | succ k ih =>
    show X ^ n ∣ B.subst (compR B k) - B'.subst (compR B' k)
    apply X_pow_dvd_iff.mpr
    intro m hm
    rw [map_sub, sub_eq_zero]
    exact coeff_subst_congr hm (cc_compR B hB k) (cc_compR B' hB' k) h ih

lemma step {R : Type} [CommRing R] {G H : PowerSeries R} (hG : (1 - X) * G = X)
    (hH : constantCoeff H = 0) (k : ℕ) (e2 : (1 - (k : PowerSeries R) * X) * H = X) :
    (1 - ((k + 1 : ℕ) : PowerSeries R) * X) * G.subst H = X := by
  have hs := HasSubst.of_constantCoeff_zero' hH
  have e1 : (1 - H) * G.subst H = H := by
    have := congrArg (substAlgHom hs) hG
    simpa [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] using this
  push_cast
  linear_combination (1 - (k : PowerSeries R) * X) * e1 + (1 + G.subst H) * e2

lemma compR_G {R : Type} [CommRing R] {G : PowerSeries R} (hG : (1 - X) * G = X)
    (hG0 : constantCoeff G = 0) (k : ℕ) :
    (1 - (k : PowerSeries R) * X) * compR G k = X := by
  induction k with
  | zero => simp [compR]
  | succ k ih => exact step hG (cc_compR G hG0 k) k ih

lemma map_compR (A : PowerSeries ℤ) (hA : constantCoeff A = 0) (k : ℕ) :
    (compR A k).map (Int.castRingHom (ZMod 5)) = compR (A.map (Int.castRingHom (ZMod 5))) k := by
  induction k with
  | zero => simp [compR]
  | succ k ih =>
    show (A.subst (compR A k)).map _ = (A.map _).subst (compR _ k)
    rw [map_subst (HasSubst.of_constantCoeff_zero' (cc_compR A hA k)), ← ih]
    rfl

theorem main (A : PowerSeries ℤ) (hA : OeisA378576.Spec A) (n : ℕ) (hn : 1 ≤ n) :
    coeff n A ≡ 1 [ZMOD 5] := by
  obtain ⟨hA0, hAe⟩ := hA
  set φ := Int.castRingHom (ZMod 5)
  set B := A.map φ with hBdef
  set G : PowerSeries (ZMod 5) := X * mk 1 with hGdef
  have hmk := mk_one_mul_one_sub_eq_one (ZMod 5)
  have hG : (1 - X) * G = X := by rw [hGdef]; linear_combination X * hmk
  have hG0 : constantCoeff G = 0 := by simp [hGdef]
  have hB0 : constantCoeff B = 0 := by
    rw [hBdef, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hA0, map_zero]
  have hBe : B = X + X * compR B 6 := by
    have := congrArg (PowerSeries.map φ) hAe
    rw [comp_eq] at this
    simp only [map_add, map_mul, map_X] at this
    rw [map_compR A hA0] at this
    exact this
  have h5 : (5 : PowerSeries (ZMod 5)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 5)) 5, show (OfNat.ofNat 5 : ZMod 5) = 0 from rfl, map_zero]
  have h6 : (1 - ((6 : ℕ) : PowerSeries (ZMod 5)) * X) * compR G 6 = X := compR_G hG hG0 6
  have hc6 : compR G 6 = G := by
    have h6' : (1 - X) * compR G 6 = X := by
      push_cast at h6
      linear_combination h6 + (X * compR G 6) * h5
    calc compR G 6 = mk 1 * ((1 - X) * compR G 6) := by linear_combination (-(compR G 6)) * hmk
      _ = G := by rw [h6', hGdef, mul_comm]
  have hGe : G = X + X * compR G 6 := by rw [hc6]; linear_combination hG
  have key : ∀ N, X ^ N ∣ B - G := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      apply X_pow_dvd_iff.mpr
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
      · exact X_pow_dvd_iff.mp ih m hm
      · rw [hm]
        rcases N with _ | j
        · simp [hB0, hG0]
        · rw [show B - G = X * (compR B 6 - compR G 6) by
            rw [mul_sub]; linear_combination hBe - hGe]
          rw [coeff_succ_X_mul]
          exact X_pow_dvd_iff.mp (compR_congr hB0 hG0 ih 6) j (by omega)
  have hc := X_pow_dvd_iff.mp (key (n + 1)) n (by omega)
  rw [map_sub, sub_eq_zero, hBdef, coeff_map, hGdef] at hc
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [coeff_succ_X_mul, coeff_mk] at hc
  have : ((coeff (j + 1) A : ℤ) : ZMod 5) = ((1 : ℤ) : ZMod 5) := by simpa [φ] using hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 5).mp this

end OeisA378576Sol

theorem solution : type_of% @_root_.OeisA378576.coeff_mod := by
  intro A hA n hn
  exact OeisA378576Sol.main A hA n hn
