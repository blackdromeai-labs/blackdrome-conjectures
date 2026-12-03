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
import Blackdrome.Statements.OEIS_A378575_1

open PowerSeries OeisA378575

namespace BdrSol

variable {R : Type*} [CommRing R]

noncomputable def it (A : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | k + 1 => A.subst (it A k)

lemma it_const (A : PowerSeries R) (hA : constantCoeff A = 0) (k : ℕ) :
    constantCoeff (it A k) = 0 := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    exact PowerSeries.constantCoeff_subst_eq_zero ih A hA

lemma hs {a : PowerSeries R} (ha : constantCoeff a = 0) : HasSubst a :=
  HasSubst.of_constantCoeff_zero' ha

lemma dvd_subst_arg (F a b : PowerSeries R) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (m : ℕ) (h : X ^ m ∣ a - b) :
    X ^ m ∣ F.subst a - F.subst b := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_subst' (hs ha), coeff_subst' (hs hb), sub_eq_zero]
  apply finsum_congr
  intro d
  have h2 : X ^ m ∣ a ^ d - b ^ d := h.trans (sub_dvd_pow_sub_pow a b d)
  have h3 := X_pow_dvd_iff.1 h2 n hn
  rw [map_sub, sub_eq_zero] at h3
  rw [h3]

lemma dvd_subst_fun (F b : PowerSeries R) (hb : constantCoeff b = 0) (m : ℕ)
    (h : X ^ m ∣ F) : X ^ m ∣ F.subst b := by
  obtain ⟨S, rfl⟩ := h
  rw [subst_mul (hs hb), subst_pow (hs hb), subst_X (hs hb)]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.2 hb) m) _

lemma dvd_it (P Q : PowerSeries R) (hP : constantCoeff P = 0) (hQ : constantCoeff Q = 0)
    (m : ℕ) (h : X ^ m ∣ P - Q) (k : ℕ) : X ^ m ∣ it P k - it Q k := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    have h1 := dvd_subst_arg P _ _ (it_const P hP k) (it_const Q hQ k) m ih
    have h2 := dvd_subst_fun (P - Q) _ (it_const Q hQ k) m h
    rw [subst_sub (hs (it_const Q hQ k))] at h2
    have := dvd_add h1 h2
    rw [sub_add_sub_cancel] at this
    exact this

noncomputable def G : PowerSeries (ZMod 4) := mk fun n => if n = 0 then 0 else 1

lemma G_const : constantCoeff G = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [G]

lemma G_eq : G * (1 - X) = X := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  rcases n with _ | n
  · simp [G]
  · rw [coeff_succ_mul_X]
    rcases n with _ | n
    · simp [G]
    · simp [G, coeff_X]

lemma it_G (k : ℕ) : it G k * (1 - (k : PowerSeries (ZMod 4)) * X) = X := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    have hk := hs (it_const G G_const k)
    have e : it G (k+1) * (1 - it G k) = it G k := by
      have := congrArg (fun F => PowerSeries.subst (it G k) F) G_eq
      beta_reduce at this
      rw [subst_mul hk, subst_sub hk, subst_X hk] at this
      have h1 : PowerSeries.subst (it G k) (1 : PowerSeries (ZMod 4)) = 1 := by
        rw [← coe_substAlgHom hk, map_one]
      rw [h1] at this
      exact this
    push_cast
    linear_combination (1 - (k : PowerSeries (ZMod 4)) * X) * e + (1 + it G (k+1)) * ih

lemma it_G5 : it G 5 = G := by
  have h := it_G 5
  have h5 : ((5 : ℕ) : PowerSeries (ZMod 4)) = 1 := by
    have : ((5 : ℕ) : ZMod 4) = 1 := by decide
    rw [← map_natCast (C : ZMod 4 →+* PowerSeries (ZMod 4)), this, map_one]
  rw [h5, one_mul] at h
  have hu : IsUnit (1 - X : PowerSeries (ZMod 4)) := by
    rw [isUnit_iff_constantCoeff]; simp
  exact hu.mul_right_cancel (h.trans G_eq.symm)

lemma unique (B : PowerSeries (ZMod 4)) (h0 : constantCoeff B = 0)
    (h : B = X + X * it B 5) : B = G := by
  have hG : G = X + X * it G 5 := by
    rw [it_G5]; linear_combination G_eq
  have key : ∀ m, X ^ m ∣ B - G := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : B - G = X * (it B 5 - it G 5) := by linear_combination h - hG
      rw [e, pow_succ']
      exact mul_dvd_mul_left X (dvd_it B G h0 G_const m ih 5)
  ext n
  have := X_pow_dvd_iff.1 (key (n+1)) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA378575.coeff_mod := by
  intro A hA n hn
  obtain ⟨h0, h⟩ := hA
  let f := Int.castRingHom (ZMod 4)
  have hc : ∀ k, constantCoeff (OeisA378575.comp A k) = 0 := by
    intro k
    induction k with
    | zero => simp [OeisA378575.comp]
    | succ k ih => exact PowerSeries.constantCoeff_subst_eq_zero ih A h0
  have hm : ∀ k, PowerSeries.map f (OeisA378575.comp A k) = BdrSol.it (PowerSeries.map f A) k := by
    intro k
    induction k with
    | zero => simp [OeisA378575.comp, BdrSol.it]
    | succ k ih =>
      simp only [OeisA378575.comp, BdrSol.it]
      rw [← ih]
      exact PowerSeries.map_subst (h := f) (BdrSol.hs (hc k)) A
  have hB : PowerSeries.map f A = BdrSol.G := by
    apply BdrSol.unique
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        h0, map_zero]
    · conv_lhs => rw [h]
      rw [map_add, map_mul, map_X, hm]
  have := congrArg (coeff n) hB
  rw [coeff_map] at this
  have hn0 : n ≠ 0 := by omega
  simp [BdrSol.G, hn0, f] at this
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).1 (by simpa using this)
