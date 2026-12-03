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
import Blackdrome.Statements.OEIS_A393858_1

open PowerSeries

namespace BdrA393858

lemma coeff_subst_congr {R : Type*} [CommRing R] (F G G' : R⟦X⟧) (n : ℕ)
    (hG : constantCoeff G = 0) (hG' : constantCoeff G' = 0) (h : X ^ (n + 1) ∣ G - G') :
    coeff n (F.subst G) = coeff n (F.subst G') := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hG),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hG')]
  refine finsum_congr fun d => ?_
  obtain ⟨Q, hQ⟩ := h.trans (sub_dvd_pow_sub_pow _ _ d)
  rw [sub_eq_iff_eq_add.mp hQ]
  simp [coeff_X_pow_mul']

lemma map_subst' {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (F G : R⟦X⟧)
    (hG : constantCoeff G = 0) :
    (F.subst G).map h = (F.map h).subst (G.map h) :=
  map_subst (HasSubst.of_constantCoeff_zero' hG) F

lemma coeff_subst_lead {R : Type*} [CommRing R] (D B : R⟦X⟧) (n : ℕ)
    (hB0 : constantCoeff B = 0) (hB1 : coeff 1 B = 1) (hD : X ^ n ∣ D) :
    coeff n (D.subst B) = coeff n D := by
  have hB := HasSubst.of_constantCoeff_zero' hB0
  obtain ⟨T, rfl⟩ := hD
  obtain ⟨U, rfl⟩ : X ∣ B := by rwa [X_dvd_iff]
  have hU : constantCoeff U = 1 := by
    simpa [coeff_succ_X_mul] using hB1
  rw [subst_mul hB, subst_pow hB, subst_X hB, mul_pow, mul_assoc, coeff_X_pow_mul',
    coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, map_pow, hU,
    one_pow, one_mul]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hB]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [mul_pow]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    simp [pow_succ, mul_assoc, coeff_zero_eq_constantCoeff]

lemma final_identity {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    coeff n ((mk fun m => if 1 ≤ m ∧ m < n then (1 : R) else 0).subst
      (mk fun m => if m = 0 then (0 : R) else (-1) ^ (m - 1))) = -1 := by
  set Qs : R⟦X⟧ := mk fun m => if 1 ≤ m ∧ m < n then (1 : R) else 0 with hQsd
  set Bs : R⟦X⟧ := mk fun m => if m = 0 then (0 : R) else (-1) ^ (m - 1) with hBsd
  have hB0 : constantCoeff Bs = 0 := by simp [Bs, ← coeff_zero_eq_constantCoeff_apply]
  have hB := HasSubst.of_constantCoeff_zero' hB0
  have hBs : Bs * (1 + X) = X := by
    ext m
    rcases m with _ | k
    · simp [Bs]
    · rw [mul_add, mul_one, map_add, coeff_succ_mul_X]
      rcases k with _ | j
      · simp [Bs]
      · simp [Bs, coeff_X, pow_succ]
  have hQs : Qs * (1 - X) = X - X ^ n := by
    ext m
    rcases m with _ | k
    · simp only [Qs, map_mul, map_sub, coeff_zero_eq_constantCoeff, map_one, constantCoeff_X,
        sub_zero, mul_one, map_pow, zero_pow (by omega : n ≠ 0)]
      simp [← coeff_zero_eq_constantCoeff_apply]
    · rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X]
      simp only [Qs, coeff_mk, coeff_X, map_sub, coeff_X_pow]
      split_ifs <;> first | (exfalso; omega) | simp
  have h1 : Qs.subst Bs * (1 - Bs) = Bs - Bs ^ n := by
    have := congrArg (substAlgHom hB) hQs
    simpa [map_mul, map_sub, map_one, map_pow, substAlgHom_X, coe_substAlgHom] using this
  have h2 : Qs.subst Bs = X - Bs ^ n * (1 + X) := by
    have e : (1 - Bs) * (1 + X) = 1 := by
      linear_combination (-1 : R⟦X⟧) * hBs
    calc Qs.subst Bs = Qs.subst Bs * ((1 - Bs) * (1 + X)) := by rw [e, mul_one]
      _ = (Bs - Bs ^ n) * (1 + X) := by rw [← mul_assoc, h1]
      _ = X - Bs ^ n * (1 + X) := by linear_combination hBs
  rw [h2]
  obtain ⟨U, hU⟩ : X ∣ Bs := by rwa [X_dvd_iff]
  have hU1 : constantCoeff U = 1 := by
    have : coeff 1 Bs = 1 := by simp [Bs]
    rw [hU] at this
    simpa [coeff_succ_X_mul] using this
  rw [hU, map_sub, coeff_X, if_neg (by omega), mul_pow, mul_assoc, coeff_X_pow_mul']
  simp [hU1]

end BdrA393858

open BdrA393858 in
theorem solution : type_of% @_root_.OeisA393858.coeff_mod := by
  intro A hA n hn
  obtain ⟨h0, h1, hS⟩ := hA
  set B : ℚ⟦X⟧ := X - X * C (1 / 6 : ℚ) * rescale (6 : ℚ) A with hBd
  have hB0 : constantCoeff B = 0 := by simp [B]
  have hB1 : coeff 1 B = 1 := by
    simp [B, mul_assoc, coeff_succ_X_mul, h0]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    exact ⟨1, by simp [h1], rfl⟩
  have hex : ∀ m, ∃ z : ℤ, 1 ≤ m → m < n → coeff m A = z ∧ z ≡ 1 [ZMOD 7] := by
    intro m
    by_cases h : 1 ≤ m ∧ m < n
    · obtain ⟨z, hz⟩ := ih m h.2 h.1
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose g hg using hex
  set Pz : ℤ⟦X⟧ := mk fun m => if 1 ≤ m ∧ m < n then g m else 0 with hPzd
  set P : ℚ⟦X⟧ := Pz.map (Int.castRingHom ℚ) with hPd
  have hAP : X ^ n ∣ A - P := by
    rw [X_pow_dvd_iff]
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, h0]
      simp [P, Pz]
    · simp [P, Pz, (hg m (by omega) hm).1, show 1 ≤ m by omega, hm]
  set Bz : ℤ⟦X⟧ := X - X * mk fun m => 6 ^ (m - 1) * coeff m Pz with hBzd
  set BP : ℚ⟦X⟧ := X - X * C (1 / 6 : ℚ) * rescale (6 : ℚ) P with hBPd
  have hP0 : constantCoeff P = 0 := by simp [P, Pz, ← coeff_zero_eq_constantCoeff_apply]
  have hBz : Bz.map (Int.castRingHom ℚ) = BP := by
    ext m
    rcases m with _ | m
    · simp [Bz, BP]
    · simp only [Bz, BP, map_sub, map_mul, map_X, coeff_succ_X_mul, mul_assoc, coeff_C_mul,
        coeff_rescale, coeff_map, coeff_mk]
      rcases m with _ | m
      · simp [Pz, hP0]
      · simp [P, pow_succ]
        field_simp
  have hBP0 : constantCoeff BP = 0 := by simp [BP]
  have hBB : X ^ (n + 1) ∣ B - BP := by
    obtain ⟨T, hT⟩ := hAP
    refine ⟨-(C (1 / 6 : ℚ) * C ((6 : ℚ) ^ n) * rescale (6 : ℚ) T), ?_⟩
    have : rescale (6 : ℚ) A = rescale (6 : ℚ) P + rescale (6 : ℚ) (X ^ n * T) := by
      rw [← map_add, ← hT]; ring_nf
    simp only [B, BP, this, map_mul, map_pow, rescale_X, mul_pow]
    ring
  have key : coeff n (A.subst B) = 0 := by
    rw [hS, coeff_X, if_neg (by omega)]
  have hsplit : A.subst B = (A - P).subst B + P.subst B := by
    rw [subst_sub (HasSubst.of_constantCoeff_zero' hB0)]; ring
  have hlead : coeff n ((A - P).subst B) = coeff n A := by
    rw [coeff_subst_lead _ _ _ hB0 hB1 hAP]
    simp [P, Pz]
  have hrest : coeff n (P.subst B) = ((coeff n (Pz.subst Bz) : ℤ) : ℚ) := by
    rw [coeff_subst_congr _ _ _ _ hB0 hBP0 hBB, ← hBz, hPd,
      ← map_subst' _ _ _ (by simp [Bz])]
    rfl
  refine ⟨-coeff n (Pz.subst Bz), ?_, ?_⟩
  · rw [hsplit, map_add, hlead, hrest] at key
    push_cast
    linarith
  · apply (ZMod.intCast_eq_intCast_iff _ _ 7).1
    have hc : ((coeff n (Pz.subst Bz) : ℤ) : ZMod 7) =
        coeff n ((Pz.map (Int.castRingHom (ZMod 7))).subst (Bz.map (Int.castRingHom (ZMod 7)))) := by
      rw [← map_subst' _ _ _ (by simp [Bz])]
      rfl
    have hg7 : ∀ m, 1 ≤ m → m < n → ((g m : ℤ) : ZMod 7) = 1 := by
      intro m h1m hmn
      have := (ZMod.intCast_eq_intCast_iff _ _ 7).2 (hg m h1m hmn).2
      simpa using this
    have hQ : Pz.map (Int.castRingHom (ZMod 7)) =
        mk fun m => if 1 ≤ m ∧ m < n then (1 : ZMod 7) else 0 := by
      ext m
      simp only [Pz, coeff_map, coeff_mk]
      split_ifs with h
      · simpa using hg7 m h.1 h.2
      · simp
    have h6 : (6 : ZMod 7) = -1 := by decide
    have hBB7 : X ^ (n + 1) ∣ Bz.map (Int.castRingHom (ZMod 7)) -
        mk fun m => if m = 0 then (0 : ZMod 7) else (-1) ^ (m - 1) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rcases m with _ | k
      · simp [Bz]
      · simp only [Bz, map_sub, map_mul, map_X, coeff_succ_X_mul, coeff_map, coeff_mk, Pz]
        rcases k with _ | j
        · simp
        · have hj : 1 ≤ j + 1 ∧ j + 1 < n := by omega
          simp only [if_pos hj, coeff_X]
          simp [hg7 _ hj.1 hj.2, h6, pow_succ]
    simp only [Int.cast_neg, Int.cast_one, hc]
    rw [coeff_subst_congr _ _ _ _ (by simp [Bz]) (by simp [← coeff_zero_eq_constantCoeff_apply])
      hBB7, hQ, final_identity n hn2]
    simp
