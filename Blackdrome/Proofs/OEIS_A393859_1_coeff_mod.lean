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
import Blackdrome.Statements.OEIS_A393859_1

namespace A393859Sol

open PowerSeries

noncomputable def W {R : Type*} [CommRing R] (A : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun m => (7 : R) ^ (m - 1) * coeff m A

noncomputable def U {R : Type*} [CommRing R] (A : PowerSeries R) : PowerSeries R := 1 - W A

lemma constantCoeff_U {R : Type*} [CommRing R] (A : PowerSeries R) (h : coeff 0 A = 0) :
    constantCoeff (U A) = 1 := by
  rw [U, map_sub, map_one, W, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, h, mul_zero,
    sub_zero]

lemma expand {R : Type*} [CommRing R] (A V : PowerSeries R) (hA : coeff 0 A = 0)
    (n : ℕ) :
    coeff n (A.subst (X * V)) =
      ∑ d ∈ Finset.range (n + 1), coeff d A * coeff (n - d) (V ^ d) := by
  have hs : HasSubst (X * V) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [mul_pow, coeff_X_pow_mul', if_pos (by simpa [Nat.lt_succ_iff] using hd), smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

lemma step {R : Type*} [CommRing R] (A : PowerSeries R) (hA : coeff 0 A = 0)
    (hE : A.subst (X * U A) = X) (n : ℕ) (hn : 2 ≤ n) :
    coeff n A = -∑ d ∈ Finset.range n, coeff d A * coeff (n - d) ((U A) ^ d) := by
  have h := expand A (U A) hA n
  rw [hE, Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_U A hA, one_pow, mul_one, coeff_X, if_neg (by omega)] at h
  linear_combination -h

lemma agree {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : PowerSeries R)
    (Q : PowerSeries S) (n : ℕ) (h : ∀ m < n, f (coeff m P) = coeff m Q) (d k : ℕ)
    (hk : k < n) : f (coeff k (P ^ d)) = coeff k (Q ^ d) := by
  have ht : trunc n (map f P) = trunc n Q := by
    ext m
    rw [coeff_trunc, coeff_trunc]
    split_ifs with hm
    · rw [coeff_map, h m hm]
    · rfl
  rw [← coeff_map, map_pow]
  have e1 : coeff k (map f P ^ d) = (trunc n (map f P ^ d)).coeff k := by
    rw [coeff_trunc, if_pos hk]
  have e2 : coeff k (Q ^ d) = (trunc n (Q ^ d)).coeff k := by
    rw [coeff_trunc, if_pos hk]
  rw [e1, e2, ← trunc_trunc_pow, ht, trunc_trunc_pow]

lemma agreeU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : PowerSeries R)
    (Q : PowerSeries S) (n : ℕ) (h : ∀ m < n, f (coeff m P) = coeff m Q) :
    ∀ m < n, f (coeff m (U P)) = coeff m (U Q) := by
  intro m hm
  simp [U, W, coeff_one, h m hm, map_ofNat]
  try (split_ifs <;> simp)

lemma transfer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : PowerSeries R)
    (Q : PowerSeries S) (n : ℕ) (h : ∀ m < n, f (coeff m P) = coeff m Q) :
    f (∑ d ∈ Finset.range n, coeff d P * coeff (n - d) ((U P) ^ d)) =
      ∑ d ∈ Finset.range n, coeff d Q * coeff (n - d) ((U Q) ^ d) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  rw [map_mul, h d hd]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [coeff_one]
  · rw [agree f (U P) (U Q) n (agreeU f P Q n h) d (n - d) (by omega)]

noncomputable def G : PowerSeries (ZMod 8) := PowerSeries.mk fun m => if m = 0 then 0 else 1

lemma WG : W G * (1 + X) = X := by
  ext k
  rcases k with _ | k
  · simp [W, G]
  rw [mul_add, mul_one, map_add, coeff_succ_mul_X]
  rcases k with _ | k
  · simp [W, G]
  · simp only [W, G, coeff_mk, coeff_X]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, mul_one,
      show k + 1 + 1 ≠ 1 by omega, Nat.add_sub_cancel]
    rw [pow_succ]
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination (7 : ZMod 8) ^ k * h8

lemma UG : U G * (1 + X) = 1 := by
  rw [U, sub_mul, WG, one_mul]; ring

lemma G_eq : G.subst (X * U G) = X := by
  have hs : HasSubst (X * U G) := HasSubst.of_constantCoeff_zero' (by simp)
  have hGI : G = X * PowerSeries.mk 1 := by
    ext k
    rcases k with _ | k
    · simp [G]
    · rw [coeff_succ_X_mul]; simp [G]
  have hI : (PowerSeries.mk (1 : ℕ → ZMod 8)).subst (X * U G) * (1 - X * U G) = 1 := by
    rw [← coe_substAlgHom hs]
    have := congrArg (substAlgHom hs) (mk_one_mul_one_sub_eq_one (ZMod 8))
    rw [map_mul, map_sub, map_one, substAlgHom_X hs] at this
    exact this
  have h2 : (1 - X * U G) * (1 + X) = 1 := by
    linear_combination (-X) * UG
  have hS : (PowerSeries.mk (1 : ℕ → ZMod 8)).subst (X * U G) = 1 + X := by
    linear_combination (1 + X) * hI - ((PowerSeries.mk (1 : ℕ → ZMod 8)).subst (X * U G)) * h2
  have hG' : G.subst (X * U G) = (X * PowerSeries.mk 1 : PowerSeries (ZMod 8)).subst (X * U G) :=
    congrArg (fun F : PowerSeries (ZMod 8) => F.subst (X * U G)) hGI
  rw [hG', ← coe_substAlgHom hs, map_mul, substAlgHom_X hs, coe_substAlgHom hs, hS]
  linear_combination X * UG

lemma ratB (A : PowerSeries ℚ) (h0 : constantCoeff A = 0) :
    (X - X * C (1 / 7 : ℚ) * rescale (7 : ℚ) A) = X * U A := by
  ext m
  rcases m with _ | m
  · simp
  · rw [map_sub, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, U, W, coeff_X]
    rcases m with _ | m
    · have hc0 : coeff 0 A = 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
      simp [coeff_C_mul, coeff_rescale, hc0]
    · simp [coeff_C_mul, coeff_rescale, pow_succ]
      ring

end A393859Sol

open A393859Sol PowerSeries in
theorem solution : type_of% @_root_.OeisA393859.coeff_mod := by
  intro A hA n hn
  obtain ⟨h0, h1, hE⟩ := hA
  have hc0 : coeff 0 A = 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
  rw [ratB A h0] at hE
  have hG0 : coeff 0 G = 0 := by simp [G]
  have key : ∀ n, ∃ P : PowerSeries ℤ, ∀ m ≤ n,
      ((coeff m P : ℤ) : ℚ) = coeff m A ∧ ((coeff m P : ℤ) : ZMod 8) = coeff m G := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro m hm
      obtain rfl : m = 0 := by omega
      simp [hc0, hG0]
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      obtain ⟨z, hzq, hz8⟩ : ∃ z : ℤ, (z : ℚ) = coeff (n + 1) A ∧
          (z : ZMod 8) = coeff (n + 1) G := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ⟨1, by simp [h1], by simp [G]⟩
        · refine ⟨-∑ d ∈ Finset.range (n + 1), coeff d P * coeff (n + 1 - d) ((U P) ^ d),
            ?_, ?_⟩
          · rw [step A hc0 hE (n + 1) (by omega)]
            rw [Int.cast_neg]
            congr 1
            exact transfer (Int.castRingHom ℚ) P A (n + 1)
              (by intro m hm; rw [Int.coe_castRingHom]; exact (hP m (by omega)).1)
          · rw [step G hG0 G_eq (n + 1) (by omega)]
            rw [Int.cast_neg]
            congr 1
            exact transfer (Int.castRingHom (ZMod 8)) P G (n + 1)
              (by intro m hm; rw [Int.coe_castRingHom]; exact (hP m (by omega)).2)
      refine ⟨PowerSeries.mk fun m => if m ≤ n then coeff m P else z, ?_⟩
      intro m hm
      rw [coeff_mk]
      split_ifs with h
      · exact hP m h
      · obtain rfl : m = n + 1 := by omega
        exact ⟨hzq, hz8⟩
  obtain ⟨P, hP⟩ := key n
  refine ⟨coeff n P, (hP n le_rfl).1.symm, ?_⟩
  have h8 := (hP n le_rfl).2
  rw [G, coeff_mk, if_neg (by omega)] at h8
  have h8' : ((coeff n P : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := by simpa using h8
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).1 h8'
