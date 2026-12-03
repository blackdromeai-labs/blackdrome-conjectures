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

public import Blackdrome.Statements.OEIS_A392525_1
import Blackdrome.Statements.OEIS_A392525_1

open PowerSeries OeisA392525

namespace Sol

noncomputable def toPS (L : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => L.getD i 0

lemma getD_range_map (f : ℕ → ℤ) (d k : ℕ) (h : k < d) : ((List.range d).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, h]

lemma mulT_dvd (d : ℕ) (p q : List ℤ) : (X : PowerSeries ℤ) ^ (d+1) ∣ toPS (mulT d p q) - toPS p * toPS q := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, sub_eq_zero]
  simp only [toPS, coeff_mk, mulT]
  rw [getD_range_map _ _ _ hk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

lemma pow_dvd (d : ℕ) (U : List ℤ) (j : ℕ) :
    (X : PowerSeries ℤ) ^ (d+1) ∣ toPS ((List.range j).foldl (fun P _ => mulT d P U) [1]) - toPS U ^ j := by
  induction j with
  | zero =>
    have : toPS [1] = 1 := by
      ext n
      cases n <;> simp [toPS, coeff_one]
    simp [this]
  | succ j ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set P := (List.range j).foldl (fun P _ => mulT d P U) [1]
    have h1 := mulT_dvd d P U
    have h2 := dvd_mul_of_dvd_left ih (toPS U)
    have := dvd_add h1 h2
    convert this using 1
    ring

lemma coeff_eq_of_dvd {R : Type*} [CommRing R] {d k : ℕ} {f g : PowerSeries R}
    (h : (X : PowerSeries R) ^ d ∣ f - g) (hk : k < d) : coeff k f = coeff k g := by
  have := X_pow_dvd_iff.1 h k hk
  rwa [map_sub, sub_eq_zero] at this

lemma powCoeff_eq (d : ℕ) (U : List ℤ) (V : PowerSeries ℤ) (h : (X : PowerSeries ℤ) ^ (d+1) ∣ toPS U - V) (j : ℕ) :
    powCoeff d U j = coeff d (V ^ j) := by
  have h1 := pow_dvd d U j
  have h2 := h.trans (sub_dvd_pow_sub_pow (toPS U) V j)
  have := dvd_add h1 h2
  rw [sub_add_sub_cancel] at this
  have := coeff_eq_of_dvd this (Nat.lt_succ_self d)
  simpa [powCoeff, toPS] using this

noncomputable def V {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R := X ^ 3 + 15 * X * f ^ 3

lemma step_eq (L : List ℤ) :
    ∃ c : ℤ, step L = L ++ [c] ∧
      c = -(coeff (L.length+2) (toPS (L ++ [0]) ^ 3) -
        ∑ k ∈ Finset.range ((L.length+2)/3+1), coeff k (toPS (L ++ [0])) *
          coeff (L.length+2) (V (toPS (L ++ [0])) ^ k)) / 3 := by
  refine ⟨_, rfl, ?_⟩
  set m := L.length with hm
  set A := L ++ [0] with hA
  set A3 := mulT (m + 2) (mulT (m + 2) A A) A with hA3
  have h3 : (X : PowerSeries ℤ) ^ (m+2+1) ∣ toPS A3 - toPS A ^ 3 := by
    have h1 := mulT_dvd (m+2) (mulT (m+2) A A) A
    have h2 := dvd_mul_of_dvd_left (mulT_dvd (m+2) A A) (toPS A)
    have := dvd_add h1 h2
    rw [← hA3] at this
    convert this using 1
    ring
  have c3 : A3.getD (m+2) 0 = coeff (m+2) (toPS A ^ 3) := by
    have := coeff_eq_of_dvd h3 (Nat.lt_succ_self _)
    simpa [toPS] using this
  rw [c3]
  congr 3
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  · simp [toPS]
  apply powCoeff_eq
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero]
  conv_lhs => rw [toPS, coeff_mk, getD_range_map _ _ _ (by omega : i < m + 3)]
  have e15 : (15 : PowerSeries ℤ) = C (15:ℤ) := (map_ofNat C 15).symm
  rw [V, map_add, coeff_X_pow, e15, mul_assoc, coeff_C_mul]
  congr 1
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (by omega), coeff_succ_X_mul, Nat.add_sub_cancel]
    have := coeff_eq_of_dvd h3 (show i < m+2+1 by omega)
    rw [← this]
    simp [toPS]

lemma map_V {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (V f) = V (PowerSeries.map φ f) := by
  simp [V, map_ofNat]

lemma coeff_pow_p (p : ℕ) [Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then coeff (n/p) f else 0 := by
  have hp : p.Prime := Fact.out
  set P := trunc (n+1) f with hP
  have h : (X : PowerSeries (ZMod p)) ^ (n+1) ∣ f - (P : PowerSeries (ZMod p)) := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, Polynomial.coeff_coe, hP, coeff_trunc, if_pos hk, sub_self]
  have h2 := h.trans (sub_dvd_pow_sub_pow f _ p)
  rw [coeff_eq_of_dvd h2 (Nat.lt_succ_self n), ← Polynomial.coe_pow, Polynomial.coeff_coe,
    ← ZMod.expand_card, Polynomial.coeff_expand hp.pos]
  split
  · rw [hP, coeff_trunc, if_pos]
    exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
  · rfl

lemma X3_dvd_V {R : Type*} [CommRing R] (f : PowerSeries R) (h : X ∣ f) : (X:PowerSeries R)^3 ∣ V f := by
  unfold V
  exact dvd_add dvd_rfl (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 3) _)

lemma coeff_V_pow {R : Type*} [CommRing R] (f : PowerSeries R) (h : X ∣ f) (n k : ℕ) (hk : n < 3*k) :
    coeff n (V f ^ k) = 0 := by
  have := pow_dvd_pow_of_dvd (X3_dvd_V f h) k
  rw [← pow_mul] at this
  exact X_pow_dvd_iff.1 this n hk

lemma three_dvd (f : PowerSeries ℤ) (n : ℕ) :
    (3:ℤ) ∣ coeff n (f ^ 3) - ∑ k ∈ Finset.range (n/3+1), coeff k f * coeff n (V f ^ k) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff n (f ^ 3) - ∑ k ∈ Finset.range (n/3+1), coeff k f * coeff n (V f ^ k)) 3).1
  apply this
  set φ := Int.castRingHom (ZMod 3)
  change φ _ = 0
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_mul, ← coeff_map, map_pow, map_V]
  set g := PowerSeries.map φ f
  have hV : V g = X^3 := by
    have : (15 : PowerSeries (ZMod 3)) = 0 := by
      have h0 : (15 : ZMod 3) = 0 := rfl
      rw [← map_ofNat (C (R := ZMod 3)) 15, h0, map_zero]
    simp [V, this]
  rw [coeff_pow_p 3, hV]
  simp only [← pow_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split
  · rename_i h
    rw [Finset.sum_eq_single (n/3)]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · intro h'
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h'
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega)]

lemma main (p : ℕ) (g : PowerSeries (ZMod p)) (h3 : IsUnit (3 : ZMod p))
    (g0 : coeff 0 g = 0) (g1 : coeff 1 g = 1)
    (feq : ∀ n, coeff n (g^3) = ∑ k ∈ Finset.range (n/3+1), coeff k g * coeff n (V g ^ k))
    (t : ℕ) : (step^[t] [0,1]).length = t+2 ∧
      ∀ i < t+2, (((step^[t] [0,1]).getD i 0 : ℤ) : ZMod p) = coeff i g := by
  induction t with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [g0, g1]
  | succ t ih =>
    obtain ⟨hl, hc⟩ := ih
    rw [Function.iterate_succ_apply']
    set L := step^[t] [0,1] with hL
    obtain ⟨c, hs, hceq⟩ := step_eq L
    rw [hs]
    refine ⟨by simp [hl], fun i hi => ?_⟩
    by_cases hi' : i < t+2
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hc i hi'
    have hi2 : i = t+2 := by omega
    subst hi2
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [hl, Nat.sub_self, List.getD_cons_zero]
    rw [hl] at hceq
    set m := t+2 with hm
    set F := toPS (L ++ [0]) with hF
    set φ := Int.castRingHom (ZMod p)
    set f := PowerSeries.map φ F with hf
    have fc : ∀ i < m, coeff i f = coeff i g := by
      intro i hi
      rw [hf, coeff_map, hF, toPS, coeff_mk, List.getD_append _ _ _ _ (by omega)]
      exact hc i hi
    have fm : coeff m f = 0 := by
      rw [hf, coeff_map, hF, toPS, coeff_mk, List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]
    have hd : (X : PowerSeries (ZMod p))^m ∣ g - f := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub, fc i hi, sub_self]
    obtain ⟨d, hd⟩ := hd
    have dm : constantCoeff d = coeff m g := by
      have := congrArg (coeff m) hd
      rw [map_sub, fm, sub_zero, coeff_X_pow_mul' , if_pos le_rfl, Nat.sub_self] at this
      rw [this, coeff_zero_eq_constantCoeff]
    have gX : X ∣ g := X_dvd_iff.2 (by rw [← coeff_zero_eq_constantCoeff_apply, g0])
    have fX : X ∣ f := X_dvd_iff.2 (by rw [← coeff_zero_eq_constantCoeff_apply, fc 0 (by omega), g0])
    obtain ⟨g', hg'⟩ := gX
    obtain ⟨f', hf'⟩ := fX
    have cg : constantCoeff g' = 1 := by
      have := g1
      rw [hg', coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at this
      exact this
    have cf : constantCoeff f' = 1 := by
      have := fc 1 (by omega)
      rw [g1, hf', coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at this
      exact this
    have hcube : g^3 - f^3 = X^(m+2) * (d * (g'^2 + g' * f' + f'^2)) := by
      have : g^3 - f^3 = (g - f) * (g^2 + g*f + f^2) := by ring
      rw [this, hd, hg', hf']
      ring
    have k1 : coeff (m+2) (g^3) - coeff (m+2) (f^3) = 3 * coeff m g := by
      rw [← map_sub, hcube, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
      simp only [map_mul, map_add, map_pow, cg, cf, dm]
      ring
    have hVd : (X : PowerSeries (ZMod p))^(m+3) ∣ V g - V f := by
      have : V g - V f = 15 * X * (g^3 - f^3) := by unfold V; ring
      rw [this, hcube]
      refine ⟨15 * (d * (g'^2 + g' * f' + f'^2)), ?_⟩
      ring
    have k2 : ∑ k ∈ Finset.range ((m+2)/3+1), coeff k g * coeff (m+2) (V g ^ k)
        = ∑ k ∈ Finset.range ((m+2)/3+1), coeff k f * coeff (m+2) (V f ^ k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [fc k (by omega),
        coeff_eq_of_dvd (hVd.trans (sub_dvd_pow_sub_pow _ _ k)) (show m+2 < m+3 by omega)]
    have hdiv := three_dvd F (m+2)
    have h3c : 3 * c = -(coeff (m+2) (F^3) -
        ∑ k ∈ Finset.range ((m+2)/3+1), coeff k F * coeff (m+2) (V F ^ k)) := by
      rw [hceq]
      exact Int.mul_ediv_cancel' (dvd_neg.2 hdiv)
    have h4 := congrArg φ h3c
    rw [map_mul, map_neg, map_sub, map_sum] at h4
    simp only [map_mul, ← coeff_map, map_pow, map_V] at h4
    rw [← hf, ← k2, ← feq, neg_sub, k1, map_ofNat] at h4
    exact h3.mul_left_cancel h4

lemma feq5 (n : ℕ) : coeff n ((X : PowerSeries (ZMod 5))^3)
    = ∑ k ∈ Finset.range (n/3+1), coeff k (X : PowerSeries (ZMod 5)) * coeff n (V (X : PowerSeries (ZMod 5)) ^ k) := by
  have hV : V (X : PowerSeries (ZMod 5)) = X^3 := by
    have : (15 : PowerSeries (ZMod 5)) = 0 := by
      have h0 : (15 : ZMod 5) = 0 := rfl
      rw [← map_ofNat (C (R := ZMod 5)) 15, h0, map_zero]
    simp [V, this]
  rw [hV]
  simp only [coeff_X, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, pow_one]
  split
  · rfl
  · rw [coeff_X_pow, if_neg (by omega)]

open Classical in
noncomputable def G : PowerSeries (ZMod 2) := PowerSeries.mk fun i => if ∃ k, i = 2^k then 1 else 0

open Classical in
lemma G_sq : G^2 = G + X := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext n
  rw [coeff_pow_p 2, map_add, coeff_X]
  simp only [G, coeff_mk]
  by_cases h1 : n = 1
  · subst h1
    rw [if_neg (by omega), if_pos ⟨0, rfl⟩, if_pos rfl]
    exact (rfl : (0 : ZMod 2) = 1 + 1)
  rw [if_neg h1, add_zero]
  split
  · rename_i h
    obtain ⟨r, rfl⟩ := h
    rw [Nat.mul_div_cancel_left r (by omega)]
    have : (∃ k, r = 2^k) ↔ (∃ k, 2*r = 2^k) := by
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k+1, by rw [pow_succ]; ring⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
    exact if_congr this rfl rfl
  · rename_i h
    rw [if_neg]
    rintro ⟨k, rfl⟩
    cases k with
    | zero => exact h1 rfl
    | succ k => exact h (dvd_pow_self 2 (Nat.succ_ne_zero k))

lemma G_X : X ∣ G := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, G, coeff_mk, if_neg]
  rintro ⟨k, hk⟩
  exact absurd hk.symm (pow_ne_zero k two_ne_zero)

lemma feq2 (n : ℕ) : coeff n (G^3)
    = ∑ k ∈ Finset.range (n/3+1), coeff k G * coeff n (V G ^ k) := by
  have two0 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := rfl
    rw [← map_ofNat (C (R := ZMod 2)) 2, h0, map_zero]
  have hV : V G = X^3 + X * G^3 := by
    unfold V
    linear_combination (7 * X * G^3) * two0
  set B := G^3 with hB
  have hB1 : B = G + X + X * G := by
    rw [hB]
    linear_combination (G + 1) * G_sq
  have hBq : B^2 + B + V G = 0 := by
    rw [hV, hB1]
    linear_combination (1 + X)^2 * G_sq +
      ((1+X)^2 * G + (1+X) * X * G + X + 2 * X^2 + X^3) * two0
  set W := V G with hW
  have tel : ∀ J, (∑ j ∈ Finset.range J, W^(2^j))^2 + (∑ j ∈ Finset.range J, W^(2^j)) + W = W^(2^J) := by
    intro J
    induction J with
    | zero =>
      simp
      try linear_combination W * two0
    | succ J ih =>
      rw [Finset.sum_range_succ, pow_succ 2 J, pow_mul]
      linear_combination ih + (W^(2^J) * (∑ j ∈ Finset.range J, W^(2^j)) + W^(2^J)) * two0
  set h := ∑ j ∈ Finset.range n, W^(2^j) with hh
  have prod : (h - B) * (h + B + 1) = W^(2^n) := by
    linear_combination tel n - hBq
  have unit : IsUnit (h + B + 1) := by
    rw [isUnit_iff_constantCoeff]
    have wX : constantCoeff W = 0 := by
      rw [← X_dvd_iff]
      exact (dvd_pow_self X three_ne_zero).trans (X3_dvd_V G G_X)
    have hh0 : constantCoeff h = 0 := by
      rw [hh, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_pow, wX, zero_pow (pow_ne_zero j two_ne_zero)]
    have B0 : constantCoeff B = 0 := by
      rw [hB, map_pow, X_dvd_iff.1 G_X, zero_pow three_ne_zero]
    simp [hh0, B0]
  have dv : (X : PowerSeries (ZMod 2))^(3 * 2^n) ∣ h - B := by
    rw [← unit.dvd_mul_right, prod, pow_mul]
    exact pow_dvd_pow_of_dvd (X3_dvd_V G G_X) _
  have hn : n < 2^n := Nat.lt_two_pow_self
  rw [← coeff_eq_of_dvd dv (by omega)]
  have e1 : ∑ k ∈ Finset.range (n/3+1), coeff k G * coeff n (W ^ k)
      = ∑ k ∈ Finset.range (2^n), coeff k G * coeff n (W ^ k) := by
    apply Finset.sum_subset
    · exact Finset.range_mono (by omega)
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [hW, coeff_V_pow G G_X n k (by omega), mul_zero]
  have e2 : ∑ k ∈ Finset.range (2^n), coeff k G * coeff n (W ^ k)
      = ∑ k ∈ (Finset.range n).image (fun j => 2^j), coeff n (W ^ k) := by
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.range n).image (fun j => 2^j)) (s₂ := Finset.range (2^n))
      (f := fun k => coeff k G * coeff n (W ^ k))]
    · apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hk
      rw [G, coeff_mk, if_pos ⟨j, rfl⟩, one_mul]
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.mem_range] at hj ⊢
      exact Nat.pow_lt_pow_right (by omega) hj
    · intro k hk hk'
      rw [G, coeff_mk, if_neg, zero_mul]
      rintro ⟨j, rfl⟩
      apply hk'
      rw [Finset.mem_range] at hk
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 ((Nat.pow_lt_pow_iff_right (by omega)).1 hk), rfl⟩
  rw [e1, e2, Finset.sum_image, hh, map_sum]
  intro x _ y _ hxy
  exact Nat.pow_right_injective le_rfl hxy

end Sol

open Sol in
public theorem solution : type_of% @_root_.OeisA392525.a_five_mod_ten_iff := by
  intro n hn
  have h2 : ((a n : ℤ) : ZMod 2) = coeff n G := by
    refine (main 2 G (by decide) ?_ ?_ feq2 (n-1)).2 n (by omega)
    · rw [G, coeff_mk, if_neg]
      rintro ⟨k, hk⟩
      exact absurd hk.symm (pow_ne_zero k two_ne_zero)
    · rw [G, coeff_mk, if_pos ⟨0, rfl⟩]
  have h5 : ((a n : ℤ) : ZMod 5) = coeff n (X : PowerSeries (ZMod 5)) := by
    refine (main 5 X ?_ (by simp) (by simp) feq5 (n-1)).2 n (by omega)
    exact IsUnit.of_mul_eq_one (2 : ZMod 5) (by decide)
  have e5 : a n % 10 = 5 ↔ a n % 2 = 1 ∧ a n % 5 = 0 := by omega
  have c2 : a n % 2 = 1 ↔ ∃ k, n = 2^k := by
    rw [G, coeff_mk] at h2
    have hz := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    have hz0 := ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 2
    constructor
    · intro h
      by_contra hc
      rw [if_neg hc, hz0] at h2
      omega
    · intro h
      rw [if_pos h, ← Int.cast_one, hz] at h2
      simpa using h2
  have c5 : a n % 5 = 0 ↔ n ≠ 1 := by
    rw [coeff_X] at h5
    have hz := ZMod.intCast_eq_intCast_iff' (a n) 1 5
    have hz0 := ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 5
    constructor
    · intro h h1
      rw [if_pos h1, ← Int.cast_one, hz] at h5
      omega
    · intro h
      rw [if_neg h, hz0] at h5
      omega
  rw [e5, c2, c5]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    refine ⟨k, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd rfl h
    · exact hk
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    have := Nat.one_lt_two_pow (n := k) (by omega)
    omega
