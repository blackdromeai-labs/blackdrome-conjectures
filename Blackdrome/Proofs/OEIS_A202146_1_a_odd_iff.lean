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
public import Blackdrome.Statements.OEIS_A202146_1
import Blackdrome.Statements.OEIS_A202146_1

open PowerSeries Finset OeisA202146

namespace Sol

abbrev R := PowerSeries (ZMod 2)

instance : CharP R 2 :=
  charP_of_injective_ringHom (f := (PowerSeries.C : ZMod 2 →+* R)) PowerSeries.C_injective 2

lemma two0 : (2 : R) = 0 := CharTwo.two_eq_zero

lemma three1 : (3 : R) = 1 := by
  rw [show (3 : R) = 2 + 1 by norm_num, two0, zero_add]

noncomputable def P (n : ℕ) : R := ∏ j ∈ range n, (1 + X ^ (j + 1))
noncomputable def Q (n : ℕ) : R := ∏ j ∈ range n, (1 + X ^ (2 * j + 1))
noncomputable def O (n : ℕ) : R := ∏ j ∈ range n, (1 + X ^ (2 * (j + 1) + 1))

lemma cc (k : ℕ) (hk : k ≠ 0) : constantCoeff (1 + X ^ k : R) = 1 := by
  simp [hk]

lemma ccP (n : ℕ) : constantCoeff (P n) = 1 := by
  rw [P, map_prod]; exact prod_eq_one fun j _ => cc _ (by omega)

lemma ccO (n : ℕ) : constantCoeff (O n) = 1 := by
  rw [O, map_prod]; exact prod_eq_one fun j _ => cc _ (by omega)

lemma Pinv (n : ℕ) : P n * (P n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [ccP]; exact one_ne_zero)

lemma four0 : (4 : R) = 0 := by
  rw [show (4 : R) = 2 * 2 by norm_num, two0, zero_mul]

lemma five1 : (5 : R) = 1 := by
  rw [show (5 : R) = 4 + 1 by norm_num, four0, zero_add]

lemma six0 : (6 : R) = 0 := by
  rw [show (6 : R) = 2 * 3 by norm_num, two0, zero_mul]

lemma P_succ (n : ℕ) : P (n + 1) = P n * (1 + X ^ (n + 1)) := prod_range_succ _ _

noncomputable def W (m : ℤ) : R := if 0 ≤ m then (P m.toNat)⁻¹ else 0

lemma W_neg {m : ℤ} (h : m < 0) : W m = 0 := if_neg (by omega)

lemma W_nat (n : ℕ) : W (n : ℤ) = (P n)⁻¹ := by simp [W]

lemma W_rec (m : ℤ) : W (m - 1) = (1 + X ^ m.toNat) * W m := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [W_neg h, W_neg (by omega), mul_zero]
  · subst h
    rw [W_neg (by omega)]
    simp [CharTwo.add_self_eq_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    have e : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [add_sub_cancel_right, e, Int.toNat_natCast, W_nat, W_nat]
    have u := Pinv k
    have v := Pinv (k + 1)
    nth_rewrite 1 [P_succ] at v
    linear_combination ((1 + X ^ (k + 1) : R) * (P (k + 1))⁻¹) * u - (P k)⁻¹ * v

noncomputable def T (n r : ℕ) : R :=
  X ^ (3 * r ^ 2 + r) * (1 + X ^ (4 * r + 2)) * W ((n : ℤ) - 2 * r) * W ((n : ℤ) + 2 * r + 2)

noncomputable def S (n r : ℕ) : R :=
  X ^ (3 * r ^ 2 + r) * X ^ (n + 1 - 2 * r) * (1 + X ^ (2 * r)) *
    W ((n : ℤ) + 1 - 2 * r) * W ((n : ℤ) + 1 + 2 * r)

lemma step (n r : ℕ) :
    T (n + 1) r * ((1 + X ^ (n + 1)) * (1 + X ^ (2 * n + 3))) + T n r = S n (r + 1) + S n r := by
  by_cases h : 2 * r ≤ n + 1
  swap
  · have h1 : W ((n : ℤ) + 1 - 2 * r) = 0 := W_neg (by omega)
    have h2 : W ((n : ℤ) - 2 * r) = 0 := W_neg (by omega)
    have h3 : W ((n : ℤ) + 1 - 2 * (r + 1 : ℕ)) = 0 := W_neg (by omega)
    have h4 : W (((n + 1 : ℕ) : ℤ) - 2 * r) = 0 := W_neg (by omega)
    simp only [T, S, h1, h2, h3, h4, mul_zero, zero_mul, add_zero]
  obtain ⟨m, hm⟩ : ∃ m, n + 1 = m + 2 * r := ⟨n + 1 - 2 * r, by omega⟩
  set B := W (m : ℤ) * W ((n : ℤ) + 2 * r + 3) with hB
  have a1 : W (((n + 1 : ℕ) : ℤ) - 2 * r) = W (m : ℤ) := by congr 1; omega
  have a2 : W (((n + 1 : ℕ) : ℤ) + 2 * r + 2) = W ((n : ℤ) + 2 * r + 3) := by
    congr 1; push_cast; ring
  have a3 : W ((n : ℤ) - 2 * r) = (1 + X ^ m) * W (m : ℤ) := by
    have e : (n : ℤ) - 2 * r = (m : ℤ) - 1 := by omega
    rw [e, W_rec, Int.toNat_natCast]
  have a4 : W ((n : ℤ) + 2 * r + 2) = (1 + X ^ (n + 2 * r + 3)) * W ((n : ℤ) + 2 * r + 3) := by
    have e : (n : ℤ) + 2 * r + 2 = ((n : ℤ) + 2 * r + 3) - 1 := by ring
    have e2 : ((n : ℤ) + 2 * r + 3).toNat = n + 2 * r + 3 := by omega
    rw [e, W_rec, e2]
  have a5 : W ((n : ℤ) + 1 - 2 * r) = W (m : ℤ) := by congr 1; omega
  have a6 : W ((n : ℤ) + 1 + 2 * r) =
      (1 + X ^ (n + 2 * r + 2)) * ((1 + X ^ (n + 2 * r + 3)) * W ((n : ℤ) + 2 * r + 3)) := by
    have e : (n : ℤ) + 1 + 2 * r = ((n : ℤ) + 2 * r + 2) - 1 := by ring
    have e2 : ((n : ℤ) + 2 * r + 2).toNat = n + 2 * r + 2 := by omega
    rw [e, W_rec, e2, a4]
  have a7 : W ((n : ℤ) + 1 + 2 * (r + 1 : ℕ)) = W ((n : ℤ) + 2 * r + 3) := by
    congr 1; push_cast; ring
  have e5 : n + 1 - 2 * r = m := by omega
  match m, hm with
  | 0, hm =>
    have b : W ((n : ℤ) + 1 - 2 * (r + 1 : ℕ)) = 0 := W_neg (by omega)
    have hn : n + 1 = 2 * r := by omega
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hn' : n = 2 * k + 1 := by omega
    simp only [T, S, a1, a2, a3, a4, a5, a6, b, e5, mul_zero, zero_mul, zero_add]
    subst hn'
    ring_nf
    try simp only [two0, three1, four0, five1, six0, mul_zero, add_zero, zero_add, mul_one]
  | 1, hm =>
    have b : W ((n : ℤ) + 1 - 2 * (r + 1 : ℕ)) = 0 := W_neg (by omega)
    have hn' : n = 2 * r := by omega
    simp only [T, S, a1, a2, a3, a4, a5, a6, b, e5, mul_zero, zero_mul, zero_add]
    subst hn'
    ring_nf
    try simp only [two0, three1, four0, five1, six0, mul_zero, add_zero, zero_add, mul_one]
  | k + 2, hm =>
    have b : W ((n : ℤ) + 1 - 2 * (r + 1 : ℕ)) =
        (1 + X ^ (k + 1)) * ((1 + X ^ (k + 2)) * W ((k + 2 : ℕ) : ℤ)) := by
      have e : (n : ℤ) + 1 - 2 * (r + 1 : ℕ) = ((k + 1 : ℕ) : ℤ) - 1 := by omega
      have e3 : ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) - 1 := by omega
      rw [e, W_rec, Int.toNat_natCast, e3, W_rec, Int.toNat_natCast]
    have e6 : n + 1 - 2 * (r + 1) = k := by omega
    have hn' : n = k + 2 * r + 1 := by omega
    simp only [T, S, a1, a2, a3, a4, a5, a6, a7, b, e5, e6]
    subst hn'
    ring_nf
    try simp only [two0, three1, four0, five1, six0, mul_zero, add_zero, zero_add, mul_one]

noncomputable def A (n : ℕ) : R := ∑ r ∈ range (n + 2), T n r

lemma T_zero {n r : ℕ} (h : n < 2 * r) : T n r = 0 := by
  have : W ((n : ℤ) - 2 * r) = 0 := W_neg (by omega)
  simp [T, this]

lemma A_ext (n M : ℕ) (h : n + 2 ≤ M) : ∑ r ∈ range M, T n r = A n := by
  symm
  apply sum_subset (range_mono h)
  intro r _ hr
  rw [mem_range] at hr
  exact T_zero (by omega)

lemma A_step (n : ℕ) : A (n + 1) * ((1 + X ^ (n + 1)) * (1 + X ^ (2 * n + 3))) = A n := by
  have key : ∑ r ∈ range (n + 3), (T (n + 1) r * ((1 + X ^ (n + 1)) * (1 + X ^ (2 * n + 3)))
      + T n r) = 0 := by
    simp only [step]
    have : ∀ r, S n (r + 1) + S n r = S n (r + 1) - S n r := fun r => (CharTwo.sub_eq_add _ _).symm
    simp only [this]
    rw [sum_range_sub (S n)]
    have h1 : S n (n + 3) = 0 := by
      have : W ((n : ℤ) + 1 - 2 * (n + 3 : ℕ)) = 0 := W_neg (by omega)
      simp only [S, this, mul_zero, zero_mul]
    have h2 : S n 0 = 0 := by simp [S, CharTwo.add_self_eq_zero]
    rw [h1, h2, sub_zero]
  rw [sum_add_distrib, ← sum_mul, A_ext (n + 1) (n + 3) (by omega),
    A_ext n (n + 3) (by omega)] at key
  exact CharTwo.add_eq_zero.mp key

lemma A_eq (n : ℕ) : A n * (P n * Q (n + 1)) = 1 := by
  induction n with
  | zero =>
    have h0 : A 0 = T 0 0 := by
      rw [A, sum_range_succ, sum_range_one, T_zero (n := 0) (r := 1) (by omega), add_zero]
    have w0 : W 0 = 1 := by
      have := W_nat 0
      simpa [P] using this
    have w2 : W 2 = (P 2)⁻¹ := W_nat 2
    have hP : P 2 = (1 + X) * (1 + X ^ 2) := by simp [P, prod_range_succ]
    have := Pinv 2
    rw [h0]
    simp [T, w0, w2, Q, show P 0 = 1 by simp [P]]
    rw [hP] at this ⊢
    linear_combination this
  | succ n ih =>
    have hQ : Q (n + 2) = Q (n + 1) * (1 + X ^ (2 * n + 3)) := by
      rw [Q, prod_range_succ, ← Q]; ring_nf
    rw [← A_step n] at ih
    rw [P_succ, hQ]
    linear_combination ih

lemma tele (s K : ℕ) :
    (∑ n ∈ range (K + 1), X ^ n * P n ^ 2 * W ((n : ℤ) - s) * W ((n : ℤ) + s + 2)) *
      (1 + X ^ (2 * s + 2)) =
    X ^ s * P (K + 1) ^ 2 * W ((K : ℤ) - s) * W ((K : ℤ) + s + 2) := by
  set V : ℕ → R := fun k => X ^ s * P k ^ 2 * W ((k : ℤ) - 1 - s) * W ((k : ℤ) + s + 1) with hV
  have ht : ∀ n : ℕ, X ^ n * P n ^ 2 * W ((n : ℤ) - s) * W ((n : ℤ) + s + 2) *
      (1 + X ^ (2 * s + 2)) = V (n + 1) - V n := by
    intro n
    rw [CharTwo.sub_eq_add (V (n + 1))]
    have c1 : W (((n + 1 : ℕ) : ℤ) - 1 - s) = W ((n : ℤ) - s) := by congr 1; push_cast; ring
    have c2 : W (((n + 1 : ℕ) : ℤ) + s + 1) = W ((n : ℤ) + s + 2) := by congr 1; push_cast; ring
    simp only [hV, c1, c2]
    by_cases h : s ≤ n
    swap
    · have z1 : W ((n : ℤ) - s) = 0 := W_neg (by omega)
      have z2 : W ((n : ℤ) - 1 - s) = 0 := W_neg (by omega)
      simp only [z1, z2, mul_zero, zero_mul, add_zero]
    obtain ⟨d, rfl⟩ : ∃ d, n = s + d := ⟨n - s, by omega⟩
    have c3 : W (((s + d : ℕ) : ℤ) - 1 - s) = (1 + X ^ d) * W (((s + d : ℕ) : ℤ) - s) := by
      have e : (((s + d : ℕ) : ℤ) - 1 - s) = (((s + d : ℕ) : ℤ) - s) - 1 := by ring
      have e2 : (((s + d : ℕ) : ℤ) - s).toNat = d := by omega
      rw [e, W_rec, e2]
    have c4 : W (((s + d : ℕ) : ℤ) + s + 1) =
        (1 + X ^ (s + d + s + 2)) * W (((s + d : ℕ) : ℤ) + s + 2) := by
      have e : (((s + d : ℕ) : ℤ) + s + 1) = (((s + d : ℕ) : ℤ) + s + 2) - 1 := by ring
      have e2 : (((s + d : ℕ) : ℤ) + s + 2).toNat = s + d + s + 2 := by omega
      rw [e, W_rec, e2]
    rw [c3, c4, P_succ]
    ring_nf
    try simp only [two0, three1, four0, five1, six0, mul_zero, add_zero, zero_add, mul_one]
  rw [sum_mul]
  simp only [ht]
  rw [sum_range_sub V]
  have h0 : V 0 = 0 := by
    have : W (((0 : ℕ) : ℤ) - 1 - s) = 0 := W_neg (by omega)
    simp only [hV, this, mul_zero, zero_mul]
  rw [h0, sub_zero]
  have c1 : W (((K + 1 : ℕ) : ℤ) - 1 - s) = W ((K : ℤ) - s) := by congr 1; push_cast; ring
  have c2 : W (((K + 1 : ℕ) : ℤ) + s + 1) = W ((K : ℤ) + s + 2) := by congr 1; push_cast; ring
  simp only [hV, c1, c2]

lemma P_cong (a b : ℕ) (h : a ≤ b) : (X : R) ^ (a + 1) ∣ P b - P a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have e : P (b + 1) - P a = (P b - P a) + P b * X ^ (b + 1) := by rw [P_succ]; ring
    rw [e]
    exact dvd_add ih (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)

lemma approx (K r : ℕ) : (X : R) ^ (K + 1) ∣
    X ^ (3 * r ^ 2 + 3 * r) * P (K + 1) ^ 2 * W ((K : ℤ) - (2 * r : ℕ)) *
      W ((K : ℤ) + (2 * r : ℕ) + 2) - X ^ (3 * r ^ 2 + 3 * r) := by
  by_cases h : 2 * r ≤ K
  swap
  · have : W ((K : ℤ) - (2 * r : ℕ)) = 0 := W_neg (by omega)
    rw [this, mul_zero, zero_mul, zero_sub, dvd_neg]
    exact pow_dvd_pow _ (by nlinarith)
  obtain ⟨d, hd⟩ : ∃ d, K = d + 2 * r := ⟨K - 2 * r, by omega⟩
  have e1 : (K : ℤ) - (2 * r : ℕ) = (d : ℕ) := by omega
  have e2 : (K : ℤ) + (2 * r : ℕ) + 2 = ((K + 2 * r + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, W_nat, W_nat]
  have h1 : (X : R) ^ (d + 1) ∣ P (K + 1) - P d := P_cong _ _ (by omega)
  have h2 : (X : R) ^ (d + 1) ∣ P (K + 1) - P (K + 2 * r + 2) := by
    have u := P_cong d (K + 1) (by omega)
    have v := P_cong d (K + 2 * r + 2) (by omega)
    simpa using dvd_sub u v
  have h3 : (X : R) ^ (d + 1) ∣ P (K + 1) ^ 2 - P d * P (K + 2 * r + 2) := by
    have e : P (K + 1) ^ 2 - P d * P (K + 2 * r + 2) =
        P (K + 1) * (P (K + 1) - P (K + 2 * r + 2)) +
          P (K + 2 * r + 2) * (P (K + 1) - P d) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have e : X ^ (3 * r ^ 2 + 3 * r) * P (K + 1) ^ 2 * (P d)⁻¹ * (P (K + 2 * r + 2))⁻¹ -
      X ^ (3 * r ^ 2 + 3 * r) = X ^ (3 * r ^ 2 + 3 * r) *
        ((P (K + 1) ^ 2 - P d * P (K + 2 * r + 2)) * ((P d)⁻¹ * (P (K + 2 * r + 2))⁻¹)) := by
    have u := Pinv d
    have v := Pinv (K + 2 * r + 2)
    linear_combination (X : R) ^ (3 * r ^ 2 + 3 * r) *
      (P (K + 2 * r + 2) * (P (K + 2 * r + 2))⁻¹ * u + v)
  rw [e]
  have : (X : R) ^ (K + 1) ∣ X ^ (3 * r ^ 2 + 3 * r) * X ^ (d + 1) := by
    rw [← pow_add]; exact pow_dvd_pow _ (by nlinarith)
  exact this.trans (mul_dvd_mul_left _ (dvd_mul_of_dvd_left h3 _))

noncomputable def F (m : ℕ) : R := P m * (O m)⁻¹

lemma main (K : ℕ) : (X : R) ^ (K + 1) ∣
    (∑ n ∈ range (K + 1), X ^ n * P n ^ 2 * A n) -
      ∑ r ∈ range (K + 2), X ^ (3 * r ^ 2 + 3 * r) := by
  have e : (∑ n ∈ range (K + 1), X ^ n * P n ^ 2 * A n) =
      ∑ r ∈ range (K + 2), X ^ (3 * r ^ 2 + 3 * r) * P (K + 1) ^ 2 *
        W ((K : ℤ) - (2 * r : ℕ)) * W ((K : ℤ) + (2 * r : ℕ) + 2) := by
    have e1 : ∀ n ∈ range (K + 1), X ^ n * P n ^ 2 * A n =
        ∑ r ∈ range (K + 2), X ^ n * P n ^ 2 * T n r := by
      intro n hn
      rw [mem_range] at hn
      rw [← A_ext n (K + 2) (by omega), mul_sum]
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have t := tele (2 * r) K
    have e2 : ∑ n ∈ range (K + 1), X ^ n * P n ^ 2 * T n r =
        X ^ (3 * r ^ 2 + r) * ((∑ n ∈ range (K + 1), X ^ n * P n ^ 2 *
          W ((n : ℤ) - (2 * r : ℕ)) * W ((n : ℤ) + (2 * r : ℕ) + 2)) *
            (1 + X ^ (2 * (2 * r) + 2))) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [T, show 2 * (2 * r) + 2 = 4 * r + 2 by ring]
      push_cast
      ring
    rw [e2, t, show 3 * r ^ 2 + 3 * r = (3 * r ^ 2 + r) + 2 * r by ring, pow_add]
    ring
  rw [e, ← sum_sub_distrib]
  exact dvd_sum fun r _ => approx K r

def Rep (D : ℕ) (p : List ℤ) (f : R) : Prop := ∀ i ≤ D, ((p.getD i 0 : ℤ) : ZMod 2) = coeff i f

lemma getD_map_range (D i : ℕ) (g : ℕ → ℤ) (h : i ≤ D) :
    ((List.range (D + 1)).map g).getD i 0 = g i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (show i < D + 1 by omega)]

lemma rep_mul {D k : ℕ} {p f} (h : Rep D p f) : Rep D (mulOneSub D k p) (f * (1 + X ^ k)) := by
  intro i hi
  rw [mulOneSub, getD_map_range _ _ _ hi, mul_add, mul_one, map_add, coeff_mul_X_pow']
  push_cast
  rw [CharTwo.sub_eq_add, h i hi]
  congr 1
  split_ifs
  · exact h _ (by omega)
  · simp

lemma coeff_div (k : ℕ) (hk : 1 ≤ k) (f g : R) (hg : g * (1 + X ^ k) = f) (i : ℕ) :
    coeff i g = ∑ j ∈ range (i / k + 1), coeff (i - k * j) f := by
  have hg' : g = f + g * X ^ k := by
    rw [← hg, mul_add, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have c : coeff i g = coeff i f + if k ≤ i then coeff (i - k) g else 0 := by
      conv_lhs => rw [hg']
      rw [map_add, coeff_mul_X_pow']
    rw [c, sum_range_succ', Nat.mul_zero, Nat.sub_zero, add_comm]
    congr 1
    split_ifs with h
    · rw [ih (i - k) (by omega), Nat.div_eq_sub_div (by omega : 0 < k) h]
      refine sum_congr rfl fun j _ => ?_
      congr 2
      rw [Nat.mul_add, Nat.mul_one]; omega
    · rw [Nat.div_eq_of_lt (by omega), sum_range_zero]

lemma rep_div {D k : ℕ} (hk : 1 ≤ k) {p f} (h : Rep D p f) :
    Rep D (divOneSub D k p) (f * (1 + X ^ k)⁻¹) := by
  intro i hi
  rw [divOneSub, getD_map_range _ _ _ hi]
  have hg : (f * (1 + X ^ k)⁻¹) * (1 + X ^ k) = f := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [cc k (by omega)]; exact one_ne_zero),
      mul_one]
  rw [coeff_div k hk f _ hg i]
  push_cast
  exact sum_congr rfl fun j _ => h _ (by omega)

lemma Oinv (n : ℕ) : O n * (O n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [ccO]; exact one_ne_zero)

lemma rep_prod (D m : ℕ) : Rep D (prodT D m) (F m) := by
  induction m with
  | zero =>
    intro i hi
    rw [prodT, List.range_zero, List.foldl_nil, getD_map_range _ _ _ hi]
    simp [F, P, O, coeff_one]
  | succ m ih =>
    have e : prodT D (m + 1) =
        divOneSub D (2 * (m + 1) + 1) (mulOneSub D (m + 1) (prodT D m)) := by
      simp [prodT, List.range_succ, List.foldl_append]
    have eF : F (m + 1) = F m * (1 + X ^ (m + 1)) * (1 + X ^ (2 * (m + 1) + 1))⁻¹ := by
      have hO : O (m + 1) = O m * (1 + X ^ (2 * (m + 1) + 1)) := prod_range_succ _ _
      rw [F, F, P_succ, hO, PowerSeries.mul_inv_rev]
      ring
    rw [e, eF]
    exact rep_div (by omega) (rep_mul ih)

lemma coeff_sumX (G H : R) (h : G * (1 + X) = H) (K : ℕ) :
    coeff K G = ∑ i ∈ range (K + 1), coeff i H := by
  have := coeff_div 1 le_rfl H G (by rwa [pow_one]) K
  rw [this, Nat.div_one, ← sum_range_reflect (fun i => coeff i H)]
  refine sum_congr rfl fun j _ => ?_
  congr 2; omega

end Sol

open Sol in
public theorem solution : type_of% @_root_.OeisA202146.a_odd_iff := by
  intro K
  set H : R := ∑ m ∈ range (K + 1), X ^ m * F m with hH
  set G : R := ∑ n ∈ range (K + 1), X ^ n * P n ^ 2 * A n with hG
  have hGH : G * (1 + X) = H := by
    rw [hG, hH, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    have hQ : Q (n + 1) = O n * (1 + X) := by
      rw [Q, prod_range_succ', O]; simp
    have h1 := A_eq n
    rw [hQ] at h1
    have h2 := Oinv n
    rw [F]
    linear_combination (X ^ n * P n * (O n)⁻¹) * h1 - (X ^ n * P n ^ 2 * A n * (1 + X)) * h2
  have ha : ((a K : ℤ) : ZMod 2) = coeff K G := by
    rw [coeff_sumX G H hGH K]
    have e : ∀ i ∈ range (K + 1), coeff i H =
        ∑ m ∈ range (i + 1), coeff (i - m) (F m) := by
      intro i hi
      rw [mem_range] at hi
      rw [hH, map_sum]
      symm
      rw [← sum_subset (range_mono (show i + 1 ≤ K + 1 by omega))
        (f := fun m => coeff i (X ^ m * F m))]
      · refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [coeff_X_pow_mul', if_pos (by omega)]
      · intro m _ hm
        rw [mem_range] at hm
        rw [coeff_X_pow_mul', if_neg (by omega)]
    rw [sum_congr rfl e]
    have split : ∀ i, ∑ m ∈ range (i + 1), coeff (i - m) (F m) =
        coeff i (F 0) + ∑ m ∈ Icc 1 i, coeff (i - m) (F m) := by
      intro i
      have : range (i + 1) = insert 0 (Icc 1 i) := by
        ext x; simp; omega
      rw [this, sum_insert (by simp), Nat.sub_zero]
    simp only [split, sum_add_distrib]
    have one : ∑ i ∈ range (K + 1), coeff i (F 0) = 1 := by
      have : F 0 = 1 := by simp [F, P, O]
      simp [this, coeff_one]
    rw [one, a]
    push_cast
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun m hm => ?_
    rw [mem_range] at hi
    exact rep_prod K m _ (by omega)
  have hc : coeff K G = coeff K (∑ r ∈ range (K + 2), (X : R) ^ (3 * r ^ 2 + 3 * r)) := by
    have := (X_pow_dvd_iff.mp (main K)) K (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have hodd : a K % 2 = 1 ↔ ((a K : ℤ) : ZMod 2) = 1 := by
    have u : ((a K : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔
        a K % ((2 : ℕ) : ℤ) = 1 % ((2 : ℕ) : ℤ) := ZMod.intCast_eq_intCast_iff' _ _ _
    rw [Int.cast_one] at u
    rw [u]
    norm_num
  rw [hodd, ha, hc, map_sum]
  simp only [coeff_X_pow]
  constructor
  · intro h
    by_contra hne
    rw [sum_eq_zero] at h
    · exact zero_ne_one h
    · intro r _
      rw [if_neg]
      intro hr
      exact hne ⟨r, by rw [hr]; ring⟩
  · rintro ⟨n, hn⟩
    have hn2 : K = 3 * n ^ 2 + 3 * n := by rw [hn]; ring
    rw [sum_eq_single n]
    · rw [if_pos hn2]
    · intro r _ hr
      rw [if_neg]
      intro h
      apply hr
      have : 3 * r ^ 2 + 3 * r = 3 * n ^ 2 + 3 * n := by omega
      rcases lt_trichotomy r n with l | l | l
      · nlinarith
      · exact l
      · nlinarith
    · intro h
      exfalso
      apply h
      rw [mem_range]
      nlinarith
