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

public import Blackdrome.Statements.OEIS_A375449_1
import Blackdrome.Statements.OEIS_A375449_1

open PowerSeries OeisA375449

namespace BdrSol

noncomputable def F : PowerSeries ℤ := PowerSeries.mk a

lemma len (n : ℕ) : ((step^[n]) [0]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma step_getD (L : List ℤ) (i : ℕ) (h : i < L.length) : (step L).getD i 0 = L.getD i 0 := by
  unfold step
  exact List.getD_append _ _ _ _ h

lemma getD_iter (n i : ℕ) (h : i ≤ n) : ((step^[n]) [0]).getD i 0 = a i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n+1) with h' | h'
    · rw [Function.iterate_succ_apply', step_getD _ _ (by rw [len]; exact h')]
      exact ih (by omega)
    · have : i = n + 1 := by omega
      subst this; rfl

lemma mulT_getD (d : ℕ) (p q : List ℤ) (k : ℕ) (hk : k ≤ d) :
    (mulT d p q).getD k 0 = ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
  unfold mulT
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

lemma pow_getD (d : ℕ) (L : List ℤ) (hL : ∀ k ≤ d, L.getD k 0 = a k) (j : ℕ) :
    ∀ k ≤ d, ((List.range j).foldl (fun P _ => mulT d P L) [1]).getD k 0 = coeff k (F ^ j) := by
  induction j with
  | zero =>
    intro k _
    cases k <;> simp [coeff_one]
  | succ j ih =>
    intro k hk
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mulT_getD _ _ _ _ hk, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x (F^j) * coeff y F)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ih i (by omega), hL (k - i) (by omega)]
    simp [F]

noncomputable def T (m j : ℕ) : ℤ := coeff m (X * derivative ℤ F * F ^ j)

lemma coeff_XD (i : ℕ) : coeff i (X * derivative ℤ F) = (i : ℤ) * a i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp [F, mul_comm]

lemma a0 : a 0 = 0 := rfl

lemma coeff_pow_zero (d j : ℕ) (h : d < j) : coeff d (F ^ j) = 0 := by
  have hX : X ∣ F := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
    simp [F, a0]
  have := pow_dvd_pow_of_dvd hX j
  exact (X_pow_dvd_iff.mp this) d h

lemma T_sum (m j : ℕ) (hj : 1 ≤ j) :
    T m j = ∑ i ∈ Finset.Ico 1 m, (i : ℤ) * a i * coeff (m - i) (F ^ j) := by
  unfold T
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => coeff x (X * derivative ℤ F) * coeff y (F^j))]
  simp only [coeff_XD]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_Ico, Finset.mem_range] at hx hx'
    rcases Nat.eq_zero_or_pos x with h | h
    · simp [h]
    · have : x = m := by omega
      rw [this, Nat.sub_self, coeff_pow_zero 0 j (by omega), mul_zero]

lemma rec_a (m : ℕ) (hm : 1 ≤ m) :
    a m = (m : ℤ) ^ m - ∑ j ∈ Finset.Ico 1 m, (m:ℤ) ^ (j - 1) * T m j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set L := (step^[n]) [0] with hLdef
  have hlen : L.length = n + 1 := len n
  have h1 : a (n+1) = (step L).getD (n+1) 0 := by
    unfold a
    rw [Function.iterate_succ_apply']
  have hR : (∑ i ∈ Finset.Ico 1 (n+1), (i : ℤ) * L.getD i 0 *
      ∑ j ∈ Finset.Icc 1 (n+1 - i), ((n+1 : ℕ) : ℤ) ^ j * powCoeff (n+1 - i) L j)
      = ((n+1 : ℕ) : ℤ) * ∑ j ∈ Finset.Ico 1 (n+1), ((n+1 : ℕ):ℤ) ^ (j - 1) * T (n+1) j := by
    have e : ∀ i ∈ Finset.Ico 1 (n+1), (i : ℤ) * L.getD i 0 *
        ∑ j ∈ Finset.Icc 1 (n+1 - i), ((n+1 : ℕ) : ℤ) ^ j * powCoeff (n+1 - i) L j
        = ∑ j ∈ Finset.Ico 1 (n+1), ((n+1 : ℕ) : ℤ) ^ j * ((i:ℤ) * a i * coeff (n+1-i) (F^j)) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [getD_iter n i (by omega), Finset.mul_sum]
      have : ∀ j ∈ Finset.Icc 1 (n+1 - i),
          (i:ℤ) * a i * (((n+1 : ℕ) : ℤ) ^ j * powCoeff (n+1 - i) L j)
          = ((n+1 : ℕ) : ℤ) ^ j * ((i:ℤ) * a i * coeff (n+1-i) (F^j)) := by
        intro j _
        unfold powCoeff
        rw [pow_getD (n+1-i) L (fun k hk => getD_iter n k (by omega)) j _ le_rfl]
        ring
      rw [Finset.sum_congr rfl this]
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
        omega
      · intro x hx hx'
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx hx'
        rw [coeff_pow_zero (n+1-i) x (by omega)]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [T_sum _ _ hj.1, ← Finset.mul_sum, ← mul_assoc, ← pow_succ']
    congr 2
    omega
  rw [h1]
  unfold step
  simp only
  rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero, hR,
    pow_succ', ← mul_sub, Int.mul_ediv_cancel_left]
  positivity

noncomputable def G : PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom (ZMod 2)) F

lemma coeff_G (n : ℕ) : coeff n G = (a n : ZMod 2) := by
  simp [G, F]

lemma frob (f : PowerSeries (ZMod 2)) : PowerSeries.expand 2 two_ne_zero f = f ^ 2 := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 two_ne_zero (f := f)
  rw [ZMod.frobenius_zmod 2, MvPowerSeries.map_id] at h
  exact h

lemma sq_expand (f : PowerSeries (ZMod 2)) (k : ℕ) : coeff (2*k) (f^2) = coeff k f := by
  rw [← frob, PowerSeries.coeff_expand_mul]

instance : CharP (PowerSeries (ZMod 2)) 2 :=
  charP_of_injective_ringHom (f := (C : ZMod 2 →+* PowerSeries (ZMod 2))) C_injective 2

noncomputable def B : PowerSeries (ZMod 2) := X * derivative (ZMod 2) G * (1 - G)⁻¹

lemma cc_G : constantCoeff G = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_G, a0, Int.cast_zero]

lemma B_eq : B * (1 + G) = X * derivative (ZMod 2) G := by
  unfold B
  have h : (1 : PowerSeries (ZMod 2)) + G = 1 - G := by rw [CharTwo.sub_eq_add]
  rw [h, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simp [cc_G]

lemma two0 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero

lemma dd (f : PowerSeries (ZMod 2)) : derivative (ZMod 2) (derivative (ZMod 2) f) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_zero]
  have : ∀ x : ZMod 2, ∀ n : ℕ, x * ((n+1 : ℕ) + 1) * ((n : ZMod 2) + 1) = 0 := by
    intro x n
    have h : Even ((n+2) * (n+1)) := by rw [mul_comm]; exact Nat.even_mul_succ_self (n+1)
    have h2 : (((n+2) * (n+1) : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 h
    push_cast at h2 ⊢
    linear_combination x * h2
  exact this _ n

lemma XB' : X * derivative (ZMod 2) B = B + B ^ 2 := by
  have h := congrArg (derivative (ZMod 2)) B_eq
  rw [Derivation.leibniz, Derivation.leibniz, derivative_X, dd, map_add,
    Derivation.map_one_eq_zero, zero_add] at h
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
  have hu : (1 + G) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp [cc_G] at this
  apply mul_right_cancel₀ hu
  linear_combination (X : PowerSeries (ZMod 2)) * h - (1 + B) * B_eq - X * derivative (ZMod 2) G * B * two0

lemma B_double (k : ℕ) : coeff (2*k) B = coeff k B := by
  have h := congrArg (coeff (2*k)) XB'
  have h0 : coeff (2*k) (X * derivative (ZMod 2) B) = 0 := by
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2*(k+1) = (2*k+1)+1 by ring, coeff_succ_X_mul, coeff_derivative]
      have : (((2*k+1 : ℕ) : ZMod 2) + 1) = 0 := by
        push_cast
        have : (2 : ZMod 2) = 0 := rfl
        linear_combination ((k:ZMod 2)+1) * this
      rw [this, mul_zero]
  rw [h0, map_add, sq_expand] at h
  exact (CharTwo.add_eq_zero.mp h.symm)

lemma B_coeff (n : ℕ) : coeff n B = ∑ j ∈ Finset.range n, (T n j : ZMod 2) := by
  have hB : B = X * derivative (ZMod 2) G * (∑ j ∈ Finset.range n, G ^ j) + B * G ^ n := by
    have g := geom_sum_mul_neg G n
    have e : B * (1 - G) = X * derivative (ZMod 2) G := by
      rw [CharTwo.sub_eq_add]; exact B_eq
    linear_combination (-B) * g + (∑ j ∈ Finset.range n, G ^ j) * e
  have hz : coeff n (B * G ^ n) = 0 := by
    have h1 : X ∣ B := by
      unfold B; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h2 : X ∣ G := X_dvd_iff.mpr cc_G
    have : X ^ (n+1) ∣ B * G ^ n := by
      rw [pow_succ']; exact mul_dvd_mul h1 (pow_dvd_pow_of_dvd h2 n)
    exact X_pow_dvd_iff.mp this n (by omega)
  conv_lhs => rw [hB]
  rw [map_add, hz, add_zero, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : X * derivative (ZMod 2) G * G ^ j
      = PowerSeries.map (Int.castRingHom (ZMod 2)) (X * derivative ℤ F * F ^ j) := by
    have hd : derivative (ZMod 2) G
        = PowerSeries.map (Int.castRingHom (ZMod 2)) (derivative ℤ F) := by
      ext m
      simp [coeff_derivative, G]
    rw [hd, map_mul, map_mul, map_pow, PowerSeries.map_X]
    rfl
  rw [this, coeff_map]
  rfl

lemma T1 (k : ℕ) : (T (2*k) 1 : ZMod 2) = (k : ZMod 2) * (a k : ZMod 2) := by
  have h : T (2*k) 1 = (k:ℤ) * coeff (2*k) (F^2) := by
    have e : derivative ℤ (F^2) = 2 * (derivative ℤ F * F) := by
      rw [sq, Derivation.leibniz, smul_eq_mul]; ring
    have h2 : coeff (2*k) (X * derivative ℤ (F^2)) = ((2*k : ℕ) : ℤ) * coeff (2*k) (F^2) := by
      cases k with
      | zero => simp
      | succ k =>
        rw [show 2*(k+1) = (2*k+1)+1 by ring, coeff_succ_X_mul, coeff_derivative]
        push_cast; ring
    have h3 : X * derivative ℤ (F^2) = C 2 * (X * derivative ℤ F * F ^ 1) := by
      rw [e, map_ofNat]; ring
    rw [h3, coeff_C_mul] at h2
    unfold T
    push_cast at h2
    linarith
  have hm : ((coeff (2*k) (F^2) : ℤ) : ZMod 2) = coeff (2*k) (G^2) := by
    unfold G
    rw [← map_pow, coeff_map]
    rfl
  rw [h, Int.cast_mul, hm, sq_expand, coeff_G, Int.cast_natCast]

lemma a_even (k : ℕ) (hk : 1 ≤ k) : (a (2*k) : ZMod 2) = (k : ZMod 2) * (a k : ZMod 2) := by
  have two : (2 : ZMod 2) = 0 := rfl
  have h0 : ((2*k : ℕ) : ZMod 2) = 0 := by push_cast; rw [two, zero_mul]
  rw [rec_a (2*k) (by omega), Int.cast_sub, Int.cast_pow, Int.cast_natCast, h0,
    zero_pow (by omega), zero_sub, CharTwo.neg_eq, Int.cast_sum, Finset.sum_eq_single 1]
  · simp [T1]
  · intro j hj hj1
    rw [Finset.mem_Ico] at hj
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, h0, zero_pow (by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h

lemma B_odd (k : ℕ) : coeff (2*k+1) B = 1 := by
  have two : (2 : ZMod 2) = 0 := rfl
  have h1 : ((2*k+1 : ℕ) : ZMod 2) = 1 := by push_cast; rw [two, zero_mul, zero_add]
  have h := congrArg (Int.cast : ℤ → ZMod 2) (rec_a (2*k+1) (by omega))
  rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, h1, one_pow, Int.cast_sum] at h
  have hs : ∀ j ∈ Finset.Ico 1 (2*k+1),
      ((((2*k+1 : ℕ) : ℤ) ^ (j-1) * T (2*k+1) j : ℤ) : ZMod 2) = (T (2*k+1) j : ZMod 2) := by
    intro j _
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, h1, one_pow, one_mul]
  rw [Finset.sum_congr rfl hs] at h
  have h00 : (T (2*k+1) 0 : ZMod 2) = (a (2*k+1) : ZMod 2) := by
    unfold T
    rw [pow_zero, mul_one, coeff_XD, Int.cast_mul, Int.cast_natCast, h1, one_mul]
  rw [B_coeff, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h00]
  rw [zero_add, h]
  exact sub_add_cancel _ _

lemma B_one (n : ℕ) (hn : 1 ≤ n) : coeff n B = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [B_double]; exact ih k (by omega) (by omega)
    · exact B_odd k

lemma a_odd' (m : ℕ) (hm : 1 ≤ m) : (a (2*m+1) : ZMod 2) = (a (2*m) : ZMod 2) := by
  have hB : B * (1 + X) = X := by
    ext n
    cases n with
    | zero =>
      have : constantCoeff B = 0 := by simp [B]
      simp [this]
    | succ n =>
      rw [mul_add, mul_one, map_add, coeff_succ_mul_X, B_one (n+1) (by omega), coeff_X]
      cases n with
      | zero =>
        have : constantCoeff B = 0 := by simp [B]
        simp [this]
      | succ n =>
        rw [B_one (n+1) (by omega), if_neg (by omega)]
        rfl
  have key : X * derivative (ZMod 2) G * (1 + X) = X * (1 + G) := by
    rw [← B_eq]; linear_combination (1 + G) * hB
  have h := congrArg (coeff (2*m+1)) key
  rw [mul_add, mul_one, map_add, coeff_succ_mul_X, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_derivative, map_add, coeff_one, if_neg (by omega), zero_add, coeff_G] at h
  have two : (2 : ZMod 2) = 0 := rfl
  have e1 : (((2*m : ℕ) : ZMod 2) + 1) = 1 := by push_cast; rw [two, zero_mul, zero_add]
  have e2 : coeff (2*m) (X * derivative (ZMod 2) G) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m-1, by omega⟩
    rw [show 2*(j+1) = (2*j+1)+1 by ring, coeff_succ_X_mul, coeff_derivative]
    have : (((2*j+1 : ℕ) : ZMod 2) + 1) = 0 := by
      push_cast; linear_combination ((j:ZMod 2)+1) * two
    rw [this, mul_zero]
  rw [e1, mul_one, e2, add_zero, coeff_G] at h
  exact h

lemma cast_odd (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  rw [← Int.odd_iff, ZMod.intCast_eq_one_iff_odd]

def P (n : ℕ) : Prop := ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 2 ∨ n = 2 ^ k - 1)

lemma even_char (m : ℕ) (hm : 1 ≤ m) : (a (2*m) : ZMod 2) = 1 ↔ ∃ k, 1 < k ∧ 2*m = 2^k - 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have two : (2 : ZMod 2) = 0 := rfl
    rw [a_even m hm]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · have : (((2*j : ℕ)) : ZMod 2) = 0 := by push_cast; rw [two, zero_mul]
      rw [this, zero_mul]
      constructor
      · intro h; exact absurd h zero_ne_one
      · rintro ⟨k, hk, h⟩
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k-2, by omega⟩
        rw [pow_add] at h; omega
    · have : (((2*j+1 : ℕ)) : ZMod 2) = 1 := by push_cast; rw [two, zero_mul, zero_add]
      rw [this, one_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · constructor
        · intro _; exact ⟨2, by norm_num, by norm_num⟩
        · intro _; have h1 : a 1 = 1 := by rw [rec_a 1 le_rfl]; simp
          norm_num [h1]
      · rw [a_odd' j hj, ih j (by omega) hj]
        constructor
        · rintro ⟨k, hk, h⟩
          refine ⟨k+1, by omega, ?_⟩
          have : 4 ≤ 2^k := by
            calc 4 = 2^2 := rfl
              _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
          rw [pow_succ]; omega
        · rintro ⟨k, hk, h⟩
          obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
          rw [pow_succ] at h
          refine ⟨t, ?_, by omega⟩
          by_contra hc
          have : t = 1 := by omega
          subst this
          omega

end BdrSol

open BdrSol in
public theorem solution : type_of% @_root_.OeisA375449.a_odd_iff := by
  intro n hn
  rw [cast_odd]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [even_char m (by omega)]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨k, hk, Or.inl h⟩
    · rintro ⟨k, hk, h | h⟩
      · exact ⟨k, hk, h⟩
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
        have := Nat.one_le_two_pow (n := t)
        rw [pow_succ] at h; omega
  · rw [a_odd' m (by omega), even_char m (by omega)]
    constructor
    · rintro ⟨k, hk, h⟩
      have : 4 ≤ 2^k := by
        calc 4 = 2^2 := rfl
          _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
      exact ⟨k, hk, Or.inr (by omega)⟩
    · rintro ⟨k, hk, h | h⟩
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
        rw [pow_succ] at h; omega
      · exact ⟨k, hk, by omega⟩
