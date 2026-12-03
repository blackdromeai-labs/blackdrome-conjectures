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
public
import Blackdrome.Statements.OEIS_A393173_1

open PowerSeries OeisA393173

namespace Bdr

def b (C : List ℤ) (n : ℕ) : ℤ := (((invStep C)^[n]) [1]).getD n 0

lemma invStep_eq (C L : List ℤ) : invStep C L =
    L ++ [-∑ k ∈ Finset.Icc 1 L.length, C.getD k 0 * L.getD (L.length - k) 0] := rfl

lemma len_inv (C : List ℤ) (n : ℕ) : (((invStep C)^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [invStep, ih]

lemma get_inv (C : List ℤ) (n i : ℕ) (h : i ≤ n) :
    (((invStep C)^[n]) [1]).getD i 0 = b C i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n+1) with h' | h'
    · rw [Function.iterate_succ_apply', invStep_eq]
      rw [List.getD_append _ _ _ _ (by rw [len_inv]; omega)]
      exact ih (by omega)
    · obtain rfl : i = n+1 := by omega
      rfl

lemma b_zero (C : List ℤ) : b C 0 = 1 := rfl

lemma b_succ (C : List ℤ) (n : ℕ) :
    b C (n+1) = -∑ k ∈ Finset.Icc 1 (n+1), C.getD k 0 * b C (n+1-k) := by
  unfold b
  rw [Function.iterate_succ_apply', invStep_eq]
  rw [List.getD_append_right _ _ _ _ (by rw [len_inv])]
  simp only [len_inv, Nat.sub_self, List.getD_cons_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [get_inv C n (n+1-k) (by omega)]
  rfl

noncomputable def P (C : List ℤ) : ℤ⟦X⟧ := mk fun k => if k = 0 then 1 else C.getD k 0

noncomputable def B (C : List ℤ) : ℤ⟦X⟧ := mk (b C)

lemma PB (C : List ℤ) : P C * B C = 1 := by
  ext m
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases m with
  | zero => simp [P, B, b_zero]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [P, B, coeff_mk, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, if_true, one_mul, Nat.sub_zero]
    rw [b_succ]
    have : ∑ k ∈ Finset.Icc 1 (m+1), C.getD k 0 * b C (m+1-k)
        = ∑ k ∈ Finset.range (m+1), C.getD (k+1) 0 * b C (m+1-(k+1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr (by congr 1)
      intro k _
      rw [Nat.add_comm 1 k]
    rw [this]
    ring

lemma step_eq (L : List ℤ) : step L = L ++ [b ((L ++ [0]).mapIdx
    (fun i c => if i = 1 then c - ((L.length : ℕ) : ℤ) ^ 2 else c)) L.length] := rfl

lemma len_step (n : ℕ) : ((step^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma get_step (n i : ℕ) (h : i ≤ n) : ((step^[n]) [1]).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n+1) with h' | h'
    · rw [Function.iterate_succ_apply', step_eq]
      rw [List.getD_append _ _ _ _ (by rw [len_step]; omega)]
      exact ih (by omega)
    · obtain rfl : i = n+1 := by omega
      rfl

def Cl (n : ℕ) : List ℤ :=
  ((step^[n]) [1] ++ [0]).mapIdx (fun i c => if i = 1 then c - (((n+1 : ℕ)) : ℤ) ^ 2 else c)

lemma a_succ (n : ℕ) : a (n+1) = b (Cl n) (n+1) := by
  unfold a
  rw [Function.iterate_succ_apply', step_eq]
  rw [List.getD_append_right _ _ _ _ (by rw [len_step])]
  simp only [len_step, Nat.sub_self, List.getD_cons_zero]
  rfl

lemma Cl_get (n k : ℕ) (hk : k ≤ n+1) :
    (Cl n).getD k 0 = (if k ≤ n then a k else 0) - (if k = 1 then (((n+1 : ℕ)) : ℤ) ^ 2 else 0) := by
  have hl : k < ((step^[n]) [1] ++ [0]).length := by simp [len_step]; omega
  have h2 : ((step^[n]) [1] ++ [0]).getD k 0 = if k ≤ n then a k else 0 := by
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by rw [len_step]; omega)]
      exact get_step n k h
    · rw [List.getD_append_right _ _ _ _ (by rw [len_step]; omega)]
      have : k - (n+1) = 0 := by omega
      simp [len_step, this]
  rw [← h2]
  unfold Cl
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getD_eq_getElem _ _ hl,
    List.getElem_mapIdx]
  split_ifs <;> simp

noncomputable def A : ℤ⟦X⟧ := mk a

noncomputable def Q (N : ℕ) : ℤ⟦X⟧ := A - C ((N : ℤ)^2) * X

lemma key (n : ℕ) (V : ℤ⟦X⟧) (hV : Q (n+1) * V = 1) : coeff (n+1) V = 0 := by
  set N := n+1 with hN
  have hd : (X : ℤ⟦X⟧)^(N+1) ∣ P (Cl n) - (Q N - C (a N) * X^N) := by
    rw [X_pow_dvd_iff]
    intro k hk
    simp only [P, Q, A, map_sub, coeff_mk, coeff_C_mul, coeff_X, coeff_X_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 : a 0 = 1 := rfl
      have : (0:ℕ) ≠ N := by omega
      simp [h0, this]
    · rw [if_neg (by omega), Cl_get n k (by omega)]
      by_cases h : k ≤ n
      · have : k ≠ N := by omega
        simp [h, this, show (N:ℤ) = (n:ℤ)+1 by rw [hN]; push_cast; ring]
      · have : k = N := by omega
        subst this
        simp [h, show (N:ℤ) = (n:ℤ)+1 by rw [hN]; push_cast; ring]
  obtain ⟨R, hR⟩ := hd
  have hP : P (Cl n) = Q N - C (a N) * X^N + X^(N+1) * R := by
    rw [← hR]; ring
  have h1 := PB (Cl n)
  rw [hP] at h1
  have h2 : V = B (Cl n) - X^N * (C (a N) * (B (Cl n) * V)) + X^(N+1) * (R * B (Cl n) * V) := by
    linear_combination (-V) * h1 + (B (Cl n)) * hV
  have hV0 : constantCoeff V = 1 := by
    have := congrArg constantCoeff hV
    have h0 : a 0 = 1 := rfl
    have hA : constantCoeff A = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [A, h0]
    simpa [Q, hA] using this
  have hB0 : constantCoeff (B (Cl n)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [B, b_zero]
  rw [h2]
  have e1 : coeff N (X^N * (C (a N) * (B (Cl n) * V))) = a N := by
    have := coeff_X_pow_mul (C (a N) * (B (Cl n) * V)) N 0
    rw [Nat.zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff_apply]
    simp [hV0, hB0]
  have e2 : coeff N (X^(N+1) * (R * B (Cl n) * V)) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [map_add, map_sub, e1, e2]
  have : coeff N (B (Cl n)) = a N := by
    simp only [B, coeff_mk]
    exact (a_succ n).symm
  rw [this]; ring

noncomputable def H : ℤ⟦X⟧ :=
  expand 2 two_ne_zero (rescale (-1 : ℤ) (map (Nat.castRingHom ℤ) catalanSeries))

lemma H_eq : H ^ 2 * (-X^2) + 1 = H := by
  have h := congrArg (fun f => expand 2 two_ne_zero
    (rescale (-1 : ℤ) (map (Nat.castRingHom ℤ) f))) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X, rescale_X, expand_X, map_neg, expand_C] at h
  unfold H
  linear_combination h

noncomputable def A0 : ℤ⟦X⟧ := 1 + X + X^2 * H

lemma inv_even : A0 * (1 - X * H) = 1 := by
  unfold A0
  linear_combination (X : ℤ⟦X⟧) * H_eq

lemma inv_odd : (A0 - X) * H = 1 := by
  unfold A0
  linear_combination (-1 : ℤ⟦X⟧) * H_eq

lemma H_odd (k : ℕ) (hk : k % 2 = 1) : coeff k H = 0 := by
  unfold H
  rw [coeff_expand_of_not_dvd]
  omega

lemma H_even (m : ℕ) : coeff (2*m) H = (-1)^m * (catalan m : ℤ) := by
  unfold H
  rw [coeff_expand_mul]
  simp [coeff_rescale]

abbrev f : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)

lemma main (n : ℕ) : f (a n) = f (coeff n A0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 : a 0 = 1 := rfl
      rw [h0]; simp [A0]
    | succ n =>
      set N := n+1 with hN

      have hA : constantCoeff A = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; simp [A]; rfl
      have hQ0 : constantCoeff (Q N) = ((1 : ℤˣ) : ℤ) := by simp [Q, hA]
      have hV : Q N * invOfUnit (Q N) 1 = 1 := mul_invOfUnit _ _ hQ0
      set V := invOfUnit (Q N) 1
      have hVN : coeff N V = 0 := key n V hV
      have hV0 : constantCoeff V = 1 := by
        have := congrArg constantCoeff hV
        rw [map_mul, hQ0] at this
        simpa using this

      obtain ⟨W, c, hW, hc, hWN, hW0⟩ : ∃ W : ℤ⟦X⟧, ∃ c : ℤ,
          (A0 - C c * X) * W = 1 ∧ f c = f ((N:ℤ)^2) ∧ coeff N W = 0 ∧ constantCoeff W = 1 := by
        rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
        · refine ⟨1 - X * H, 0, by simpa using inv_even, ?_, ?_, by simp⟩
          · have : ((N:ℤ)^2) = 4 * (m:ℤ)^2 := by rw [hm]; push_cast; ring
            rw [this, map_mul]
            have : f 4 = 0 := by decide
            simp [this]
          · rw [map_sub, hN, coeff_succ_X_mul, H_odd n (by omega)]
            simp
        · refine ⟨H, 1, by simpa using inv_odd, ?_, H_odd N (by omega), ?_⟩
          · have : ((N:ℤ)^2) = 4 * ((m:ℤ)^2 + m) + 1 := by rw [hm]; push_cast; ring
            rw [this, map_add, map_mul]
            have : f 4 = 0 := by decide
            simp [this]
          · rw [← coeff_zero_eq_constantCoeff_apply]
            have := H_even 0
            simpa using this
      have hdiff : map f V - map f W = map f V * map f W * (map f A0 - map f A) := by
        have e1 := congrArg (map f) hV
        have e2 := congrArg (map f) hW
        have ec : map f (C c) = map f (C ((N:ℤ)^2)) := by
          rw [map_C, map_C, hc]
        simp only [Q, map_mul, map_sub, map_one] at e1 e2
        rw [ec] at e2
        linear_combination (-(map f V)) * e2 + (map f W) * e1
      have hd : (X : (ZMod 4)⟦X⟧)^N ∣ map f A0 - map f A := by
        rw [X_pow_dvd_iff]
        intro k hk
        rw [map_sub, coeff_map, coeff_map]
        simp only [A, coeff_mk]
        rw [ih k hk, sub_self]
      obtain ⟨R, hR⟩ := hd
      have hRc : constantCoeff R = f (coeff N A0) - f (a N) := by
        have h := congrArg (coeff N) hR
        have h' := coeff_X_pow_mul R N 0
        rw [Nat.zero_add] at h'
        rw [h', map_sub, coeff_map, coeff_map, coeff_zero_eq_constantCoeff_apply] at h
        rw [← h]; simp [A]
      have hmc : ∀ g : ℤ⟦X⟧, constantCoeff (map f g) = f (constantCoeff g) := fun g => by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
      have h := congrArg (coeff N) hdiff
      rw [hR] at h
      have e : map f V * map f W * (X ^ N * R) = X^N * (map f V * map f W * R) := by ring
      have h' := coeff_X_pow_mul (map f V * map f W * R) N 0
      rw [Nat.zero_add] at h'
      rw [e, h', map_sub, coeff_map, coeff_map, hVN, hWN, coeff_zero_eq_constantCoeff_apply,
        map_mul, map_mul, hmc, hmc, hV0, hW0, hRc] at h
      simp only [map_zero, sub_self, map_one, one_mul] at h
      exact (sub_eq_zero.mp h.symm).symm

lemma mod4 (n : ℕ) : a n % 4 = coeff n A0 % 4 := by
  have h := main n
  exact (ZMod.intCast_eq_intCast_iff' _ _ 4).mp h

abbrev s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s_two_mul (k : ℕ) : s (2*k) = s k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rfl
  unfold s
  rw [Nat.digits_def' (by norm_num) (by omega)]
  simp

lemma s_two_mul_add (k : ℕ) : s (2*k+1) = s k + 1 := by
  unfold s
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2*k+1) % 2 = 1 := by omega
  have h2 : (2*k+1) / 2 = k := by omega
  rw [h1, h2, List.sum_cons, Nat.add_comm]

lemma s_pos (k : ℕ) : 0 < k → 0 < s k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [s_two_mul]; exact ih m (by omega) (by omega)
    · rw [s_two_mul_add]; omega

lemma s_one_iff (k : ℕ) : s k = 1 ↔ ∃ j, k = 2^j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · constructor
        · intro h; simp [s] at h
        · rintro ⟨j, hj⟩
          have := Nat.two_pow_pos j
          omega
      rw [s_two_mul, ih m (by omega)]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j+1, by rw [pow_succ]; ring⟩
      · rintro ⟨j, hj⟩
        cases j with
        | zero => simp at hj
        | succ j => exact ⟨j, by rw [pow_succ] at hj; omega⟩
    · rw [s_two_mul_add]
      constructor
      · intro h
        have : m = 0 := by
          by_contra hm
          have := s_pos m (by omega)
          omega
        exact ⟨0, by simp [this]⟩
      · rintro ⟨j, hj⟩
        cases j with
        | zero =>
          have : m = 0 := by simp at hj; omega
          subst this; simp [s]
        | succ j => rw [pow_succ] at hj; omega

lemma val_cat (m : ℕ) : padicValNat 2 (catalan m) + 1 = s (m+1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul : (m+1) * catalan m = Nat.centralBinom m := succ_mul_catalan_eq_centralBinom m
  have hc : catalan m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact Nat.centralBinom_ne_zero m hmul.symm
  have h1 := congrArg (padicValNat 2) hmul
  rw [padicValNat.mul (by omega) hc] at h1
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := m) (n := 2*m) (by omega)
  have e : 2*m - m = m := by omega
  rw [e] at h2
  have e2 : (Nat.digits 2 (2*m)).sum = s m := s_two_mul m
  rw [e2, ← Nat.centralBinom_eq_two_mul_choose] at h2
  have h3 := sub_one_mul_padicValNat_factorial (p := 2) (m+1)
  have h4 := sub_one_mul_padicValNat_factorial (p := 2) m
  rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)] at h3
  have l1 := Nat.digit_sum_le 2 m
  have l2 := Nat.digit_sum_le 2 (m+1)
  unfold s at *
  omega

lemma cat_facts (m : ℕ) :
    (catalan m % 2 = 1 ↔ s (m+1) = 1) ∧ (catalan m % 4 = 2 ↔ s (m+1) = 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := val_cat m
  have hc : catalan m ≠ 0 := by
    intro h
    have hmul := succ_mul_catalan_eq_centralBinom m
    rw [h, mul_zero] at hmul
    exact Nat.centralBinom_ne_zero m hmul.symm
  have d1 : 2 ∣ catalan m ↔ 1 ≤ padicValNat 2 (catalan m) := by
    have := padicValNat_dvd_iff_le (p := 2) (n := 1) hc
    simpa using this
  have d2 : 4 ∣ catalan m ↔ 2 ≤ padicValNat 2 (catalan m) := by
    have := padicValNat_dvd_iff_le (p := 2) (n := 2) hc
    simpa using this
  omega

end Bdr

open Bdr in
public theorem solution : type_of% @_root_.OeisA393173.a_mod := by
  intro n hn
  have h4 := mod4 n
  have h2 : a n % 2 = coeff n A0 % 2 := by omega
  rw [h2, h4]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have hco : coeff (2*(m+1)) A0 = (-1)^m * (catalan m : ℤ) := by
      have e : 2*(m+1) = 2*m+2 := by ring
      rw [e]
      unfold A0
      rw [map_add, map_add, coeff_X_pow_mul, H_even, coeff_one, coeff_X,
        if_neg (by omega), if_neg (by omega)]
      simp
    rw [hco]
    have hc := cat_facts m
    have hdiv : 2*(m+1)/2 = m+1 := by omega
    have hpow : (∃ j, 2*(m+1) = 2^j) ↔ ∃ j, m+1 = 2^j := by
      rw [← s_one_iff, ← s_one_iff, s_two_mul]
    rw [hdiv, hpow, ← s_one_iff]
    have hev : Even (2*(m+1)) := even_two_mul _
    simp only [hev, true_and]
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;>
      refine ⟨?_, ?_⟩
    · rw [← hc.1]; omega
    · change _ ↔ s (m+1) = 2
      rw [← hc.2]; omega
    · rw [← hc.1]; omega
    · change _ ↔ s (m+1) = 2
      rw [← hc.2]; omega
  · have hnev : ¬ Even (2*k+1) := by simp [parity_simps]
    have hpow : (∃ j, 2*k+1 = 2^j) ↔ k = 0 := by
      rw [← s_one_iff, s_two_mul_add]
      constructor
      · intro h
        by_contra hk
        have := s_pos k (by omega)
        omega
      · rintro rfl; simp [s]
    have hco : coeff (2*k+1) A0 = if k = 0 then 1 else 0 := by
      cases k with
      | zero => simp [A0, coeff_X_pow_mul']
      | succ k =>
        have e : 2*(k+1)+1 = (2*k+1)+2 := by ring
        rw [e]
        unfold A0
        rw [map_add, map_add, coeff_X_pow_mul, H_odd _ (by omega), coeff_one, coeff_X,
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp
    rw [hco, hpow]
    simp only [hnev, false_and, iff_false]
    split_ifs with h <;> simp [h]
