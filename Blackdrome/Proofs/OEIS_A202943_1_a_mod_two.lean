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
import Blackdrome.Statements.OEIS_A202943_1

namespace OeisA202943Sol
open OeisA202943 PowerSeries

def Rf {S : Type*} [CommRing S] (f : ℕ → S) (n : ℕ) : S :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i + j ≤ n ∧ 0 < i + j then f i * f j * f (n - i - j) else 0

def cc (n : ℕ) : ℤ := (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) * 2 ^ (n * (n - 1))

lemma step_length (L : List ℤ) : (step L).length = L.length + 1 := by
  simp [step]

lemma iter_length (n : ℕ) : ((step^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', step_length, ih]

lemma step_getD_lt (L : List ℤ) (i : ℕ) (h : i < L.length) :
    (step L).getD i 0 = L.getD i 0 := by
  simp only [step]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma iter_getD (n k : ℕ) (hk : k ≤ n) : ((step^[n]) [1]).getD k 0 = a k := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n+1) with h | h
    · rw [Function.iterate_succ_apply', step_getD_lt _ _ (by rw [iter_length]; exact h),
        ih (by omega)]
    · obtain rfl : k = n + 1 := by omega
      rfl

lemma a_succ (n : ℕ) : a (n+1) = (cc (n+1) - Rf a (n+1)) / 3 := by
  have hL := iter_length n
  have hR : (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
      if i + j ≤ n+1 ∧ 0 < i + j then ((step^[n]) [1]).getD i 0 * ((step^[n]) [1]).getD j 0 *
        ((step^[n]) [1]).getD (n + 1 - i - j) 0 else 0) = Rf a (n+1) := by
    unfold Rf
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.mem_range] at hi hj
    split_ifs with h
    · rw [iter_getD n i (by omega), iter_getD n j (by omega), iter_getD n _ (by omega)]
    · rfl
  show ((step^[n+1]) [1]).getD (n+1) 0 = _
  rw [Function.iterate_succ_apply']
  simp only [step, hL]
  rw [hR]
  simp [List.getD_eq_getElem?_getD, hL, cc]

lemma coeff_cube {S : Type*} [CommRing S] (f : ℕ → S) (hf : f 0 = 1) (m : ℕ) (hm : 0 < m) :
    coeff m ((mk f)^3) = 3 * f m + Rf f m := by
  have h1 : (mk f)^3 = mk f * (mk f * mk f) := by ring
  rw [h1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]
  set T : ℕ → ℕ → S := fun i j => if i + j ≤ m then f i * f j * f (m - i - j) else 0 with hT
  have key : ∀ i ∈ Finset.range (m+1), f i * ∑ j ∈ Finset.range (m - i + 1), f j * f (m - i - j)
      = ∑ j ∈ Finset.range (m+1), T i j := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (g := fun j => T i j)]
    · apply Finset.sum_subset
      · intro j; simp only [Finset.mem_range]; omega
      · intro j _ hj; simp only [Finset.mem_range] at hj; simp only [hT]
        rw [if_neg (by omega)]
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [hT]
      rw [if_pos (by omega)]; ring
  rw [Finset.sum_congr rfl key]
  rw [Finset.sum_range_succ]
  have hlast : ∑ j ∈ Finset.range (m+1), T m j = f m := by
    rw [Finset.sum_eq_single 0]
    · simp [hT, hf]
    · intro j _ hj; simp only [hT]; rw [if_neg (by omega)]
    · intro h; simp at h
  rw [hlast]
  simp_rw [Finset.sum_range_succ (fun j => T _ j) m]
  rw [Finset.sum_add_distrib]
  have hcol : ∑ i ∈ Finset.range m, T i m = f m := by
    rw [Finset.sum_eq_single 0]
    · simp [hT, hf]
    · intro j _ hj; simp only [hT]; rw [if_neg (by omega)]
    · intro h; simp at h; omega
  rw [hcol]
  have hsplit : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, T i j =
      (if i + j ≤ m ∧ 0 < i + j then f i * f j * f (m - i - j) else 0) +
      (if i = 0 then (if j = 0 then f m else 0) else 0) := by
    intro i _ j _
    simp only [hT]
    by_cases h0 : i = 0 <;> by_cases h1 : j = 0
    · subst h0; subst h1; simp [hf]
    · rw [if_pos h0, if_neg h1]; split_ifs <;> first | (exfalso; omega) | rfl | simp
    · rw [if_neg h0]; split_ifs <;> first | (exfalso; omega) | rfl | simp
    · rw [if_neg h0]; split_ifs <;> first | (exfalso; omega) | rfl | simp
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (hsplit i hi))]
  simp_rw [Finset.sum_add_distrib]
  have h0m : (0 : ℕ) ∈ Finset.range m := by simp; omega
  have hd : (∑ x ∈ Finset.range m, ∑ x_1 ∈ Finset.range m,
      if x = 0 then (if x_1 = 0 then f m else 0) else 0) = f m := by
    rw [Finset.sum_eq_single 0]
    · simp [h0m]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd h0m h
  rw [hd]
  unfold Rf
  ring

lemma Rf_cast {S : Type*} [CommRing S] (f : ℕ → ℤ) (m : ℕ) :
    ((Rf f m : ℤ) : S) = Rf (fun i => (f i : S)) m := by
  unfold Rf; push_cast
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp

lemma choose_eq (n : ℕ) : (2 + (n+1)).choose 2 = (n + 1 + 1) * (n + 1 + 2) / 2 := by
  rw [Nat.choose_two_right]
  congr 1
  rw [show 2 + (n+1) - 1 = n + 1 + 1 by omega, show 2 + (n+1) = n + 1 + 2 by omega, mul_comm]

lemma cc_mod9 (n : ℕ) : ((cc (n+1) : ℤ) : ZMod 9) = (((2 + (n+1)).choose 2 : ℕ) : ZMod 9) := by
  rw [choose_eq]
  unfold cc
  set C := (n + 1 + 1) * (n + 1 + 2) / 2 with hC
  push_cast
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 18 ∧ n = 18 * q + r := ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  have hev : 2 ∣ (r + 2) * (r + 3) := by
    have := Nat.even_mul_succ_self (r + 2)
    exact even_iff_two_dvd.mp this
  obtain ⟨D, hD⟩ := hev
  have hC' : C = D + 9 * (q * (18 * q + 2 * r + 5)) := by
    rw [hC]
    have : (18 * q + r + 1 + 1) * (18 * q + r + 1 + 2) = 2 * (D + 9 * (q * (18 * q + 2 * r + 5))) := by
      nlinarith [hD]
    rw [this]; simp
  rw [hC']
  have hk : ((18 * q + r + 1) * (18 * q + r)) % 6 = ((r + 1) % 6 * (r % 6)) % 6 := by
    rw [Nat.mul_mod]; congr 2 <;> omega
  have h2 : (2 : ZMod 9) ^ ((18 * q + r + 1) * (18 * q + r)) =
      2 ^ (((r + 1) % 6 * (r % 6)) % 6) := by
    rw [← hk]
    conv_lhs => rw [← Nat.div_add_mod ((18 * q + r + 1) * (18 * q + r)) 6]
    rw [pow_add, pow_mul, show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, one_mul]
  rw [h2]
  push_cast
  rw [show (9 : ZMod 9) = 0 by decide, zero_mul, add_zero]
  have hD' : (D : ZMod 9) = 5 * ((r : ZMod 9) + 2) * ((r : ZMod 9) + 3) := by
    have : ((2 * D : ℕ) : ZMod 9) = (((r + 2) * (r + 3) : ℕ) : ZMod 9) := by rw [hD]
    push_cast at this
    have h10 : (10 : ZMod 9) = 1 := by decide
    calc (D : ZMod 9) = 10 * D := by rw [h10, one_mul]
      _ = 5 * (2 * D) := by ring
      _ = _ := by rw [this]; ring
  rw [hD']
  interval_cases r <;> decide

lemma key9 (m : ℕ) (hm : 0 < m) (h : ∀ k < m, a k % 3 = 1) :
    ((cc m - Rf a m : ℤ) : ZMod 9) = 3 := by
  set h' : ℕ → ZMod 9 := fun i => if i < m then (a i : ZMod 9) else 1 with hh'
  set e : ℕ → ZMod 9 := fun i => if i < m then ((a i / 3 : ℤ) : ZMod 9) else 0 with he
  have hmk : mk h' = mk 1 + C (3 : ZMod 9) * mk e := by
    ext i
    simp only [coeff_mk, map_add, coeff_C_mul, hh', he, Pi.one_apply]
    split_ifs with hi
    · have : a i = 1 + 3 * (a i / 3) := by have := h i hi; omega
      have h2 : (a i : ZMod 9) = ((1 + 3 * (a i / 3) : ℤ) : ZMod 9) := congrArg _ this
      rw [h2]; push_cast; ring
    · simp
  have hcube : (mk h')^3 = (mk (1 : ℕ → ZMod 9))^3 := by
    rw [hmk]
    rw [show C (3 : ZMod 9) = 3 from map_ofNat C 3]
    have : (mk 1 + 3 * mk e)^3 = (mk (1 : ℕ → ZMod 9))^3 +
        9 * ((mk 1)^2 * mk e + 3 * mk 1 * (mk e)^2 + 3 * (mk e)^3) := by ring
    rw [this, show (9 : PowerSeries (ZMod 9)) = C 9 from (map_ofNat C 9).symm,
      show (9 : ZMod 9) = 0 by decide, map_zero, zero_mul, add_zero]
  have h0 : h' 0 = 1 := by simp [hh', hm, a_0]
  have hc := coeff_cube h' h0 m hm
  rw [hcube, mk_one_pow_eq_mk_choose_add, coeff_mk] at hc
  have hRf : Rf h' m = ((Rf a m : ℤ) : ZMod 9) := by
    rw [Rf_cast]; unfold Rf
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.mem_range] at hi hj
    split_ifs with hij
    · simp only [hh']; rw [if_pos hi, if_pos hj, if_pos (by omega)]
    · rfl
  have hm' : h' m = 1 := by simp [hh']
  rw [hm', hRf] at hc
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  push_cast
  rw [cc_mod9, hc]; ring

lemma mod3 (n : ℕ) : ∀ k ≤ n, a k % 3 = 1 := by
  induction n with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            rw [a_0]; rfl
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n+1) with h | h
    · exact ih k (by omega)
    · obtain rfl : k = n + 1 := by omega
      have h9 := key9 (n+1) (by omega) (fun k hk => ih k (by omega))
      have : ((cc (n+1) - Rf a (n+1) - 3 : ℤ) : ZMod 9) = 0 := by push_cast at h9 ⊢; rw [h9]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      rw [a_succ]; push_cast at this; omega

lemma exact3 (m : ℕ) (hm : 0 < m) : 3 * a m = cc m - Rf a m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h9 := key9 (n+1) (by omega) (fun k hk => mod3 n k (by omega))
  have : ((cc (n+1) - Rf a (n+1) - 3 : ℤ) : ZMod 9) = 0 := by push_cast at h9 ⊢; rw [h9]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  rw [a_succ]; push_cast at this; omega

lemma sq_eq (f : PowerSeries (ZMod 2)) :
    f^2 = mk (fun n => if 2 ∣ n then coeff (n/2) f else 0) := by
  ext n
  rw [coeff_mk]
  have h1 : coeff n (f^2) = (trunc (n+1) (f^2)).coeff n := by
    rw [coeff_trunc, if_pos (by omega)]
  rw [h1, ← trunc_trunc_pow, coeff_trunc, if_pos (by omega), ← Polynomial.coe_pow,
    Polynomial.coeff_coe]
  have hp : (trunc (n+1) f)^2 = Polynomial.expand (ZMod 2) 2 (trunc (n+1) f) := by
    rw [← Polynomial.map_frobenius_expand 2, ZMod.frobenius_zmod, Polynomial.map_id]
  rw [hp, Polynomial.coeff_expand (by norm_num), coeff_trunc]
  split_ifs with h3 h4 <;> first | rfl | (exfalso; omega)

lemma pow2 (j : ℕ) (f : PowerSeries (ZMod 2)) :
    f^(2^j) = mk (fun n => if 2^j ∣ n then coeff (n/2^j) f else 0) := by
  induction j with
  | zero => ext n; simp
  | succ j ih =>
    rw [pow_succ, pow_mul, sq_eq, ih]
    ext n
    simp only [coeff_mk]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      simp only [Nat.dvd_div_iff_mul_dvd h2, Nat.div_div_eq_div_mul, mul_comm 2 (2^j)]
    · rw [if_neg h2, if_neg]
      intro h; exact h2 (dvd_trans (dvd_mul_left 2 _) h)

def Dg (n : ℕ) : Prop := ∀ d ∈ Nat.digits 4 n, d ≤ 1

lemma Dg_iff (n : ℕ) : Dg n ↔ n % 4 ≤ 1 ∧ Dg (n / 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Dg]
  · unfold Dg
    rw [Nat.digits_def' (by norm_num) hn]
    simp

open Classical in
noncomputable def Q : PowerSeries (ZMod 2) := mk (fun n => if Dg n then 1 else 0)

lemma coeff_one_add_X_mul (G : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff (n+1) ((1 + X) * G) = coeff (n+1) G + coeff n G := by
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul]

lemma Q_eq : Q = (1 + X) * Q^4 := by
  have h4 : Q^4 = mk (fun n => if 4 ∣ n then coeff (n/4) Q else 0) := by
    rw [show (4:ℕ) = 2^2 by norm_num, pow2]
  ext n
  rcases n with _ | n
  · simp [Q, Dg]
  · rw [coeff_one_add_X_mul, h4]
    simp only [Q, coeff_mk]
    have hD := Dg_iff (n+1)
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h
    · have e1 : (n+1)/4 = n/4 := by omega
      rw [if_neg (show ¬ 4 ∣ n+1 by omega), if_pos (show 4 ∣ n by omega), zero_add]
      by_cases hx : Dg (n/4)
      · rw [if_pos (hD.mpr ⟨by omega, e1 ▸ hx⟩), if_pos hx]
      · rw [if_neg (fun h' => hx (e1 ▸ (hD.mp h').2)), if_neg hx]
    · rw [if_neg (show ¬ 4 ∣ n+1 by omega), if_neg (show ¬ 4 ∣ n by omega)]
      simp only [hD, show ¬ (n+1) % 4 ≤ 1 by omega, false_and, if_false]; rfl
    · rw [if_neg (show ¬ 4 ∣ n+1 by omega), if_neg (show ¬ 4 ∣ n by omega)]
      simp only [hD, show ¬ (n+1) % 4 ≤ 1 by omega, false_and, if_false]; rfl
    · rw [if_pos (show 4 ∣ n+1 by omega), if_neg (show ¬ 4 ∣ n by omega), add_zero]
      by_cases hx : Dg ((n+1)/4)
      · rw [if_pos (hD.mpr ⟨by omega, hx⟩), if_pos hx]
      · rw [if_neg (fun h' => hx (hD.mp h').2), if_neg hx]

lemma Q_ne : Q ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [Q, Dg] at this

lemma Q3 : (1 + X) * Q^3 = 1 := by
  have h : Q * ((1 + X) * Q^3 - 1) = 0 := by
    have := Q_eq
    linear_combination -this
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h Q_ne
  · exact sub_eq_zero.mp h

lemma two_ps : (2 : PowerSeries (ZMod 2)) = 0 := by
  rw [show (2 : PowerSeries (ZMod 2)) = C 2 from (map_ofNat C 2).symm,
    show (2 : ZMod 2) = 0 by decide, map_zero]

lemma sq_one_add (y : PowerSeries (ZMod 2)) : (1 + y)^2 = 1 + y^2 := by
  have : (1 + y)^2 = 1 + y^2 + 2 * y := by ring
  rw [this, two_ps, zero_mul, add_zero]

lemma pow11 : (1 + X : PowerSeries (ZMod 2))^11 =
    1 + X + X^2 + X^3 + X^8 + X^9 + X^10 + X^11 := by
  have h2 := sq_one_add X
  have h4 : (1 + X : PowerSeries (ZMod 2))^4 = 1 + X^4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h2, sq_one_add, ← pow_mul]
  have h8 : (1 + X : PowerSeries (ZMod 2))^8 = 1 + X^8 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul, h4, sq_one_add, ← pow_mul]
  calc (1 + X : PowerSeries (ZMod 2))^11 = (1 + X) * (1+X)^2 * (1+X)^8 := by ring
    _ = _ := by rw [h2, h8]; ring

lemma cc_mod2 (m : ℕ) (hm : 0 < m) : ((cc m : ℤ) : ZMod 2) = if m = 1 then 1 else 0 := by
  by_cases h1 : m = 1
  · subst h1; rw [if_pos rfl]; decide
  · rw [if_neg h1]; unfold cc; push_cast
    have hk : m * (m - 1) ≠ 0 := by
      apply Nat.mul_ne_zero <;> omega
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow hk, mul_zero]

lemma b_cube : (mk (fun i => (a i : ZMod 2)))^3 = 1 + X := by
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coeff_zero_eq_constantCoeff, a_0]
  · rw [coeff_cube _ (by simp [a_0]) m hm, ← Rf_cast]
    have h := congrArg (fun z : ℤ => (z : ZMod 2)) (exact3 m hm)
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at h
    have h' : (3 : ZMod 2) * (a m : ZMod 2) + ((Rf a m : ℤ) : ZMod 2) = ((cc m : ℤ) : ZMod 2) := by
      rw [h]; ring
    rw [h', cc_mod2 m hm, map_add, coeff_one, coeff_X]
    split_ifs <;> first | rfl | (exfalso; omega) | simp

lemma term (e n : ℕ) (he : e < 32) (G : PowerSeries (ZMod 2)) :
    (if e ≤ n then (if 32 ∣ n - e then coeff ((n - e) / 32) G else 0) else 0) =
      if n % 32 = e then coeff (n / 32) G else 0 := by
  split_ifs with h1 h2 h3 h3 h3 <;> first | rfl | (exfalso; omega) | rw [show (n - e) / 32 = n / 32 by omega]

def S8 : Finset ℕ := {0, 1, 2, 3, 8, 9, 10, 11}

lemma P_coeff (n : ℕ) : coeff n ((1 + X)^11 * Q^32) =
    if n % 32 ∈ S8 then coeff (n / 32) Q else 0 := by
  have h11 : (1 + X : PowerSeries (ZMod 2))^11 =
      X^0 + X^1 + X^2 + X^3 + X^8 + X^9 + X^10 + X^11 := by rw [pow11]; simp
  rw [h11, show (32:ℕ) = 2^5 by norm_num, pow2]
  simp only [add_mul, map_add, coeff_X_pow_mul', coeff_mk]
  norm_num only
  rw [term 0 n (by norm_num), term 1 n (by norm_num), term 2 n (by norm_num), term 3 n (by norm_num),
    term 8 n (by norm_num), term 9 n (by norm_num), term 10 n (by norm_num), term 11 n (by norm_num)]
  have hr : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  generalize n % 32 = r at hr ⊢
  interval_cases r <;> simp [S8]

lemma cond_iff (n : ℕ) : (∃ e ∈ S8, ∃ m : ℕ, n = e + 32 * m ∧ Dg m) ↔ n % 32 ∈ S8 ∧ Dg (n / 32) := by
  constructor
  · rintro ⟨e, he, m, rfl, hm⟩
    have he' : e < 32 := by simp [S8] at he; omega
    rw [show (e + 32 * m) % 32 = e by omega, show (e + 32 * m) / 32 = m by omega]
    exact ⟨he, hm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨n % 32, h1, n / 32, by omega, h2⟩

open Classical in
lemma main (n : ℕ) : (a n : ZMod 2) = if (n % 32 ∈ S8 ∧ Dg (n / 32)) then 1 else 0 := by
  set P : PowerSeries (ZMod 2) := (1 + X)^11 * Q^32 with hP
  have hP3 : P^3 = 1 + X := by
    calc P^3 = (1 + X) * ((1 + X) * Q^3)^32 := by rw [hP]; ring
      _ = 1 + X := by rw [Q3, one_pow, mul_one]
  set B : PowerSeries (ZMod 2) := mk (fun i => (a i : ZMod 2)) with hB
  have hB3 : B^3 = 1 + X := b_cube
  have hBP : B = P := by
    have h0 : (B - P) * (B^2 + B * P + P^2) = 0 := by
      have : (B - P) * (B^2 + B * P + P^2) = B^3 - P^3 := by ring
      rw [this, hB3, hP3, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hc := congrArg (coeff 0) h
      have hBc : coeff 0 B = 1 := by simp [hB, a_0]
      have hPc : coeff 0 P = 1 := by
        rw [P_coeff]; simp [S8, Q, Dg]
      rw [map_zero, show B^2 + B*P + P^2 = B*B + B*P + P*P by ring, map_add, map_add] at hc
      simp only [coeff_zero_eq_constantCoeff_apply, map_mul] at hc hBc hPc
      rw [hBc, hPc] at hc
      exact absurd hc (by decide)
  have := congrArg (coeff n) hBP
  rw [hB, coeff_mk, P_coeff] at this
  rw [this]
  simp only [Q, coeff_mk]
  split_ifs <;> first | rfl | tauto

end OeisA202943Sol

open OeisA202943Sol in
theorem solution : type_of% @_root_.OeisA202943.a_mod_two := by
  intro n
  have hm := main n
  have hc := cond_iff n
  unfold Dg at hc
  rw [show ({0, 1, 2, 3, 8, 9, 10, 11} : Finset ℕ) = S8 from rfl, hc]
  have h01 := Int.emod_two_eq_zero_or_one (OeisA202943.a n)
  have hcast : ((OeisA202943.a n : ℤ) : ZMod 2) = ((OeisA202943.a n % 2 : ℤ) : ZMod 2) :=
    (ZMod.intCast_mod _ 2).symm
  rw [hcast] at hm
  unfold Dg at hm
  rcases h01 with h | h <;> rw [h] at hm ⊢ <;> split_ifs at hm with hh <;>
    simp_all <;> exact absurd hm (by decide)
