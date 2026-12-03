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

public import Blackdrome.Statements.OEIS_A229044_1
import Blackdrome.Statements.OEIS_A229044_1

open PowerSeries OeisA229044 Finset

namespace Sol

noncomputable def ser (B : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => B.getD i 0

lemma const_ser (B : List ℤ) (h : B.getD 0 0 = 1) : constantCoeff (ser B) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simpa [ser] using h

lemma miller (f : PowerSeries ℤ) (e k : ℕ) (h0 : constantCoeff f = 1) :
    (∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i f * coeff (k + 1 - i) (f ^ e))
      = ((k + 1 : ℕ) : ℤ) * coeff (k+1) (f ^ e) := by
  have key : f * d⁄dX ℤ (f ^ e) = (e : PowerSeries ℤ) * (f ^ e * d⁄dX ℤ f) := by
    rw [Derivation.leibniz_pow]
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]; ring
  have hk := congrArg (coeff k) key
  rw [← map_natCast (C (R := ℤ)), coeff_C_mul, mul_comm (f ^ e), coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j (d⁄dX ℤ (f^e))),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (d⁄dX ℤ f) * coeff j (f^e))] at hk
  simp only [coeff_derivative] at hk
  have hI : ∀ F : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 (k+1), F i = ∑ i ∈ range (k+1), F (i+1) := by
    intro F
    rw [range_eq_Ico, Finset.sum_Ico_add' F 0 (k+1) 1]
    rfl
  have A : ∑ i ∈ range (k+1), coeff i f * (coeff (k - i + 1) (f^e) * (((k - i : ℕ) : ℤ) + 1))
      = ((k + 1 : ℕ) : ℤ) * coeff (k+1) (f ^ e)
        + ∑ i ∈ Finset.Icc 1 (k+1), ((k + 1 - i : ℕ) : ℤ) * coeff i f * coeff (k + 1 - i) (f ^ e) := by
    rw [hI, sum_range_succ', sum_range_succ (n := k)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero,
      coeff_zero_eq_constantCoeff_apply f, h0, one_mul]
    rw [add_comm]
    congr 1
    · push_cast; ring
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have h1 : k - (i+1) + 1 = k - i := by omega
      have h2 : k + 1 - (i+1) = k - i := by omega
      have h3 : ((k - (i+1) : ℕ) : ℤ) + 1 = ((k - i : ℕ) : ℤ) := by exact_mod_cast h1
      rw [h1, h2, h3]; ring
  have B : (e : ℤ) * ∑ i ∈ range (k+1), coeff (i+1) f * ((i:ℤ) + 1) * coeff (k - i) (f^e)
      = ∑ i ∈ Finset.Icc 1 (k+1), ((e * i : ℕ) : ℤ) * coeff i f * coeff (k + 1 - i) (f ^ e) := by
    rw [hI, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 : k + 1 - (i+1) = k - i := by omega
    rw [h2]; push_cast; ring
  rw [A, B] at hk
  simp only [sub_mul, sum_sub_distrib]
  rw [← hk]; ring

lemma powCoeff_eq (B : List ℤ) (e d : ℕ) (h : B.getD 0 0 = 1) :
    powCoeff B e d = coeff d (ser B ^ e) := by
  have h0 := const_ser B h
  have L : ∀ n, (List.range n).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1] = (List.range (n+1)).map (fun j => coeff j (ser B ^ e)) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.range_succ (n := n+1), List.map_append]
      simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
      congr 2
      have : (∑ i ∈ Finset.Icc 1 (n + 1),
          (((e * i : ℕ) : ℤ) - ((n + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (n+1)).map (fun j => coeff j (ser B ^ e))).getD (n + 1 - i) 0)
          = ((n + 1 : ℕ) : ℤ) * coeff (n+1) (ser B ^ e) := by
        rw [← miller (ser B) e n h0]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_Icc] at hi
        have hlt : n + 1 - i < n + 1 := by omega
        congr 1
        · simp [ser]
        · simp [List.getD_eq_getElem?_getD, hlt]
      rw [this, Int.mul_ediv_cancel_left]
      positivity
  unfold powCoeff
  rw [L]
  simp [List.getD_eq_getElem?_getD]

abbrev r2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

noncomputable def H : PowerSeries ℤ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries
noncomputable def G : PowerSeries (ZMod 2) := PowerSeries.map r2 H

lemma H_eq : H ^ 2 * X + 1 = H := by
  have := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa [H] using this

lemma G_eq : G ^ 2 * X + 1 = G := by
  have := congrArg (PowerSeries.map r2) H_eq
  simpa [G] using this

lemma frob (v : ℕ) (f : PowerSeries (ZMod 2)) :
    f ^ (2^v) = expand (2^v) (pow_ne_zero v two_ne_zero) f := by
  have sq : ∀ g : PowerSeries (ZMod 2), g ^ 2 = expand 2 two_ne_zero g := by
    intro g
    have := MvPowerSeries.map_frobenius_expand (p := 2) (hp := two_ne_zero) (f := (g : MvPowerSeries Unit (ZMod 2)))
    rw [ZMod.frobenius_zmod] at this
    simpa [expand] using this.symm
  induction v with
  | zero => simp
  | succ v ih =>
    have e : (2:ℕ)^(v+1) = 2 * 2^v := by ring
    rw [show f ^ 2^(v+1) = (f^(2^v))^2 by rw [← pow_mul, pow_succ], ih, sq,
      ← expand_mul 2 two_ne_zero (2^v) (pow_ne_zero v two_ne_zero)]
    simp only [e]

lemma vanish (v k n : ℕ) (hk : 2^v ∣ k) (hn : ¬ 2^v ∣ n) : coeff n (G ^ k) = 0 := by
  obtain ⟨q, rfl⟩ := hk
  rw [mul_comm, pow_mul, frob]
  exact coeff_expand_of_not_dvd _ _ _ hn

lemma G_even (n : ℕ) (hn : n ≠ 0) (h2 : 2 ∣ n) : coeff n G = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [← G_eq, map_add, coeff_succ_mul_X, coeff_one, if_neg hn, add_zero]
  exact vanish 1 2 m (by norm_num) (by omega)

lemma G_zero : coeff 0 G = 1 := by
  rw [← G_eq]; simp

lemma main0 (j M : ℕ) (hj : j ≠ 0) (hM : j ∣ M) : coeff (2*j) (G ^ (4*M)) = 0 := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj
  apply vanish (v+2)
  · have : 2^v ∣ M := dvd_trans (dvd_mul_right _ _) hM
    rw [pow_add, mul_comm]
    exact mul_dvd_mul (by norm_num) this
  · rw [show 2 * (2^v * o) = 2^(v+1) * o by ring, show 2^(v+2) = 2^(v+1) * 2 by ring,
      Nat.mul_dvd_mul_iff_left (by positivity)]
    exact ho.not_two_dvd_nat

lemma main1 (j M : ℕ) (hj : j ≠ 0) (hM : j ∣ M) : coeff (2*j) (G ^ (4*M+1)) = 0 := by
  rw [pow_succ', coeff_mul, sum_eq_single (0, 2*j)]
  · rw [main0 j M hj hM, mul_zero]
  · rintro ⟨p, q⟩ hpq hne
    rw [HasAntidiagonal.mem_antidiagonal] at hpq
    simp only at hpq ⊢
    by_cases hq : 2 ∣ q
    · have hp : p ≠ 0 := by
        rintro rfl; apply hne; simp at hpq; simp [hpq]
      rw [G_even p hp (by omega), zero_mul]
    · rw [vanish 1 (4*M) q (by omega) (by simpa using hq), mul_zero]
  · intro h; exact absurd (by simp) h

lemma cast2 (x : ℤ) : r2 x = if x % 2 = 1 then 1 else 0 := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · rw [if_neg (by omega)]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).2 (by omega)
  · rw [if_pos h]
    have : x = 2 * (x/2) + 1 := by omega
    rw [this]; simp [show (2 : ZMod 2) = 0 from rfl]

lemma dvdE (f : PowerSeries ℤ) (m : ℕ) (hm : 2 ≤ m) :
    ∃ q : ℤ, coeff m (f ^ ((m-1)^2)) = ((m-1)^2 : ℕ) * q ∧
      r2 q = if 2 ∣ m then coeff m (PowerSeries.map r2 f ^ ((m-1)^2))
        else coeff (m-1) (PowerSeries.map r2 f ^ ((m-1)^2 - 1) * PowerSeries.map r2 (d⁄dX ℤ f)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set E := n^2 with hE
  have hd : coeff (n+1) (f^E) * ((n:ℤ)+1) = (E:ℤ) * coeff n (f^(E-1) * d⁄dX ℤ f) := by
    rw [← coeff_derivative, Derivation.leibniz_pow, map_nsmul, smul_eq_mul, nsmul_eq_mul]
  have cop : IsCoprime (E:ℤ) ((n:ℤ)+1) := by
    refine IsCoprime.pow_left (m := 2) ?_ |> fun h => by simpa [hE] using h
    exact ⟨-1, 1, by ring⟩
  have : (E:ℤ) ∣ coeff (n+1) (f^E) := cop.dvd_of_dvd_mul_right ⟨_, hd⟩
  obtain ⟨q, hq⟩ := this
  refine ⟨q, hq, ?_⟩
  have hE0 : (E:ℤ) ≠ 0 := by
    have : n ≠ 0 := by omega
    simp [hE, this]
  split_ifs with h2
  · have hodd : Odd E := by
      have : Odd n := Nat.odd_iff.2 (by omega)
      exact this.pow
    have : r2 (E:ℤ) = 1 := by
      simpa using (ZMod.natCast_eq_one_iff_odd).2 hodd
    rw [← map_pow, coeff_map, hq, map_mul, this, one_mul]
  · have hq' : q * ((n:ℤ)+1) = coeff n (f^(E-1) * d⁄dX ℤ f) := by
      apply mul_left_cancel₀ hE0
      rw [← hd, hq]; ring
    have : r2 ((n:ℤ)+1) = 1 := by
      have : Odd (n+1) := Nat.odd_iff.2 (by omega)
      simpa using (ZMod.natCast_eq_one_iff_odd).2 this
    rw [← map_pow, ← map_mul, coeff_map, ← hq', map_mul, this, mul_one]

lemma perturb (f g : PowerSeries ℤ) (m E : ℕ) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : ∀ i < m, coeff i f = coeff i g) :
    coeff m (f^E) - coeff m (g^E) = E * (coeff m f - coeff m g) := by
  have hd : X^m ∣ f - g := by
    rw [X_pow_dvd_iff]; intro i hi; simp [h i hi]
  obtain ⟨c, hc⟩ := hd
  have hc0 : coeff m f - coeff m g = constantCoeff c := by
    rw [← map_sub, hc]
    simpa using coeff_X_pow_mul c m 0
  rw [← map_sub, ← geom_sum₂_mul f g E, hc, mul_left_comm, hc0]
  have := coeff_X_pow_mul ((∑ i ∈ range E, f ^ i * g ^ (E - 1 - i)) * c) m 0
  rw [zero_add] at this
  rw [this]
  simp [hf, hg]

lemma dG : PowerSeries.map r2 (d⁄dX ℤ H) = G^2 := by
  have h := congrArg (fun p => PowerSeries.map r2 (d⁄dX ℤ p)) H_eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_natCast, map_zero, add_zero, map_one, mul_one,
    PowerSeries.map_X] at h
  have two : ((2:ℕ) : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_natCast (C (R := ZMod 2)), show ((2:ℕ) : ZMod 2) = 0 from rfl, map_zero]
  rw [two] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  exact h.symm

lemma Hq (m : ℕ) (hm : 2 ≤ m) :
    ∃ q : ℤ, coeff m (H ^ ((m-1)^2)) = ((m-1)^2 : ℕ) * q ∧ r2 q = 0 := by
  obtain ⟨q, h1, h2⟩ := dvdE H m hm
  refine ⟨q, h1, ?_⟩
  rw [h2]
  change (if 2 ∣ m then coeff m (G ^ ((m-1)^2))
        else coeff (m-1) (G ^ ((m-1)^2 - 1) * PowerSeries.map r2 (d⁄dX ℤ H))) = 0
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    have e : (2*(i+1)-1)^2 = 4*((i+1)*i)+1 := by
      rw [show 2*(i+1)-1 = 2*i+1 by omega]; ring
    rw [e]
    exact main1 _ _ (by omega) (dvd_mul_right _ _)
  · obtain ⟨j, hj⟩ : 2 ∣ m - 1 := by omega
    have hj0 : j ≠ 0 := by omega
    have e : (m-1)^2 - 1 + 2 = 4*(j*j)+1 := by
      have : 1 ≤ (m-1)^2 := Nat.one_le_pow _ _ (by omega)
      have : (m-1)^2 = 4*(j*j) := by rw [hj]; ring
      omega
    rw [dG, ← pow_add, e, hj]
    exact main1 _ _ hj0 (dvd_mul_right _ _)

def L (n : ℕ) : List ℤ := step^[n] [1, 1]

lemma L_succ (n : ℕ) : L (n+1) = step (L n) := Function.iterate_succ_apply' _ _ _

lemma L_len (n : ℕ) : (L n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L_succ]; simp [step, ih]

lemma L_stable (n k i : ℕ) (hi : i < n + 2) : (L (n+k)).getD i 0 = (L n).getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, L_succ, ← ih]
    unfold step
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [L_len]; omega)]

lemma a_eq (n i : ℕ) (hi : i < n + 2) : (L n).getD i 0 = a i := by
  have : a i = (L (i-1)).getD i 0 := rfl
  rw [this]
  rcases le_total n (i-1) with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, L_stable n k i hi]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, L_stable (i-1) k i (by omega)]

lemma parity (m : ℕ) : r2 (a m) = coeff m G := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 2
    · interval_cases m
      · rw [a_0, G_zero, map_one]
      · rw [a_1, map_one]
        simp [G, H, catalanSeries_coeff]
    · have hm : 2 ≤ m := by omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m-2, by omega⟩
      set B := L n ++ [0] with hB
      have hlen := L_len n
      have hlow : ∀ i < n+2, B.getD i 0 = a i := by
        intro i hi
        rw [← a_eq n i hi, hB]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      have htop : B.getD (n+2) 0 = 0 := by
        simp [hB, List.getD_eq_getElem?_getD, hlen]
      have hB0 : B.getD 0 0 = 1 := by rw [hlow 0 (by omega), a_0]
      have ha : a (n+2) = -(powCoeff B ((n+2-1)^2) (n+2)) / (((n+2-1)^2 : ℕ) : ℤ) := by
        rw [← a_eq (n+1) (n+2) (by omega), L_succ]
        unfold step
        simp only [hlen, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen, hB]
      obtain ⟨q, h1, h2⟩ := dvdE (ser B) (n+2) hm
      have haq : a (n+2) = -q := by
        rw [ha, powCoeff_eq _ _ _ hB0, h1, ← mul_neg, Int.mul_ediv_cancel_left]
        have : n + 2 - 1 ≠ 0 := by omega
        exact_mod_cast pow_ne_zero 2 this

      set T : PowerSeries ℤ := H - C (coeff (n+2) H) * X^(n+2) with hT
      have Tlow : ∀ i < n+2, coeff i T = coeff i H := by
        intro i hi
        rw [hT, map_sub, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero]
      have Ttop : coeff (n+2) T = 0 := by
        rw [hT, map_sub, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, sub_self]
      have H0 : constantCoeff H = 1 := by simp [H, ← coeff_zero_eq_constantCoeff_apply, catalanSeries_coeff]
      have T0 : constantCoeff T = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, Tlow 0 (by omega), coeff_zero_eq_constantCoeff_apply, H0]
      obtain ⟨p, p1, p2⟩ := dvdE T (n+2) hm
      obtain ⟨s, s1, s2⟩ := Hq (n+2) hm
      have hE0 : ((((n+2)-1)^2 : ℕ) : ℤ) ≠ 0 := by
        have : n + 2 - 1 ≠ 0 := by omega
        exact_mod_cast pow_ne_zero 2 this
      have hps : s - p = coeff (n+2) H := by
        have := perturb H T (n+2) ((n+2-1)^2) H0 T0 (fun i hi => (Tlow i hi).symm)
        rw [s1, p1, Ttop, sub_zero, ← mul_sub] at this
        exact mul_left_cancel₀ hE0 this

      have cong : ∀ i ≤ n+2, coeff i (PowerSeries.map r2 (ser B)) = coeff i (PowerSeries.map r2 T) := by
        intro i hi
        rw [coeff_map, coeff_map]
        rcases Nat.lt_or_eq_of_le hi with h | h
        · rw [Tlow i h, show coeff i (ser B) = a i by simp only [ser, coeff_mk]; exact hlow i h, ih i h]
          simp [G]
        · subst h
          rw [Ttop, show coeff (n+2) (ser B) = 0 by simp only [ser, coeff_mk]; exact htop]
      have tr : trunc (n+3) (PowerSeries.map r2 (ser B)) = trunc (n+3) (PowerSeries.map r2 T) := by
        ext i
        simp only [coeff_trunc]
        split_ifs with h
        · exact cong i (by omega)
        · rfl
      have powc : ∀ k, ∀ i < n+3, coeff i (PowerSeries.map r2 (ser B) ^ k)
          = coeff i (PowerSeries.map r2 T ^ k) := by
        intro k i hi
        have e1 := trunc_trunc_pow (PowerSeries.map r2 (ser B)) (n+3) k
        have e2 := trunc_trunc_pow (PowerSeries.map r2 T) (n+3) k
        rw [tr, e2] at e1
        have := congrArg (fun P => Polynomial.coeff P i) e1
        simpa [coeff_trunc, hi] using this.symm
      have dc : ∀ i < n+2, coeff i (PowerSeries.map r2 (d⁄dX ℤ (ser B)))
          = coeff i (PowerSeries.map r2 (d⁄dX ℤ T)) := by
        intro i hi
        have := cong (i+1) (by omega)
        rw [coeff_map, coeff_map] at this
        rw [coeff_map, coeff_map, coeff_derivative, coeff_derivative, map_mul, map_mul, this]
      have hqp : r2 q = r2 p := by
        rw [h2, p2]
        split_ifs
        · exact powc _ _ (by omega)
        · rw [coeff_mul, coeff_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hx
          rw [powc _ x.1 (by omega), dc x.2 (by omega)]
      have : p = s - coeff (n+2) H := by omega
      rw [haq, map_neg, hqp, this, map_sub, s2, zero_sub, neg_neg]
      simp [G]

lemma G_pow2 (n : ℕ) : coeff n G = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · by_cases hm : m = 0
      · subst hm; simp only [mul_zero, G_zero, true_iff]; exact ⟨0, rfl⟩
      · rw [G_even (2*m) (by omega) (dvd_mul_right _ _)]
        refine iff_of_false zero_ne_one ?_
        rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk; omega
        · rw [pow_succ] at hk; omega
    · have e : coeff (2*m+1) G = coeff m G := by
        conv_lhs => rw [← G_eq]
        rw [map_add, coeff_succ_mul_X, coeff_one, if_neg (by omega), add_zero]
        have := frob 1 G
        simp only [pow_one] at this
        rw [this, coeff_expand_mul]
      rw [e, ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k+1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ] at hk; exact ⟨k, by omega⟩

end Sol

public theorem solution : type_of% @_root_.OeisA229044.a_odd_iff := by
  intro n
  rw [← Sol.G_pow2, ← Sol.parity, Sol.cast2]
  split_ifs with h
  · exact iff_of_true h rfl
  · exact iff_of_false h zero_ne_one
