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
import Blackdrome.Statements.OEIS_A365574_1

open PowerSeries OeisA365574 Finset

namespace BdAux

instance : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2

noncomputable def gg {R : Type*} [CommRing R] (k : ℕ) (f : R⟦X⟧) : R :=
  coeff (k - 1) (f ^ (k - 1) * (f - X * d⁄dX R f))

lemma coeff_X_mul_D {R : Type*} [CommRing R] (f : R⟦X⟧) (d : ℕ) :
    coeff d (X * d⁄dX R f) = (d : R) * coeff d f := by
  cases d with
  | zero => simp
  | succ d =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

lemma mul_gg {R : Type*} [CommRing R] (k : ℕ) (f : R⟦X⟧) :
    ((k + 1 : ℕ) : R) * gg (k + 1) f = coeff k (f ^ (k + 1)) := by
  have h1 := coeff_X_mul_D (f ^ (k + 1)) k
  have h2 : X * d⁄dX R (f ^ (k + 1)) = ((k + 1 : ℕ) : R⟦X⟧) * (X * (f ^ k * d⁄dX R f)) := by
    rw [Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
    ring
  rw [h2, ← map_natCast (C (R := R)), coeff_C_mul] at h1
  have h3 : f ^ k * (f - X * d⁄dX R f) = f ^ (k + 1) - X * (f ^ k * d⁄dX R f) := by ring
  unfold gg
  rw [Nat.add_sub_cancel, h3, map_sub, mul_sub, h1]
  push_cast; ring

lemma gg_congr {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (f g : R⟦X⟧)
    (h : X ^ k ∣ f - g) : gg k f = gg k g := by
  have hE : (X : R⟦X⟧) ^ k ∣ (f - X * d⁄dX R f) - (g - X * d⁄dX R g) := by
    rw [X_pow_dvd_iff] at h ⊢
    intro d hd
    have := h d hd
    rw [map_sub] at this
    rw [map_sub, map_sub, map_sub, coeff_X_mul_D, coeff_X_mul_D, sub_eq_zero.mp this]
    ring
  have hP : (X : R⟦X⟧) ^ k ∣ f ^ (k - 1) - g ^ (k - 1) := h.trans (sub_dvd_pow_sub_pow _ _ _)
  have : (X : R⟦X⟧) ^ k ∣ f ^ (k - 1) * (f - X * d⁄dX R f) - g ^ (k - 1) * (g - X * d⁄dX R g) := by
    have e : f ^ (k - 1) * (f - X * d⁄dX R f) - g ^ (k - 1) * (g - X * d⁄dX R g)
        = (f ^ (k - 1) - g ^ (k - 1)) * (f - X * d⁄dX R f)
          + g ^ (k - 1) * ((f - X * d⁄dX R f) - (g - X * d⁄dX R g)) := by ring
    rw [e]
    exact dvd_add (hP.mul_right _) (hE.mul_left _)
  have := X_pow_dvd_iff.mp this (k - 1) (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

lemma gg_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (f : R⟦X⟧) :
    gg k (PowerSeries.map φ f) = φ (gg k f) := by
  have hD : X * d⁄dX S (PowerSeries.map φ f) = PowerSeries.map φ (X * d⁄dX R f) := by
    ext d
    rw [coeff_X_mul_D, coeff_map, coeff_map, coeff_X_mul_D, map_mul, map_natCast]
  unfold gg
  rw [hD, ← map_pow, ← map_sub, ← map_mul, coeff_map]

lemma invT_length (d : ℕ) (L : List ℤ) : (invT d L).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [invT, ih]

lemma invT_stable (L : List ℤ) (d j : ℕ) (h : j ≤ d) :
    (invT d L).getD j 0 = (invT j L).getD j 0 := by
  induction d with
  | zero => obtain rfl : j = 0 := by omega
            rfl
  | succ d ih =>
    rcases Nat.lt_or_ge j (d + 1) with h' | h'
    · rw [← ih (by omega)]
      simp only [invT]
      rw [List.getD_append]
      rw [invT_length]; omega
    · obtain rfl : j = d + 1 := by omega
      rfl

lemma invT_zero (L : List ℤ) (d : ℕ) : (invT d L).getD 0 0 = 1 := by
  rw [invT_stable L d 0 (by omega)]; rfl

lemma invT_rec (L : List ℤ) (d j : ℕ) (h : j + 1 ≤ d) :
    (invT d L).getD (j + 1) 0
      = -∑ i ∈ Finset.Icc 1 (j + 1), L.getD i 0 * (invT d L).getD (j + 1 - i) 0 := by
  rw [invT_stable L d _ h]
  have : (invT (j + 1) L).getD (j + 1) 0
      = -∑ i ∈ Finset.Icc 1 (j + 1), L.getD i 0 * (invT j L).getD (j + 1 - i) 0 := by
    simp only [invT]
    rw [List.getD_append_right _ _ _ _ (by rw [invT_length])]
    simp [invT_length]
  rw [this]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [invT_stable L j _ (by omega), invT_stable L d _ (by omega)]

lemma sum_range_eq_Icc (F : ℕ → ℤ) (j : ℕ) :
    ∑ i ∈ range (j + 1), F i = F 0 + ∑ i ∈ Icc 1 j, F i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rfl

lemma invT_mul (L : List ℤ) (hL : L.getD 0 0 = 1) (d : ℕ) :
    X ^ (d + 1) ∣ PowerSeries.mk (fun i => L.getD i 0) * PowerSeries.mk (fun i => (invT d L).getD i 0) - 1 := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rw [sum_range_eq_Icc]
  cases j with
  | zero =>
    rw [hL, Nat.sub_zero, invT_zero]
    simp
  | succ j =>
    rw [hL, Nat.sub_zero, invT_rec L d j (by omega)]
    simp

lemma miller {R : Type*} [CommRing R] (f : R⟦X⟧) (hf : coeff 0 f = 1) (e k : ℕ) :
    ((k + 1 : ℕ) : R) * coeff (k + 1) (f ^ e)
      = ∑ i ∈ Icc 1 (k + 1), (((e * i : ℕ) : R) - ((k + 1 - i : ℕ) : R)) * coeff i f
          * coeff (k + 1 - i) (f ^ e) := by
  have key : f * (X * d⁄dX R (f ^ e)) = (e : R⟦X⟧) * ((X * d⁄dX R f) * f ^ e) := by
    cases e with
    | zero => simp
    | succ e =>
      rw [Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
      ring
  have h := congrArg (coeff (k + 1)) key
  rw [← map_natCast (C (R := R)), coeff_C_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_X_mul_D] at h
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
  have h0 : coeff 0 f * (((k + 1 - 0 : ℕ) : R) * coeff (k + 1 - 0) (f ^ e))
      - (e : R) * (((0 : ℕ) : R) * coeff 0 f * coeff (k + 1 - 0) (f ^ e))
      = ((k + 1 : ℕ) : R) * coeff (k + 1) (f ^ e) := by
    rw [hf]; simp
  rw [h0, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

lemma powCoeff_eq (B : List ℤ) (hB : B.getD 0 0 = 1) (e d : ℕ) :
    powCoeff B e d = coeff d ((PowerSeries.mk (fun i => B.getD i 0)) ^ e) := by
  set f : ℤ⟦X⟧ := PowerSeries.mk (fun i => B.getD i 0) with hf
  have hf0 : coeff 0 f = 1 := by simp [hf, ← List.getD_eq_getElem?_getD, hB]
  have main : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]
      = (List.range (d + 1)).map (fun j => coeff j (f ^ e)) := by
    intro d
    induction d with
    | zero =>
      have : coeff 0 (f ^ e) = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hf0,
          one_pow]
      simp [this, -coeff_zero_eq_constantCoeff]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      conv_rhs => rw [List.range_succ, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hs : ∑ i ∈ Finset.Icc 1 (d + 1),
          (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0
            * ((List.range (d + 1)).map (fun j => coeff j (f ^ e))).getD (d + 1 - i) 0
          = ((d + 1 : ℕ) : ℤ) * coeff (d + 1) (f ^ e) := by
        rw [miller f hf0]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        have h2 : ((List.range (d + 1)).map (fun j => coeff j (f ^ e))).getD (d + 1 - i) 0
            = coeff (d + 1 - i) (f ^ e) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_range hlt]
        have h3 : coeff i f = B.getD i 0 := by rw [hf, coeff_mk]
        rw [h2, h3]
      rw [hs]
      exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold powCoeff
  rw [main, List.getD_eq_getElem _ _ (by simp)]
  simp

abbrev Ls (m : ℕ) : List ℤ := (step^[m]) [1]

lemma step_eq (L : List ℤ) : ∃ v, step L = L ++ [v] := ⟨_, rfl⟩

lemma Ls_succ (m : ℕ) : Ls (m + 1) = step (Ls m) := Function.iterate_succ_apply' _ _ _

lemma Ls_eq (m : ℕ) : Ls m = (List.range (m + 1)).map a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨v, hv⟩ := step_eq (Ls m)
    have ha : a (m + 1) = v := by
      show (Ls (m + 1)).getD (m + 1) 0 = v
      rw [Ls_succ, hv, List.getD_append_right _ _ _ _ (by simp [ih])]
      simp [ih]
    rw [Ls_succ, hv, ih, ← ha]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

lemma a_rec (m : ℕ) (hm : 1 ≤ m) :
    a m = ∑ k ∈ range (m + 1), (m.choose k : ℤ) * ((m + 2 : ℕ) : ℤ) ^ (m - k)
        * gg (k + 1) (PowerSeries.mk (fun i => (invT m (Ls (m - 1) ++ [0])).getD i 0))
      - ((m + 3 : ℕ) : ℤ) ^ (m - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hlen : (Ls p).length = p + 1 := by simp [Ls_eq]
  set I := invT (p + 1) (Ls p ++ [0]) with hI
  set Is : ℤ⟦X⟧ := PowerSeries.mk (fun i => I.getD i 0) with hIs
  set B : List ℤ := (List.range (p + 1 + 1)).map
    (fun i => I.getD i 0 + (if i = 1 then ((p + 1 + 1 + 1 : ℕ) : ℤ) else 0)) with hBdef
  have hstep : a (p + 1) = (powCoeff B (p + 1 + 1) (p + 1)
      - ((p + 1 + 1 : ℕ) : ℤ) * ((p + 1 + 1 + 2 : ℕ) : ℤ) ^ (p + 1 + 1 - 2))
        / ((p + 1 + 1 : ℕ) : ℤ) := by
    show (Ls (p + 1)).getD (p + 1) 0 = _
    rw [Ls_succ]
    unfold step
    simp only [hlen]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [hlen, Nat.sub_self, List.getD_cons_zero]
    rfl
  have hBget : ∀ i < p + 1 + 1, B.getD i 0
      = I.getD i 0 + (if i = 1 then ((p + 1 + 1 + 1 : ℕ) : ℤ) else 0) := by
    intro i hi
    rw [hBdef, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hB0 : B.getD 0 0 = 1 := by
    rw [hBget 0 (by omega), hI, invT_zero]; simp
  set n := p + 1 + 1 with hn
  have hc : powCoeff B n (p + 1)
      = coeff (p + 1) ((Is + C ((n + 1 : ℕ) : ℤ) * X) ^ n) := by
    rw [powCoeff_eq B hB0]
    have hd : (X : ℤ⟦X⟧) ^ n ∣ PowerSeries.mk (fun i => B.getD i 0) - (Is + C ((n + 1 : ℕ) : ℤ) * X) := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub, map_add, coeff_C_mul, coeff_X, coeff_mk, hIs, coeff_mk, hBget i hi]
      split <;> ring
    have := X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow _ _ n)) (p + 1) (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have hsum : coeff (p + 1) ((Is + C ((n + 1 : ℕ) : ℤ) * X) ^ n)
      = (n : ℤ) * ∑ k ∈ range n, ((p + 1).choose k : ℤ) * ((n + 1 : ℕ) : ℤ) ^ (p + 1 - k)
          * gg (k + 1) Is := by
    rw [add_pow, map_sum, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : coeff (p + 1) (Is ^ 0 * (C ((n + 1 : ℕ) : ℤ) * X) ^ (n - 0) * (n.choose 0 : ℤ⟦X⟧))
        = 0 := by
      have : (X : ℤ⟦X⟧) ^ n ∣ Is ^ 0 * (C ((n + 1 : ℕ) : ℤ) * X) ^ (n - 0) * (n.choose 0 : ℤ⟦X⟧) := by
        simp [mul_pow]
      exact X_pow_dvd_iff.mp this (p + 1) (by omega)
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have e1 : Is ^ (k + 1) * (C ((n + 1 : ℕ) : ℤ) * X) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ⟦X⟧)
        = C ((n.choose (k + 1) : ℤ) * ((n + 1 : ℕ) : ℤ) ^ (p + 1 - k))
          * (Is ^ (k + 1) * X ^ (p + 1 - k)) := by
      have : n - (k + 1) = p + 1 - k := by omega
      rw [this, mul_pow, map_mul, map_pow]
      simp only [map_natCast]
      ring
    have e2 : p + 1 = k + (p + 1 - k) := by omega
    rw [e1, coeff_C_mul]
    conv_lhs => arg 2; arg 1; arg 1; rw [e2]
    rw [coeff_mul_X_pow, ← mul_gg k Is]
    have hch : (n : ℤ) * ((p + 1).choose k : ℤ) = (n.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p + 1) k
    linear_combination (-(((n + 1 : ℕ) : ℤ) ^ (p + 1 - k) * gg (k + 1) Is)) * hch
  rw [hstep, hc, hsum, ← mul_sub, Int.mul_ediv_cancel_left _ (by positivity)]
  rfl

def P (d : ℕ) : Prop := d = 0 ∨ ∃ t, 1 ≤ t ∧ d = 2 ^ t

open Classical in
noncomputable def Bs : (ZMod 2)⟦X⟧ := PowerSeries.mk (fun d => if P d then 1 else 0)

open Classical in
noncomputable def As : (ZMod 2)⟦X⟧ := PowerSeries.mk (fun d => if P (d + 2) then 1 else 0)

lemma P_odd (d : ℕ) (h : d % 2 = 1) : ¬ P d := by
  rintro (h0 | ⟨t, ht, h'⟩)
  · omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ] at h'; omega

lemma P_double (e : ℕ) (he : 2 ≤ e) : P (2 * e) ↔ P e := by
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [pow_succ] at h
      have he' : e = 2 ^ s := by omega
      refine Or.inr ⟨s, ?_, he'⟩
      rcases s with _ | s
      · simp at he'; omega
      · omega
  · rintro (h | ⟨t, ht, h⟩)
    · omega
    · exact Or.inr ⟨t + 1, by omega, by rw [pow_succ]; omega⟩

lemma sq_expand (f : (ZMod 2)⟦X⟧) : f ^ 2 = expand 2 two_ne_zero f := by
  have := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 two_ne_zero (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at this
  exact this.symm

lemma coeff_sq (f : (ZMod 2)⟦X⟧) (d : ℕ) :
    coeff d (f ^ 2) = if 2 ∣ d then coeff (d / 2) f else 0 := by
  rw [sq_expand]
  split
  · next h =>
    obtain ⟨e, rfl⟩ := h
    rw [coeff_expand_mul, Nat.mul_div_cancel_left _ (by norm_num)]
  · next h => rw [coeff_expand_of_not_dvd _ _ _ h]

lemma Bs_eq : Bs ^ 2 + Bs = X ^ 2 := by
  ext d
  rw [map_add, coeff_sq, coeff_X_pow]
  unfold Bs
  simp only [coeff_mk]
  rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
  · rw [if_pos (dvd_mul_right 2 e), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rcases e with _ | _ | e
    · have : P 0 := Or.inl rfl
      simp [this]; decide
    · have h2 : P 2 := Or.inr ⟨1, le_refl _, rfl⟩
      have h1 : ¬ P 1 := P_odd 1 rfl
      simp [h1, h2]
    · have h := P_double (e + 1 + 1) (by omega)
      rw [if_neg (show 2 * (e + 1 + 1) ≠ 2 by omega)]
      by_cases hp : P (e + 1 + 1)
      · rw [if_pos hp, if_pos (h.mpr hp)]; exact CharTwo.add_self_eq_zero _
      · rw [if_neg hp, if_neg (mt h.mp hp), add_zero]
  · rw [if_neg (by omega), if_neg (P_odd _ (by omega)), if_neg (by omega), add_zero]

lemma Bs0 : coeff 0 Bs = 1 := by
  unfold Bs; rw [coeff_mk, if_pos (show P 0 from Or.inl rfl)]

lemma As0 : coeff 0 As = 1 := by
  unfold As; rw [coeff_mk, if_pos (show P (0 + 2) from Or.inr ⟨1, le_refl _, rfl⟩)]

lemma X2As : X ^ 2 * As = Bs + 1 := by
  ext d
  rw [coeff_X_pow_mul', map_add, coeff_one]
  rcases d with _ | _ | d
  · rw [Bs0]; simp; decide
  · unfold Bs; rw [coeff_mk, if_neg (P_odd 1 rfl)]; simp
  · rw [if_pos (by omega), if_neg (by omega), add_zero]
    unfold As Bs
    simp

lemma AB : As * Bs = 1 := by
  have h : X ^ 2 * (As * Bs) = X ^ 2 * 1 := by
    rw [← mul_assoc, X2As, mul_one, ← Bs_eq]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) h

lemma DBs : d⁄dX (ZMod 2) Bs = 0 := by
  ext d
  rw [coeff_derivative, map_zero]
  rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
  · unfold Bs; rw [coeff_mk, if_neg (P_odd _ (by omega)), zero_mul]
  · have : ((2 * e + 1 : ℕ) : ZMod 2) + 1 = 0 := by
      push_cast
      have : (2 : ZMod 2) = 0 := by decide
      linear_combination (e + 1 : ZMod 2) * this
    rw [this, mul_zero]

lemma odd_coeff (i d : ℕ) (hd : d % 2 = 1) : coeff d (Bs ^ i) = 0 := by
  have h := coeff_X_mul_D (Bs ^ i) d
  rw [Derivation.leibniz_pow, DBs] at h
  simp only [smul_zero, mul_zero, map_zero] at h
  have : (d : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod, hd, Nat.cast_one]
  rw [this, one_mul] at h
  exact h.symm

lemma q_zero (i : ℕ) (hi : 1 ≤ i) : coeff i (Bs ^ i) = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.even_or_odd' i with ⟨e, rfl | rfl⟩
    · rw [show Bs ^ (2 * e) = (Bs ^ e) ^ 2 by rw [← pow_mul, mul_comm], coeff_sq,
        if_pos (dvd_mul_right 2 e), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      exact ih e (by omega) (by omega)
    · exact odd_coeff _ _ (by omega)

lemma h_odd (j : ℕ) : coeff (2 * j) (Bs ^ (2 * j + 1)) = 1 := by
  induction j with
  | zero => simpa using Bs0
  | succ j ih =>
    have e : Bs ^ (2 * (j + 1) + 1) = Bs ^ (2 * j + 2) + X ^ 2 * Bs ^ (2 * j + 1) := by
      have h2 : Bs ^ 2 = Bs + X ^ 2 := by
        rw [← Bs_eq, add_comm (Bs ^ 2), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add, h2]
      ring
    rw [e, map_add, show 2 * (j + 1) = 2 * j + 2 by ring, q_zero _ (by omega), zero_add,
      coeff_X_pow_mul, ih]

lemma gg_Bs (k : ℕ) : gg (k + 1) Bs = if Even k then 1 else 0 := by
  unfold gg
  rw [DBs, mul_zero, sub_zero, ← pow_succ, Nat.add_sub_cancel]
  split
  · next h =>
    obtain ⟨j, rfl⟩ := h
    rw [← two_mul]; exact h_odd j
  · next h =>
    exact odd_coeff _ _ (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h))

lemma gg_pert (m : ℕ) (hm : 1 ≤ m) (c : ZMod 2) :
    gg (m + 1) (Bs + C c * X ^ m) = gg (m + 1) Bs + c := by
  unfold gg
  rw [DBs, mul_zero, sub_zero, Nat.add_sub_cancel]
  set y : (ZMod 2)⟦X⟧ := C c * X ^ m with hy
  have hD : X * d⁄dX (ZMod 2) (Bs + y) = C ((m : ZMod 2) * c) * X ^ m := by
    ext d
    rw [coeff_X_mul_D, map_add, mul_add]
    have h1 : (d : ZMod 2) * coeff d Bs = 0 := by
      rw [← coeff_X_mul_D, DBs, mul_zero, map_zero]
    rw [h1, zero_add, hy, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split
    · next h => subst h; ring
    · ring
  rw [hD]
  have hpow : (X : (ZMod 2)⟦X⟧) ^ (m + 1) ∣ (Bs + y) ^ m - Bs ^ (m - 1) * y * (m : (ZMod 2)⟦X⟧) - Bs ^ m := by
    refine dvd_trans ?_ (sq_dvd_add_pow_sub_sub y Bs m)
    rw [hy, mul_pow, ← pow_mul]
    exact (pow_dvd_pow X (by omega)).mul_left _
  set Q := (Bs + y) ^ m with hQ
  have hz : (Bs + y) - C ((m : ZMod 2) * c) * X ^ m = Bs + C ((1 - (m : ZMod 2)) * c) * X ^ m := by
    rw [hy, sub_mul, one_mul, map_sub]; ring
  rw [hz]
  have hQ0 : coeff 0 Q = 1 := by
    rw [hQ, coeff_zero_eq_constantCoeff_apply, map_pow, map_add, hy, map_mul, map_pow,
      constantCoeff_X, zero_pow (by omega), mul_zero, add_zero,
      ← coeff_zero_eq_constantCoeff_apply, Bs0, one_pow]
  have h1 : coeff m (Q * Bs) = coeff m (Bs ^ m * Bs) + (m : ZMod 2) * c := by
    have hd : (X : (ZMod 2)⟦X⟧) ^ (m + 1) ∣ Q * Bs - (Bs ^ m * Bs + C ((m : ZMod 2) * c) * (X ^ m * (Bs ^ (m - 1) * Bs))) := by
      have e : Q * Bs - (Bs ^ m * Bs + C ((m : ZMod 2) * c) * (X ^ m * (Bs ^ (m - 1) * Bs)))
          = (Q - Bs ^ (m - 1) * y * (m : (ZMod 2)⟦X⟧) - Bs ^ m) * Bs := by
        rw [hy, map_mul, map_natCast]; ring
      rw [e]; exact hpow.mul_right _
    have := X_pow_dvd_iff.mp hd m (by omega)
    rw [map_sub, sub_eq_zero, map_add, coeff_C_mul] at this
    rw [this]
    congr 1
    have := coeff_X_pow_mul (Bs ^ (m - 1) * Bs) m 0
    rw [zero_add] at this
    rw [this, ← pow_succ, coeff_zero_eq_constantCoeff_apply, map_pow,
      ← coeff_zero_eq_constantCoeff_apply, Bs0, one_pow, mul_one]
  have h2 : coeff m (Q * (C ((1 - (m : ZMod 2)) * c) * X ^ m)) = (1 - (m : ZMod 2)) * c := by
    rw [show Q * (C ((1 - (m : ZMod 2)) * c) * X ^ m)
      = C ((1 - (m : ZMod 2)) * c) * (X ^ m * Q) by ring, coeff_C_mul]
    have := coeff_X_pow_mul Q m 0
    rw [zero_add] at this
    rw [this, hQ0, mul_one]
  rw [mul_add, map_add, h1, h2, ← pow_succ]
  ring

lemma even_sum (j : ℕ) :
    ∑ k ∈ range (j + 2), (if Even k then (j + 1).choose k else 0) = 2 ^ j := by
  have h2 : ∑ k ∈ range (j + 2), (if Even k then j.choose k else 0)
      = ∑ k ∈ range (j + 1), (if Even k then j.choose k else 0) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp
  rw [Finset.sum_range_succ'] at h2 ⊢
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right] at h2 ⊢
  have h3 : ∀ i, (if Even (i + 1) then j.choose i + j.choose (i + 1) else 0)
      = (if Even (i + 1) then j.choose i else 0) + (if Even (i + 1) then j.choose (i + 1) else 0) := by
    intro i; split <;> simp
  simp only [h3]
  rw [Finset.sum_add_distrib, add_assoc, h2, ← Finset.sum_add_distrib, ← Nat.sum_range_choose]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Even i
  · simp [h, Nat.even_add_one]
  · simp [h, Nat.even_add_one]

lemma final_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m + 1), (m.choose k : ZMod 2) * (m : ZMod 2) ^ (m - k) * (if Even k then 1 else 0)
      = ((m + 1 : ℕ) : ZMod 2) ^ (m - 1) := by
  have two : (2 : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd' m with ⟨e, h | h⟩
  · have hm0 : (m : ZMod 2) = 0 := by rw [h]; push_cast; rw [two, zero_mul]
    rw [Finset.sum_eq_single m]
    · have : Even m := ⟨e, by omega⟩
      simp [this, hm0]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [hm0, zero_pow (by omega)]; ring
    · simp
  · have hm1 : (m : ZMod 2) = 1 := by rw [h]; push_cast; rw [two, zero_mul, zero_add]
    have hs := even_sum (m - 1)
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hs
    have := congrArg (fun t : ℕ => (t : ZMod 2)) hs
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat] at this
    have e2 : ((m + 1 : ℕ) : ZMod 2) = 2 := by
      push_cast; rw [hm1]; norm_num
    rw [e2, ← this]
    apply Finset.sum_congr rfl
    intro k _
    rw [hm1, one_pow, mul_one]
    split <;> simp

lemma main (m : ℕ) : ((a m : ℤ) : ZMod 2) = coeff m As := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [As0, show a 0 = 1 from rfl, Int.cast_one]
    set φ := Int.castRingHom (ZMod 2) with hφ
    set L := Ls (m - 1) ++ [0] with hL
    have hLlen : (Ls (m - 1)).length = m := by simp [Ls_eq]; omega
    have hLlt : ∀ i < m, L.getD i 0 = a i := by
      intro i hi
      rw [hL, List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp [Ls_eq]
    have hLm : L.getD m 0 = 0 := by
      rw [hL, List.getD_append_right _ _ _ _ (by omega)]
      simp [hLlen]
    set Is : ℤ⟦X⟧ := PowerSeries.mk (fun i => (invT m L).getD i 0) with hIs
    set J := PowerSeries.map φ Is with hJ
    set P0 := PowerSeries.map φ (PowerSeries.mk (fun i => L.getD i 0)) with hP0
    set c := coeff m As with hc
    have hPJ : X ^ (m + 1) ∣ P0 * J - 1 := by
      have h := invT_mul L (by rw [hLlt 0 hm]; rfl) m
      have := map_dvd (PowerSeries.map φ) h
      simpa only [map_pow, map_X, map_sub, map_mul, map_one] using this
    have hPA : X ^ (m + 1) ∣ P0 - (As + C c * X ^ m) := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub, map_add, coeff_C_mul, coeff_X_pow, hP0, coeff_map, coeff_mk]
      rcases Nat.lt_or_ge i m with h | h
      · rw [hLlt i h, if_neg (by omega), mul_zero, add_zero, hφ]
        simp only [eq_intCast]
        rw [ih i h, sub_self]
      · obtain rfl : i = m := by omega
        rw [hLm, if_pos rfl, map_zero, mul_one, ← hc, zero_sub, neg_eq_zero]
        exact CharTwo.add_self_eq_zero _
    have hAB' : X ^ (m + 1) ∣ (As + C c * X ^ m) * (Bs + C c * X ^ m) - 1 := by
      have e : (As + C c * X ^ m) * (Bs + C c * X ^ m) - 1
          = X ^ m * (C c * (As + Bs)) + C c * C c * X ^ (m + m) := by
        have : As * Bs - 1 = 0 := by rw [AB, sub_self]
        rw [pow_add]; linear_combination this
      rw [e]
      refine dvd_add ?_ ((pow_dvd_pow X (by omega)).mul_left _)
      rw [pow_succ]
      refine mul_dvd_mul_left _ ?_
      rw [X_dvd_iff, map_mul, map_add, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, As0, Bs0,
        CharTwo.add_self_eq_zero, mul_zero]
    have hJB : X ^ (m + 1) ∣ J - (Bs + C c * X ^ m) := by
      have h1 : X ^ (m + 1) ∣ P0 * (J - (Bs + C c * X ^ m)) := by
        have e : P0 * (J - (Bs + C c * X ^ m))
            = (P0 * J - 1) - ((As + C c * X ^ m) * (Bs + C c * X ^ m) - 1)
              - (P0 - (As + C c * X ^ m)) * (Bs + C c * X ^ m) := by ring
        rw [e]
        exact dvd_sub (dvd_sub hPJ hAB') (hPA.mul_right _)
      have hu : IsUnit P0 := by
        rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hP0, coeff_map,
          coeff_mk, hLlt 0 hm, show a 0 = 1 from rfl, map_one]
        exact isUnit_one
      exact (hu.dvd_mul_left).mp h1
    have hlow : ∀ k < m, gg (k + 1) J = if Even k then 1 else 0 := by
      intro k hk
      rw [← gg_Bs]
      apply gg_congr _ (by omega)
      have h1 : X ^ (k + 1) ∣ J - (Bs + C c * X ^ m) := (pow_dvd_pow X (by omega)).trans hJB
      have h2 : (X : (ZMod 2)⟦X⟧) ^ (k + 1) ∣ C c * X ^ m := (pow_dvd_pow X (by omega)).mul_left _
      have := dvd_add h1 h2
      rwa [show J - (Bs + C c * X ^ m) + C c * X ^ m = J - Bs by ring] at this
    have htop : gg (m + 1) J = (if Even m then 1 else 0) + c := by
      rw [gg_congr (m + 1) (by omega) _ _ hJB, gg_pert m hm, gg_Bs]
    have hrec := congrArg φ (a_rec m hm)
    rw [← hL, ← hIs] at hrec
    simp only [map_sub, map_sum, map_mul, map_pow, map_natCast, ← gg_map, ← hJ] at hrec
    have two : (2 : ZMod 2) = 0 := by decide
    have c2 : ((m + 2 : ℕ) : ZMod 2) = (m : ZMod 2) := by push_cast; rw [two, add_zero]
    have c3 : ((m + 3 : ℕ) : ZMod 2) = ((m + 1 : ℕ) : ZMod 2) := by
      push_cast; linear_combination two
    rw [c2, c3] at hrec
    have hs : ∑ k ∈ range (m + 1), (m.choose k : ZMod 2) * (m : ZMod 2) ^ (m - k) * gg (k + 1) J
        = ((m + 1 : ℕ) : ZMod 2) ^ (m - 1) + c := by
      rw [← final_sum m hm, Finset.sum_range_succ, Finset.sum_range_succ _ m, htop]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hlow k (Finset.mem_range.mp hk)])]
      rw [Nat.choose_self, Nat.sub_self]
      push_cast; ring
    rw [hs, add_sub_cancel_left] at hrec
    simpa [hφ] using hrec

end BdAux

theorem solution : type_of% @_root_.OeisA365574.a_odd_iff := by
  intro k
  have h := BdAux.main k
  have h1 : a k % 2 = 1 ↔ ((a k : ℤ) : ZMod 2) = 1 := by
    have := ZMod.intCast_eq_intCast_iff' (a k) 1 2
    rw [Int.cast_one] at this
    rw [this]
    norm_num
  rw [h1, h]
  have h2 : coeff k BdAux.As = 1 ↔ BdAux.P (k + 2) := by
    unfold BdAux.As
    rw [coeff_mk]
    split
    · next hp => simp [hp]
    · next hp => simp [hp]
  rw [h2]
  constructor
  · rintro (h0 | ⟨t, ht, ht'⟩)
    · omega
    · exact ⟨t, ht, by omega⟩
  · rintro ⟨n, hn, rfl⟩
    refine Or.inr ⟨n, hn, ?_⟩
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
