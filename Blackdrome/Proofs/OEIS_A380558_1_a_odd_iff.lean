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
import Blackdrome.Statements.OEIS_A380558_1

open PowerSeries OeisA380558

namespace Sol

open Classical in
noncomputable def c (m : ℕ) : ZMod 2 := if noTen m then 1 else 0

noncomputable def C : PowerSeries (ZMod 2) := PowerSeries.mk c

noncomputable def D : PowerSeries (ZMod 2) := X + C ^ 2

lemma two0 : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have := congrArg (PowerSeries.C (R := ZMod 2)) h
  rwa [map_ofNat, map_zero] at this

lemma c0 : c 0 = 0 := by
  unfold c noTen; simp

lemma c1 : c 1 = 1 := by
  unfold c noTen; simp

lemma c2 : c 2 = 0 := by
  have : ¬ noTen 2 := by
    unfold noTen
    have : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [this]; omega
  simp [c, this]

lemma c3 : c 3 = 1 := by
  have : noTen 3 := by
    unfold noTen
    have : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [this]; omega
  simp [c, this]

lemma noTen_half (n : ℕ) (hn : 4 ≤ n) : noTen n ↔ noTen (n / 2) := by
  unfold noTen
  have h1 : Nat.log 2 (n / 2) = Nat.log 2 n - 1 := Nat.log_div_base 2 n
  have h2 : 1 ≤ Nat.log 2 (n / 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h3 : Nat.log 2 n - 1 = (Nat.log 2 (n / 2) - 1) + 1 := by omega
  rw [h3, pow_succ]
  omega

open Classical in
lemma c_half (n : ℕ) (hn : 4 ≤ n) : c n = c (n / 2) := by
  unfold c
  exact if_congr (noTen_half n hn) rfl rfl

lemma sq_expand (f : PowerSeries (ZMod 2)) :
    f ^ 2 = PowerSeries.expand 2 (by norm_num) f := by
  have h := MvPowerSeries.map_frobenius_expand (p := 2) (σ := Unit) (R := ZMod 2) (by norm_num) (f := f)
  rw [ZMod.frobenius_zmod] at h
  rw [MvPowerSeries.map_id] at h
  exact h.symm

lemma coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  rw [sq_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by norm_num), PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]

lemma eqC : (1 + X) * C ^ 2 + C = X + X ^ 2 := by
  ext n
  rw [add_mul, one_mul, map_add, map_add, map_add, coeff_X, coeff_X_pow]
  cases n with
  | zero =>
    simp [coeff_sq, C, c0]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_sq, coeff_sq]
    have key : (if 2 ∣ m + 1 then coeff ((m + 1) / 2) C else 0) +
        (if 2 ∣ m then coeff (m / 2) C else 0) = c ((m+1)/2) := by
      by_cases h : 2 ∣ m
      · have h' : ¬ 2 ∣ m + 1 := by omega
        have e : (m + 1) / 2 = m / 2 := by omega
        simp [h, h', e, C]
      · have h' : 2 ∣ m + 1 := by omega
        simp [h, h', C]
    rw [key]
    simp only [C, coeff_mk]
    match m with
    | 0 => simp [c0, c1]
    | 1 => simp [c1, c2]
    | 2 =>
      simp [c1, c3]
      decide
    | k + 3 =>
      rw [← c_half (k+3+1) (by omega)]
      simp [CharTwo.add_self_eq_zero]

lemma ccC : constantCoeff C = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [C, c0]

lemma ccD : constantCoeff D = 0 := by
  simp [D, ccC]

lemma hsD : HasSubst D := HasSubst.of_constantCoeff_zero' ccD

lemma main : (1 + X ^ 2) * subst D (C ^ 2) = X ^ 2 := by
  set E := subst D C with hE
  have hEq : (1 + D) * E ^ 2 + E = D + D ^ 2 := by
    have := congrArg (substAlgHom hsD) eqC
    simp only [map_add, map_mul, map_pow, map_one, substAlgHom_X] at this
    simpa only [coe_substAlgHom, ← hE] using this
  have hE0 : constantCoeff E = 0 := constantCoeff_subst_eq_zero ccD C ccC
  have hu : constantCoeff (1 + X : PowerSeries (ZMod 2)) ≠ 0 := by simp
  set w : PowerSeries (ZMod 2) := X * (1 + X)⁻¹ with hw
  have hw1 : (1 + X) * w = X := by
    rw [hw, mul_left_comm, PowerSeries.mul_inv_cancel _ hu, mul_one]
  have hw0 : constantCoeff w = 0 := by simp [hw]
  have hD : (1 + X) * D = C := by
    unfold D
    linear_combination eqC + (X + X ^ 2 - C) * two0
  have hne : (1 + X : PowerSeries (ZMod 2)) ≠ 0 := by
    intro h; apply hu; rw [h, map_zero]
  have hwq : (1 + D) * w ^ 2 + w + (D + D ^ 2) = 0 := by
    have : (1 + X) ^ 3 * ((1 + D) * w ^ 2 + w + (D + D ^ 2)) = 0 := by
      have e : (1 + X) ^ 3 * ((1 + D) * w ^ 2 + w + (D + D ^ 2))
          = ((1 + X) + (1+X) * D) * ((1+X) * w) ^ 2 + (1+X)^2 * ((1+X) * w)
            + ((1+X)^2 * ((1+X) * D) + (1+X) * ((1+X) * D) ^ 2) := by ring
      rw [e, hw1, hD]
      linear_combination eqC + (X + X^2 + X^3 + C + C * X + C * X ^ 2 + (X ^ 2 - C)) * two0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (pow_ne_zero _ hne)
    · exact h
  have hfac : (E - w) * ((1 + D) * (E + w) + 1) = 0 := by
    linear_combination hEq - hwq + (D + D ^ 2) * two0
  have hEw : E = w := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · have := congrArg constantCoeff h
      simp [ccD, hE0, hw0] at this
  have : subst D (C ^ 2) = E ^ 2 := by
    rw [hE, ← coe_substAlgHom hsD, map_pow]
  rw [this, hEw]
  have h2 : (1 + X ^ 2 : PowerSeries (ZMod 2)) = (1 + X) ^ 2 := by
    linear_combination (-X) * two0
  rw [h2, ← mul_pow, hw1]

lemma coeffF (n : ℕ) : coeff n (subst D (C ^ 2)) = if 2 ∣ n ∧ 2 ≤ n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := congrArg (coeff n) main
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_X_pow] at h
    by_cases hn : 2 ≤ n
    · rw [if_pos hn, ih (n - 2) (by omega)] at h
      rw [eq_sub_of_add_eq h]
      by_cases h2 : n = 2
      · subst h2; simp
      · by_cases hd : 2 ∣ n
        · have : 2 ∣ n - 2 ∧ 2 ≤ n - 2 := by omega
          rw [if_neg h2, if_pos this, if_pos ⟨hd, hn⟩]
          decide
        · have : ¬ (2 ∣ n - 2 ∧ 2 ≤ n - 2) := by omega
          have h3 : ¬ (2 ∣ n ∧ 2 ≤ n) := by tauto
          rw [if_neg h2, if_neg this, if_neg h3, sub_zero]
    · rw [if_neg hn, add_zero, if_neg (by omega)] at h
      rw [h, if_neg (by omega)]

lemma D_pow_coeff_lt (n d : ℕ) (h : n < d) : coeff n (D ^ d) = 0 := by
  have : (X : PowerSeries (ZMod 2)) ^ d ∣ D ^ d := pow_dvd_pow_of_dvd (X_dvd_iff.mpr ccD) d
  exact X_pow_dvd_iff.mp this n h

lemma D_pow_coeff_self (n : ℕ) : coeff n (D ^ n) = 1 := by
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr ccC
  have : D = X * (1 + X * q ^ 2) := by unfold D; rw [hq]; ring
  rw [this, mul_pow]
  have := coeff_X_pow_mul ((1 + X * q ^ 2) ^ n) n 0
  rw [zero_add] at this
  rw [this, coeff_zero_eq_constantCoeff_apply]
  simp

noncomputable def b (n : ℕ) : ZMod 2 := coeff n (C ^ 2)

lemma rec_b (n : ℕ) (hn : 2 ≤ n) :
    b n = (if n % 2 = 0 then 1 else 0) - ∑ k ∈ Finset.Ico 2 n, b k * coeff n (D ^ k) := by
  have h := coeffF n
  rw [coeff_subst' hsD] at h
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))] at h
  swap
  · intro d hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hd
    show _ • _ = _
    rw [D_pow_coeff_lt n d (by omega), smul_zero]
  simp only [smul_eq_mul] at h
  rw [Finset.sum_range_succ, D_pow_coeff_self, mul_one,
    ← Finset.sum_range_add_sum_Ico _ hn] at h
  have b0 : b 0 = 0 := by simp [b, coeff_sq, C, c0]
  have b1 : b 1 = 0 := by simp [b, coeff_sq]
  have hs : ∑ k ∈ Finset.range 2, coeff k (C ^ 2) * coeff n (D ^ k) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change b 0 * _ + b 1 * _ = 0
    rw [b0, b1]; simp
  rw [hs, zero_add] at h
  have e : (if 2 ∣ n ∧ 2 ≤ n then (1 : ZMod 2) else 0) = if n % 2 = 0 then 1 else 0 := by
    congr 1
    apply propext; omega
  rw [e] at h
  rw [← h]
  unfold b
  ring

lemma step_length (L : List ℤ) : (step L).length = L.length + 1 := by
  simp [step]

lemma iter_length (n : ℕ) : ((step^[n]) [0]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', step_length, ih]

lemma step_getD (L : List ℤ) (i : ℕ) (h : i < L.length) : (step L).getD i 0 = L.getD i 0 := by
  unfold step
  simp only
  rw [List.getD_append _ _ _ _ h]

lemma iter_getD (n i : ℕ) (h : i ≤ n) : ((step^[n]) [0]).getD i 0 = a i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hi : i = n + 1
    · subst hi; rfl
    · rw [Function.iterate_succ_apply', step_getD _ _ (by rw [iter_length]; omega), ih (by omega)]

lemma getD_map_range (f : ℕ → ℤ) (m j : ℕ) (h : j < m) :
    ((List.range m).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, h]

lemma fold_coeff (n : ℕ) (u : List ℤ) (k : ℕ) : ∀ j ≤ n,
    ((List.range k).foldl (fun P _ => mulT n P u) [1]).getD j 0
      = coeff j ((PowerSeries.mk fun i => u.getD i 0) ^ k) := by
  induction k with
  | zero =>
    intro j _
    cases j <;> simp [coeff_one]
  | succ k ih =>
    intro j hj
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    conv_lhs => rw [mulT]
    rw [getD_map_range _ _ _ (by omega), pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ih i (by omega), coeff_mk]

lemma pow_coeff_congr (f g : PowerSeries (ZMod 2)) (n k : ℕ) (hk : 2 ≤ k)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : ∀ j < n, coeff j f = coeff j g) : coeff n (f ^ k) = coeff n (g ^ k) := by
  have h1 : (X : PowerSeries (ZMod 2)) ^ n ∣ f - g :=
    X_pow_dvd_iff.mpr fun j hj => by rw [map_sub, h j hj, sub_self]
  have h2 : (X : PowerSeries (ZMod 2)) ∣ ∑ i ∈ Finset.range k, f ^ i * g ^ (k - 1 - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h0 : i = 0
    · exact dvd_mul_of_dvd_right (dvd_pow (X_dvd_iff.mpr hg) (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_pow (X_dvd_iff.mpr hf) h0) _
  have h3 : (X : PowerSeries (ZMod 2)) ^ (n + 1) ∣ f ^ k - g ^ k := by
    rw [← geom_sum₂_mul f g k, pow_succ, mul_comm (X ^ n)]
    exact mul_dvd_mul h2 h1
  have := X_pow_dvd_iff.mp h3 n (by omega)
  rwa [map_sub, sub_eq_zero] at this

lemma a_eq_b (n : ℕ) : ((a n : ℤ) : ZMod 2) = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [OeisA380558.a_0]; simp [b, coeff_sq, C, c0]
    | 1, _ =>
      rw [OeisA380558.a_1]; simp [b, coeff_sq]
    | m + 2, ih =>
      set n := m + 2 with hn
      have hn2 : 2 ≤ n := by omega
      set L := (step^[m+1]) [0] with hL
      have hlen : L.length = n := by rw [hL, iter_length]
      have ha : a n = (step L).getD n 0 := by
        unfold a
        rw [hn, Function.iterate_succ_apply']
      have hget : ∀ i < n, L.getD i 0 = a i := fun i hi => iter_getD _ _ (by omega)
      set u : List ℤ := (List.range (n + 1)).map fun i => (if i = 1 then 1 else 0) - L.getD i 0
        with hu
      have hstep : (step L).getD n 0 = (if n % 2 = 0 then 1 else 0) -
          ∑ k ∈ Finset.Ico 2 n, L.getD k 0 *
            ((List.range k).foldl (fun P _ => mulT n P u) [1]).getD n 0 := by
        unfold step
        simp only [hlen]
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl
      rw [ha, hstep, rec_b n hn2, Int.cast_sub, Int.cast_sum]
      congr 1
      · split_ifs <;> simp
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [Int.cast_mul, hget k hk.2, ih k hk.2, fold_coeff n u k n le_rfl]
      congr 1
      have hm := coeff_map (Int.castRingHom (ZMod 2)) n ((PowerSeries.mk fun i => u.getD i 0) ^ k)
      rw [eq_intCast] at hm
      rw [← hm, map_pow]
      have hV : ∀ j < n, coeff j (PowerSeries.map (Int.castRingHom (ZMod 2))
          (PowerSeries.mk fun i => u.getD i 0)) = coeff j D := by
        intro j hj
        rw [coeff_map, coeff_mk, hu, getD_map_range _ _ _ (by omega), hget j hj,
          eq_intCast, Int.cast_sub, ih j hj]
        unfold D b
        rw [map_add, coeff_X, CharTwo.sub_eq_add]
        split_ifs <;> simp
      refine pow_coeff_congr _ _ n k hk.1 ?_ ccD hV
      rw [← coeff_zero_eq_constantCoeff_apply, hV 0 (by omega), coeff_zero_eq_constantCoeff_apply,
        ccD]

end Sol

theorem solution : type_of% @_root_.OeisA380558.a_odd_iff := by
  intro n hn
  have h := Sol.a_eq_b n
  have h1 : a n % 2 = 1 ↔ ((a n : ℤ) : ZMod 2) = 1 := by
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  rw [h1, h, Sol.b, Sol.coeff_sq]
  by_cases hd : 2 ∣ n
  · simp [hd, Sol.C, Sol.c]
  · simp [hd]
