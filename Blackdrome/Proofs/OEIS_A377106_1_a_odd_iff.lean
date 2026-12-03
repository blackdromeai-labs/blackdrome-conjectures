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
import Blackdrome.Statements.OEIS_A377106_1

open PowerSeries OeisA377106

namespace BdrSol

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (R : Type) [CommRing R]

noncomputable def toPS (p : List ℤ) : PowerSeries R := PowerSeries.mk fun n => ((p.getD n 0 : ℤ) : R)

lemma coeff_toPS (p : List ℤ) (n : ℕ) : coeff n (toPS R p) = ((p.getD n 0 : ℤ) : R) := by
  simp [toPS]

lemma getD_map_range (f : ℕ → ℤ) (d k : ℕ) (hk : k < d) :
    ((List.range d).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

lemma mulT_dvd (d : ℕ) (p q : List ℤ) :
    (X : PowerSeries R) ^ (d + 1) ∣ toPS R (mulT d p q) - toPS R p * toPS R q := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, sub_eq_zero, coeff_toPS, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold mulT
  rw [getD_map_range _ _ _ hk]
  simp [coeff_toPS]

lemma fold_dvd (d : ℕ) (U : List ℤ) (j : ℕ) :
    (X : PowerSeries R) ^ (d + 1) ∣
      toPS R ((List.range j).foldl (fun P _ => mulT d P U) [1]) - toPS R U ^ j := by
  induction j with
  | zero =>
    have : toPS R [1] = 1 := by
      ext n
      cases n <;> simp [coeff_toPS]
    simp [this]
  | succ j ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set P := (List.range j).foldl (fun P _ => mulT d P U) [1]
    have h1 := mulT_dvd R d P U
    have h2 := ih.mul_right (toPS R U)
    have := dvd_add h1 h2
    convert this using 1
    ring

lemma powCoeff_cast (d : ℕ) (U : List ℤ) (j : ℕ) :
    ((powCoeff d U j : ℤ) : R) = coeff d (toPS R U ^ j) := by
  have h := fold_dvd R d U j
  rw [X_pow_dvd_iff] at h
  have := h d (by omega)
  rw [map_sub, sub_eq_zero, coeff_toPS] at this
  exact this

lemma coeff_eq_of_dvd {n d : ℕ} {f g : PowerSeries R} (h : (X : PowerSeries R) ^ n ∣ f - g)
    (hd : d < n) : coeff d f = coeff d g := by
  rw [X_pow_dvd_iff] at h
  have := h d hd
  rwa [map_sub, sub_eq_zero] at this

lemma A3_dvd (d : ℕ) (A : List ℤ) :
    (X : PowerSeries R) ^ (d + 1) ∣ toPS R (mulT d (mulT d A A) A) - toPS R A ^ 3 := by
  have h1 := mulT_dvd R d (mulT d A A) A
  have h2 := (mulT_dvd R d A A).mul_right (toPS R A)
  have := dvd_add h1 h2
  convert this using 1
  ring

def Ulist (m : ℕ) (A3 : List ℤ) : List ℤ :=
  (List.range (m + 3)).map fun i =>
    (if i = 3 then 1 else 0) + (if i = 0 then 0 else 9 * A3.getD (i - 1) 0)

lemma U_dvd (m : ℕ) (A3 : List ℤ) :
    (X : PowerSeries R) ^ (m + 3) ∣
      toPS R (Ulist m A3) - (X ^ 3 + 9 * (X * toPS R A3)) := by
  rw [X_pow_dvd_iff]
  intro k hk
  have h9 : (9 : PowerSeries R) = C (9 : R) := by rw [map_ofNat]
  rw [map_sub, sub_eq_zero, coeff_toPS]
  unfold Ulist
  rw [getD_map_range _ _ _ hk, map_add, h9, coeff_C_mul, coeff_X_pow]
  cases k with
  | zero => simp
  | succ k => simp [coeff_succ_X_mul, coeff_toPS]

lemma three_dvd (m : ℕ) (hm : 2 ≤ m) (A : List ℤ) (hA : A.length = m + 1) :
    (3 : ℤ) ∣ (mulT (m + 2) (mulT (m + 2) A A) A).getD (m + 2) 0
      - ∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 *
          powCoeff (m + 2) (Ulist m (mulT (m + 2) (mulT (m + 2) A A) A)) k := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set A3 := mulT (m + 2) (mulT (m + 2) A A) A with hA3
  have key : ((A3.getD (m+2) 0 : ℤ) : ZMod 3) =
      ((∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 *
          powCoeff (m + 2) (Ulist m A3) k : ℤ) : ZMod 3) := by
    have hP : toPS (ZMod 3) A =
        ∑ k ∈ Finset.range (m+1), C ((A.getD k 0 : ℤ) : ZMod 3) * X ^ k := by
      ext n
      rw [coeff_toPS, map_sum]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [Finset.mem_range] at h
        rw [List.getD_eq_default _ _ (by omega)]
        simp
    have hP3 : toPS (ZMod 3) A ^ 3 =
        ∑ k ∈ Finset.range (m+1), C ((A.getD k 0 : ℤ) : ZMod 3) * X ^ (3 * k) := by
      haveI : CharP (PowerSeries (ZMod 3)) 3 :=
        charP_of_injective_ringHom (f := (C : ZMod 3 →+* PowerSeries (ZMod 3))) C_injective 3
      rw [hP, sum_pow_char]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm k 3]
    have hU : (X : PowerSeries (ZMod 3)) ^ (m + 3) ∣ toPS (ZMod 3) (Ulist m A3) - X ^ 3 := by
      have h := U_dvd (ZMod 3) m A3
      have h9 : (9 : PowerSeries (ZMod 3)) = 0 := by
        have : (9 : ZMod 3) = 0 := by rfl
        have h2 := congrArg (C : ZMod 3 →+* PowerSeries (ZMod 3)) this
        rwa [map_ofNat, map_zero] at h2
      rwa [h9, zero_mul, add_zero] at h
    have hL : ((A3.getD (m+2) 0 : ℤ) : ZMod 3) = coeff (m+2) (toPS (ZMod 3) A ^ 3) := by
      rw [← coeff_toPS]
      exact coeff_eq_of_dvd _ (A3_dvd (ZMod 3) (m+2) A) (by omega)
    rw [hL, hP3, map_sum, Int.cast_sum]
    symm
    rw [← Finset.sum_subset (Finset.range_mono (show (m+2)/3+1 ≤ m+1 by omega))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.cast_mul, powCoeff_cast, coeff_C_mul]
      congr 1
      rw [pow_mul]
      exact coeff_eq_of_dvd _ (dvd_trans hU (sub_dvd_pow_sub_pow _ _ k)) (by omega)
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp key.symm
  exact_mod_cast this

noncomputable def F : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => by classical exact if ∃ k : ℕ, n = 2 ^ k then 1 else 0

noncomputable def Fp (J : ℕ) : PowerSeries (ZMod 2) := ∑ j ∈ Finset.range J, X ^ (2 ^ j)

lemma F_Fp (J : ℕ) : (X : PowerSeries (ZMod 2)) ^ (2 ^ J) ∣ F - Fp J := by
  classical
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, sub_eq_zero]
  simp only [F, Fp, coeff_mk, map_sum, coeff_X_pow]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hk : k < J := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hn
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Nat.pow_right_injective (le_refl 2) h).symm
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro hb
    exact h ⟨b, hb⟩

instance : CharP (PowerSeries (ZMod 2)) 2 :=
  charP_of_injective_ringHom (f := (C : ZMod 2 →+* PowerSeries (ZMod 2))) C_injective 2

lemma tele (y : PowerSeries (ZMod 2)) (J : ℕ) :
    ∑ j ∈ Finset.range J, (y + y ^ 2) ^ (2 ^ j) = y + y ^ (2 ^ J) := by
  induction J with
  | zero =>
    simp [CharTwo.add_self_eq_zero]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, add_pow_char_pow, ← pow_mul, ← pow_succ']
    have := CharTwo.add_self_eq_zero (y ^ (2 ^ J))
    linear_combination this

lemma F_eq : F ^ 2 + F + X = 0 := by
  ext n
  rw [map_zero]
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hp : Fp n ^ 2 + Fp n + X = X ^ (2 ^ n) := by
    have h := tele X n
    have e : ∑ j ∈ Finset.range n, ((X : PowerSeries (ZMod 2)) + X ^ 2) ^ (2 ^ j)
        = Fp n + Fp n ^ 2 := by
      unfold Fp
      rw [sum_pow_char 2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [e] at h
    have := CharTwo.add_self_eq_zero (X : PowerSeries (ZMod 2))
    linear_combination h + this
  have hd : (X : PowerSeries (ZMod 2)) ^ (2 ^ n) ∣ (F ^ 2 + F + X) - (Fp n ^ 2 + Fp n + X) := by
    have h1 := F_Fp n
    have h2 : (X : PowerSeries (ZMod 2)) ^ (2 ^ n) ∣ F ^ 2 - Fp n ^ 2 :=
      dvd_trans h1 (sub_dvd_pow_sub_pow _ _ 2)
    have := dvd_add h2 h1
    convert this using 1
    ring
  rw [coeff_eq_of_dvd _ hd hn, hp, coeff_X_pow, if_neg (by omega)]

lemma X_dvd_F : (X : PowerSeries (ZMod 2)) ∣ F := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
  simp only [F, coeff_mk]
  rw [if_neg]
  rintro ⟨k, hk⟩
  exact absurd hk.symm (by positivity)

lemma U_eq : (X : PowerSeries (ZMod 2)) ^ 3 + X * F ^ 3 = F ^ 3 + (F ^ 3) ^ 2 := by
  have hX : (X : PowerSeries (ZMod 2)) = F ^ 2 + F := by
    have h := F_eq
    have := CharTwo.add_self_eq_zero (X : PowerSeries (ZMod 2))
    linear_combination this - h
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  rw [hX]
  linear_combination (2 * F ^ 5 + 2 * F ^ 4) * h2

set_option maxHeartbeats 1000000 in
lemma parity_step (m : ℕ) (hm : 2 ≤ m) (A : List ℤ)
    (hlow : ∀ k < m, ((A.getD k 0 : ℤ) : ZMod 2) = coeff k F)
    (hAm : A.getD m 0 = 0) (hAhi : ∀ k, m < k → A.getD k 0 = 0) :
    (((mulT (m + 2) (mulT (m + 2) A A) A).getD (m + 2) 0
      - ∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 *
          powCoeff (m + 2) (Ulist m (mulT (m + 2) (mulT (m + 2) A A) A)) k : ℤ) : ZMod 2)
      = coeff m F := by
  set A3 := mulT (m + 2) (mulT (m + 2) A A) A with hA3
  set P := toPS (ZMod 2) A with hPdef
  set e := coeff m F with he

  have hD : (X : PowerSeries (ZMod 2)) ^ (m+1) ∣ (P - F) - C e * X ^ m := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, map_sub, coeff_C_mul_X_pow, hPdef, coeff_toPS]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · rw [hlow k h, if_neg (by omega)]
      simp
    · subst h
      rw [hAm, if_pos rfl, ← he]
      simp only [Int.cast_zero, zero_sub]
      rw [← neg_add', CharTwo.add_self_eq_zero, neg_zero]
  have hDm : (X : PowerSeries (ZMod 2)) ^ m ∣ P - F := by
    have h1 : (X : PowerSeries (ZMod 2)) ^ m ∣ (P - F) - C e * X ^ m :=
      dvd_trans (pow_dvd_pow X (Nat.le_succ m)) hD
    have h2 : (X : PowerSeries (ZMod 2)) ^ m ∣ C e * X ^ m := dvd_mul_left _ _
    have := dvd_add h1 h2
    simpa using this
  have hXF : (X : PowerSeries (ZMod 2)) ∣ F := X_dvd_F
  have hXP : (X : PowerSeries (ZMod 2)) ∣ P - F :=
    dvd_trans (dvd_pow_self X (by omega)) hDm

  have hcube : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ P ^ 3 - F ^ 3 - C e * X ^ (m+2) := by
    obtain ⟨G, hG⟩ := hXF
    have hG1 : (X : PowerSeries (ZMod 2)) ∣ G - 1 := by
      have h := F_eq
      have hc : constantCoeff G = 1 := by
        have h1 : X * (X * G ^ 2 + G + 1) = (0 : PowerSeries (ZMod 2)) := by
          rw [hG] at h
          linear_combination h
        have h2 := (mul_eq_zero.mp h1).resolve_left X_ne_zero
        have h3 := congrArg constantCoeff h2
        simp only [map_add, map_mul, constantCoeff_X, zero_mul, zero_add, map_one, map_zero] at h3
        have := CharTwo.add_self_eq_zero (1 : ZMod 2)
        linear_combination h3 - this
      rw [X_dvd_iff, map_sub, hc, map_one, sub_self]
    obtain ⟨H, hH⟩ := hG1
    obtain ⟨E, hE⟩ := hD
    obtain ⟨D, hD'⟩ := hDm
    have hPF : P = F + X ^ m * D := by linear_combination hD'
    have hDe : X ^ m * D = C e * X ^ m + X ^ (m+1) * E := by linear_combination hE - hD'
    have hG' : G = 1 + X * H := by linear_combination hH
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    have h3 : (3 : PowerSeries (ZMod 2)) = 1 := by linear_combination h2
    have expand : P ^ 3 - F ^ 3 = F ^ 2 * (X ^ m * D) + F * (X ^ m * D) ^ 2 + (X ^ m * D) ^ 3 := by
      rw [hPF]
      linear_combination (F ^ 2 * (X ^ m * D) + F * (X ^ m * D) ^ 2) * h2
    have t1 : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ F ^ 2 * (X ^ m * D) - C e * X ^ (m+2) := by
      refine ⟨E + H * (2 + X * H) * (C e + X * E), ?_⟩
      rw [hDe, hG, hG']
      ring
    have t2 : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ F * (X ^ m * D) ^ 2 := by
      have : (X : PowerSeries (ZMod 2)) ^ (2*m+1) ∣ F * (X ^ m * D) ^ 2 :=
        ⟨G * D ^ 2, by rw [hG]; ring⟩
      exact dvd_trans (pow_dvd_pow X (by omega)) this
    have t3 : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ (X ^ m * D) ^ 3 := by
      have : (X : PowerSeries (ZMod 2)) ^ (3*m) ∣ (X ^ m * D) ^ 3 :=
        ⟨D ^ 3, by ring⟩
      exact dvd_trans (pow_dvd_pow X (by omega)) this
    have := dvd_add (dvd_add t1 t2) t3
    rw [expand]
    convert this using 1
    ring
  have hL : ((A3.getD (m+2) 0 : ℤ) : ZMod 2) = coeff (m+2) (F ^ 3) + e := by
    have h1 : ((A3.getD (m+2) 0 : ℤ) : ZMod 2) = coeff (m+2) (P ^ 3) := by
      rw [← coeff_toPS]
      exact coeff_eq_of_dvd _ (A3_dvd (ZMod 2) (m+2) A) (by omega)
    have h2 : coeff (m+2) (P ^ 3 - F ^ 3) = coeff (m+2) (C e * X ^ (m+2)) :=
      coeff_eq_of_dvd _ hcube (by omega)
    rw [map_sub, coeff_C_mul_X_pow, if_pos rfl] at h2
    rw [h1]
    linear_combination h2
  set V := F ^ 3 with hV
  set W := V + V ^ 2 with hW
  have hUW : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ toPS (ZMod 2) (Ulist m A3) - W := by
    have h1 := U_dvd (ZMod 2) m A3
    have h9 : (9 : PowerSeries (ZMod 2)) = 1 := by
      have h2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
      linear_combination (4 : PowerSeries (ZMod 2)) * h2
    rw [h9, one_mul] at h1
    have h2 : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ X * (toPS (ZMod 2) A3 - P ^ 3) := by
      have := mul_dvd_mul_left (X : PowerSeries (ZMod 2)) (A3_dvd (ZMod 2) (m+2) A)
      rw [← pow_succ'] at this
      exact dvd_trans (pow_dvd_pow X (show m+3 ≤ m+2+1+1 by omega)) this
    have h3 : (X : PowerSeries (ZMod 2)) ^ (m+3) ∣ X * (P ^ 3 - V) := by
      have h4 : (X : PowerSeries (ZMod 2)) ^ (m+2) ∣ P ^ 3 - V := by
        have h5 := dvd_trans (pow_dvd_pow (X : PowerSeries (ZMod 2)) (Nat.le_succ (m+2))) hcube
        have h6 : (X : PowerSeries (ZMod 2)) ^ (m+2) ∣ C e * X ^ (m+2) := dvd_mul_left _ _
        have := dvd_add h5 h6
        simpa using this
      have := mul_dvd_mul_left (X : PowerSeries (ZMod 2)) h4
      rw [← pow_succ'] at this
      exact this
    have := dvd_add (dvd_add h1 h2) h3
    convert this using 1
    rw [hW, ← U_eq]
    ring
  have hXW : (X : PowerSeries (ZMod 2)) ^ 3 ∣ V := pow_dvd_pow_of_dvd hXF 3
  have hXW' : (X : PowerSeries (ZMod 2)) ^ 3 ∣ W :=
    dvd_add hXW (dvd_pow hXW two_ne_zero)
  have hR : ((∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 *
          powCoeff (m + 2) (Ulist m A3) k : ℤ) : ZMod 2) = coeff (m+2) V := by
    have h1 : ((∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 *
          powCoeff (m + 2) (Ulist m A3) k : ℤ) : ZMod 2)
        = ∑ k ∈ Finset.range ((m + 2) / 3 + 1), coeff k F * coeff (m+2) (W ^ k) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Int.cast_mul, powCoeff_cast, hlow k (by omega)]
      congr 1
      exact coeff_eq_of_dvd _ (dvd_trans hUW (sub_dvd_pow_sub_pow _ _ k)) (by omega)
    set J := m + 2 with hJ
    have hJ2 : J < 2 ^ J := Nat.lt_two_pow_self
    have h2 : ∑ k ∈ Finset.range (J / 3 + 1), coeff k F * coeff J (W ^ k)
        = ∑ k ∈ Finset.range (2 ^ J), coeff k F * coeff J (W ^ k) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      have h3 : (X : PowerSeries (ZMod 2)) ^ (3 * k) ∣ W ^ k := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hXW' k
      rw [X_pow_dvd_iff] at h3
      rw [h3 J (by omega), mul_zero]
    have h4 : ∑ k ∈ Finset.range (2 ^ J), coeff k F * coeff J (W ^ k)
        = coeff J (∑ j ∈ Finset.range J, W ^ (2 ^ j)) := by
      classical
      rw [map_sum]
      have himg : ∑ k ∈ (Finset.range J).image (fun j => 2 ^ j), coeff k F * coeff J (W ^ k)
          = ∑ k ∈ Finset.range (2 ^ J), coeff k F * coeff J (W ^ k) := by
        refine Finset.sum_subset ?_ ?_
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hj ⊢
          exact Nat.pow_lt_pow_right (by norm_num) hj
        · intro x hx hni
          have : ¬ ∃ k : ℕ, x = 2 ^ k := by
            rintro ⟨k, rfl⟩
            apply hni
            rw [Finset.mem_range] at hx
            exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
              ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hx), rfl⟩
          simp only [F, coeff_mk]
          rw [if_neg this, zero_mul]
      rw [← himg, Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [F, coeff_mk]
        rw [if_pos ⟨j, rfl⟩, one_mul]
      · intro a _ b _ h
        exact Nat.pow_right_injective (le_refl 2) h
    rw [h1, h2, h4, hW, tele, map_add]
    have h5 : (X : PowerSeries (ZMod 2)) ^ (3 * 2 ^ J) ∣ V ^ (2 ^ J) := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hXW _
    rw [X_pow_dvd_iff] at h5
    rw [h5 J (by omega), add_zero]
  rw [Int.cast_sub, hL, hR]
  ring

lemma step_eq (L : List ℤ) :
    step L = L ++ [-((mulT (L.length + 2) (mulT (L.length + 2) (L ++ [0]) (L ++ [0])) (L ++ [0])).getD
      (L.length + 2) 0 - ∑ k ∈ Finset.range ((L.length + 2) / 3 + 1), (L ++ [0]).getD k 0 *
        powCoeff (L.length + 2) (Ulist L.length
          (mulT (L.length + 2) (mulT (L.length + 2) (L ++ [0]) (L ++ [0])) (L ++ [0]))) k) / 3] :=
  rfl

lemma inv (j : ℕ) : (step^[j] [0, 1]).length = j + 2 ∧
    ∀ i < j + 2, (((step^[j] [0, 1]).getD i 0 : ℤ) : ZMod 2) = coeff i F := by
  induction j with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp only [F, coeff_mk]
      rw [if_neg]
      · simp
      · rintro ⟨k, hk⟩
        exact absurd hk.symm (by positivity)
    · simp only [F, coeff_mk]
      rw [if_pos ⟨0, rfl⟩]
      simp
  | succ j ih =>
    obtain ⟨hlen, hpar⟩ := ih
    rw [Function.iterate_succ_apply']
    set L := step^[j] [0, 1] with hL
    rw [step_eq]
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < (j+2)+1 by omega) with h | h
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hpar i h
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      have h0 : i - L.length = 0 := by omega
      rw [h0, List.getD_cons_zero]
      have hi' : i = L.length := by omega
      rw [hi']
      have hm : 2 ≤ L.length := by omega
      have h3 := three_dvd L.length hm (L ++ [0]) (by simp)
      have h2 := parity_step L.length hm (L ++ [0])
        (fun k hk => by
          rw [List.getD_append _ _ _ _ hk]
          exact hpar k (by omega))
        (by rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp)
        (fun k hk => by
          rw [List.getD_eq_default]
          simp; omega)
      rw [← h2]
      obtain ⟨c, hc⟩ := h3
      rw [hc, show -(3 * c) / 3 = -c by omega]
      have : (3 : ZMod 2) = 1 := by rfl
      push_cast
      rw [this, one_mul, CharTwo.neg_eq]

end BdrSol

theorem solution : type_of% @_root_.OeisA377106.a_odd_iff := by
  intro n hn
  have h := (BdrSol.inv (n - 1)).2 n (by omega)
  have ha : ((a n : ℤ) : ZMod 2) = coeff n BdrSol.F := h
  have hodd : a n % 2 = 1 ↔ ((a n : ℤ) : ZMod 2) = 1 := by
    have := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    rw [Int.cast_one] at this
    rw [this]
    norm_num
  rw [hodd, ha]
  classical
  simp only [BdrSol.F, coeff_mk]
  split_ifs with hk
  · simp [hk]
  · simp [hk]
