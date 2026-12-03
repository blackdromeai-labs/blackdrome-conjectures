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
import Blackdrome.Statements.OEIS_A363560_1

open PowerSeries OeisA363560

namespace BdrSol

noncomputable def Φ (T : PowerSeries ℤ) : PowerSeries ℤ :=
  1 + X * (1 + (T - 1) * (T ^ 6 + T ^ 3 + 1))

lemma Φ_contract (n : ℕ) (T S : PowerSeries ℤ) (h : X ^ n ∣ T - S) :
    X ^ (n + 1) ∣ Φ T - Φ S := by
  have e : Φ T - Φ S = X * ((T - 1) * (T ^ 6 + T ^ 3 + 1) - (S - 1) * (S ^ 6 + S ^ 3 + 1)) := by
    unfold Φ; ring
  rw [e, pow_succ']
  apply mul_dvd_mul_left
  refine h.trans ?_
  have := Polynomial.sub_dvd_eval_sub T S
    (((Polynomial.X - 1) * (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1) : Polynomial (PowerSeries ℤ)))
  simpa using this

noncomputable def T (n : ℕ) : PowerSeries ℤ := Φ^[n] 1

lemma T_succ (n : ℕ) : T (n + 1) = Φ (T n) := by
  unfold T; rw [Function.iterate_succ_apply']

lemma T_step (n : ℕ) : X ^ (n + 1) ∣ T (n + 1) - T n := by
  induction n with
  | zero =>
    have : T 1 - T 0 = X := by
      simp [T, Φ]
    rw [this]; simp
  | succ n ih =>
    have := Φ_contract _ _ _ ih
    rwa [← T_succ, ← T_succ] at this

lemma T_stable (n m : ℕ) (h : n ≤ m) : X ^ (n + 1) ∣ T m - T n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : X ^ (n + 1) ∣ T (m + 1) - T m :=
      (pow_dvd_pow X (by omega)).trans (T_step m)
    have := dvd_add h1 ih
    rwa [sub_add_sub_cancel] at this

noncomputable def C : PowerSeries ℤ := mk fun n => coeff n (T n)

lemma C_approx (n : ℕ) : X ^ (n + 1) ∣ C - T n := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := (X_pow_dvd_iff.1 (T_stable m n (by omega))) m (by omega)
  rw [map_sub] at h ⊢
  simp only [C, coeff_mk]
  omega

lemma C_fix : C = Φ C := by
  ext n
  have h1 := Φ_contract _ _ _ (C_approx n)
  rw [← T_succ] at h1
  have a := (X_pow_dvd_iff.1 h1) n (by omega)
  have b := (X_pow_dvd_iff.1 (C_approx n)) n (by omega)
  have c := (X_pow_dvd_iff.1 (T_step n)) n (by omega)
  rw [map_sub] at a b c
  omega

lemma C_eq : C ^ 3 = 1 + X * (C + C ^ 2 + C ^ 9) := by
  have h : C - 1 - X * (1 + (C - 1) * (C ^ 6 + C ^ 3 + 1)) = 0 := by
    have := C_fix
    unfold Φ at this
    linear_combination this
  linear_combination (C ^ 2 + C + 1) * h

lemma C_zero : coeff 0 C = 1 := by
  simp [C, T]

lemma C_const : constantCoeff C = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact C_zero

lemma C_mod (n : ℕ) (hn : 0 < n) (h7 : n % 7 ≠ 1) : (3 : ℤ) ∣ coeff n C := by
  set f := Int.castRingHom (ZMod 3)
  set B : PowerSeries (ZMod 3) := PowerSeries.map f C - 1 with hB
  have eq : B = X * (1 + B ^ 7) := by
    have := congrArg (PowerSeries.map f) C_fix
    unfold Φ at this
    simp only [map_add, map_mul, map_sub, map_one, map_pow, map_X] at this
    have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
      have : (3 : ZMod 3) = 0 := by decide
      have := congrArg (PowerSeries.C (R := ZMod 3)) this
      rwa [map_ofNat, map_zero] at this
    have hF : PowerSeries.map f C = B + 1 := by rw [hB]; ring
    rw [hF] at this
    linear_combination this + X * B * (2 * B ^ 5 + 5 * B ^ 4 + 7 * B ^ 3 + 6 * B ^ 2 + 3 * B + 1) * h3
  have key : ∀ n, n % 7 ≠ 1 → coeff n B = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn7
      rw [eq]
      cases n with
      | zero => simp
      | succ m =>
        rw [coeff_succ_X_mul, map_add, coeff_one]
        have hm : m ≠ 0 := by omega
        rw [if_neg hm, zero_add, coeff_pow]
        apply Finset.sum_eq_zero
        intro l hl
        rw [Finset.mem_finsuppAntidiag] at hl
        by_contra hne
        rw [← ne_eq, Finset.prod_ne_zero_iff] at hne
        have h1 : ∀ i ∈ Finset.range 7, l i % 7 = 1 := by
          intro i hi
          by_contra hc
          have hle : l i ≤ m := hl.1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          exact hne i hi (ih (l i) (by omega) hc)
        have h2 : (∑ i ∈ Finset.range 7, l i) % 7 = 0 := by
          rw [Finset.sum_nat_mod, Finset.sum_congr rfl h1]
          simp
        rw [hl.1] at h2
        omega
  have := key n h7
  rw [hB, map_sub, coeff_one, if_neg (by omega), sub_zero, coeff_map] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 this

lemma miller (P : PowerSeries ℤ) (h0 : coeff 0 P = 1) (e k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i P * coeff (k + 1 - i) (P ^ e))
      = ((k + 1 : ℕ) : ℤ) * coeff (k + 1) (P ^ e) := by
  have hd : P * d⁄dX ℤ (P ^ e) = (e : PowerSeries ℤ) * d⁄dX ℤ P * P ^ e := by
    have := Derivation.leibniz_pow (d⁄dX ℤ) P e
    rw [this]
    cases e with
    | zero => simp
    | succ e => simp [pow_succ]; ring
  have := congrArg (coeff k) hd
  rw [mul_assoc, ← map_natCast (PowerSeries.C (R := ℤ)), coeff_C_mul, coeff_mul, coeff_mul] at this
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simp only [coeff_derivative] at this
  have L : (∑ j ∈ Finset.range k.succ, coeff j P * (coeff (k - j + 1) (P ^ e) * ((k - j : ℕ) + 1)))
      = ∑ i ∈ Finset.range (k + 2), ((k + 1 - i : ℕ) : ℤ) * coeff i P * coeff (k + 1 - i) (P ^ e) := by
    rw [Finset.sum_range_succ _ (k+1)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have : k + 1 - j = k - j + 1 := by omega
    rw [this]; push_cast; ring
  have R : (e : ℤ) * (∑ j ∈ Finset.range k.succ, coeff j.succ P * ((j : ℤ) + 1) * coeff (k - j) (P ^ e))
      = ∑ i ∈ Finset.range (k + 2), ((e * i : ℕ) : ℤ) * coeff i P * coeff (k + 1 - i) (P ^ e) := by
    rw [Finset.sum_range_succ' _ (k+1), Finset.mul_sum]
    simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have : k + 1 - (j + 1) = k - j := by omega
    rw [this]; push_cast; ring
  have R' : (e : ℤ) * (∑ j ∈ Finset.range k.succ, coeff (j+1) P * ((j : ℤ) + 1) * coeff (k - j) (P ^ e))
      = ∑ i ∈ Finset.range (k + 2), ((e * i : ℕ) : ℤ) * coeff i P * coeff (k + 1 - i) (P ^ e) := R
  rw [L, R', ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
  have S : (∑ i ∈ Finset.range (k + 2),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i P * coeff (k + 1 - i) (P ^ e)) = 0 := by
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at S
  have I : Finset.Ico (0+1) (k+2) = Finset.Icc 1 (k+1) := by
    ext i; simp; omega
  rw [I] at S
  simp only [mul_zero, Nat.cast_zero, zero_sub, Nat.sub_zero, h0, mul_one] at S
  linear_combination S

lemma powCoeff_eq (B : List ℤ) (hB : B.getD 0 0 = 1) (e d : ℕ) :
    powCoeff B e d = coeff d ((mk fun i => B.getD i 0) ^ e) := by
  set P : PowerSeries ℤ := mk fun i => B.getD i 0 with hP
  have h0 : coeff 0 P = 1 := by rw [hP, coeff_mk]; exact hB
  have main : ∀ d, ((List.range d).foldl (fun (Q : List ℤ) (k : ℕ) =>
      Q ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * Q.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]) = (List.range (d+1)).map (fun j => coeff j (P ^ e)) := by
    intro d
    induction d with
    | zero =>
      have : constantCoeff P = 1 := by rwa [← coeff_zero_eq_constantCoeff_apply]
      simp [this]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.range_succ (n := d+1), List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil]
      congr 1
      have : (∑ i ∈ Finset.Icc 1 (d + 1),
          (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (d+1)).map (fun j => coeff j (P ^ e))).getD (d + 1 - i) 0)
          = ((d + 1 : ℕ) : ℤ) * coeff (d + 1) (P ^ e) := by
        rw [← miller P h0 e d]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        congr 1
        · rw [hP, coeff_mk]
        · rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
          simp
      rw [this, Int.mul_ediv_cancel_left]
      omega
  unfold powCoeff
  rw [main d, List.getD_eq_getElem _ _ (by simp)]
  simp

lemma step_eq (n : ℕ) (hn : 0 < n) :
    step ((List.range n).map fun j => coeff j C) = (List.range (n+1)).map fun j => coeff j C := by
  set L := (List.range n).map fun j => coeff j C with hL
  have len : L.length = n := by simp [hL]
  set A := L ++ [0] with hA
  set Q : PowerSeries ℤ := mk fun i => A.getD i 0 with hQ
  have get : ∀ i, i < n → A.getD i 0 = coeff i C := by
    intro i hi
    rw [hA, List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp [hL]
  have getn : A.getD n 0 = 0 := by
    rw [hA, List.getD_append_right _ _ _ _ (by omega), len]; simp
  have A0 : A.getD 0 0 = 1 := by rw [get 0 hn, C_zero]
  have low : X ^ n ∣ C - Q := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, hQ, coeff_mk, get i hi, sub_self]
  have pw : ∀ e, coeff (n-1) (Q ^ e) = coeff (n-1) (C ^ e) := by
    intro e
    have := (X_pow_dvd_iff.1 (low.trans (sub_dvd_pow_sub_pow C Q e))) (n-1) (by omega)
    rw [map_sub] at this
    omega
  have cube : coeff n (C ^ 3) = coeff n (Q ^ 3) + 3 * coeff n C := by
    obtain ⟨D, hD⟩ := low
    have hC : C = Q + X ^ n * D := by rw [← hD]; ring
    have Q0 : constantCoeff Q = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hQ, coeff_mk, A0]
    have hDn : coeff n C = constantCoeff D := by
      have := congrArg (coeff n) hD
      rw [map_sub, hQ, coeff_mk, getn, sub_zero] at this
      rw [this]
      have := coeff_X_pow_mul D n 0
      rwa [zero_add, coeff_zero_eq_constantCoeff_apply] at this
    have ex : C ^ 3 = Q ^ 3 + X ^ n * (3 * Q ^ 2 * D + X ^ n * (3 * Q * D ^ 2 + X ^ n * D ^ 3)) := by
      rw [hC]; ring
    rw [ex, map_add]
    congr 1
    have := coeff_X_pow_mul (3 * Q ^ 2 * D + X ^ n * (3 * Q * D ^ 2 + X ^ n * D ^ 3)) n 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff_apply, hDn]
    simp [Q0, zero_pow (by omega : n ≠ 0), map_ofNat]
  have eqn : coeff n (C ^ 3) = coeff (n-1) C + coeff (n-1) (C^2) + coeff (n-1) (C^9) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [C_eq, map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul]
    simp
  have last : L.getD (n - 1) 0 = coeff (n-1) C := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hL]
  unfold step
  simp only [len]
  rw [← hA, powCoeff_eq A A0, powCoeff_eq A A0, powCoeff_eq A A0, ← hQ, pw, pw, last]
  rw [List.range_succ, List.map_append, ← hL]
  congr 1
  simp only [List.map_cons, List.map_nil]
  congr 1
  omega

lemma iter (n : ℕ) : step^[n] [1] = (List.range (n+1)).map fun j => coeff j C := by
  induction n with
  | zero => simp [C_const]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step_eq _ (by omega)]

lemma a_eq (n : ℕ) : a n = coeff n C := by
  unfold a
  rw [iter, List.getD_eq_getElem _ _ (by simp)]
  simp

end BdrSol

theorem solution : type_of% @_root_.OeisA363560.a_dvd_three := by
  intro n hn h7
  rw [BdrSol.a_eq]
  exact BdrSol.C_mod n hn h7
