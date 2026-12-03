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

namespace BdrSol

section
variable {R : Type*} [CommRing R]

noncomputable def F (φ : ℤ →+* R) (L : List ℤ) : R⟦X⟧ := PowerSeries.mk fun i => φ (L.getD i 0)

noncomputable def π (d : ℕ) : R⟦X⟧ →+* R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (d + 1)} :=
  Ideal.Quotient.mk _

lemma π_iff (d : ℕ) (f g : R⟦X⟧) : π d f = π d g ↔ ∀ k ≤ d, coeff k f = coeff k g := by
  unfold π
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h k hk
    have := h k (by omega)
    rwa [map_sub, sub_eq_zero] at this
  · intro h k hk
    rw [map_sub, sub_eq_zero]
    exact h k (by omega)

lemma getD_map_range (f : ℕ → ℤ) (n i : ℕ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma F_mulT (φ : ℤ →+* R) (d : ℕ) (p q : List ℤ) :
    π d (F φ (mulT d p q)) = π d (F φ p) * π d (F φ q) := by
  rw [← map_mul, π_iff]
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [F, coeff_mk, mulT]
  rw [getD_map_range, if_pos (by omega), map_sum]
  simp only [map_mul]

lemma F_one (φ : ℤ →+* R) : F φ [1] = 1 := by
  ext i
  cases i <;> simp [F]

lemma powCoeff_eq (φ : ℤ →+* R) (d : ℕ) (U : List ℤ) (j : ℕ) :
    φ (powCoeff d U j) = coeff d (F φ U ^ j) := by
  have h : π d (F φ ((List.range j).foldl (fun P _ => mulT d P U) [1])) = π d (F φ U ^ j) := by
    induction j with
    | zero => simp [F_one]
    | succ j ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [F_mulT, ih, ← map_mul, ← pow_succ]
  have := (π_iff _ _ _).1 h d le_rfl
  simpa [F, powCoeff] using this

lemma trunc_sum (c : ℕ → R) (U : R⟦X⟧) (hU : X ^ 3 ∣ U) (N K n : ℕ) (hK : N < 3 * K) (hn : K ≤ n) :
    coeff N (∑ k ∈ Finset.range n, C (c k) * U ^ k)
      = coeff N (∑ k ∈ Finset.range K, C (c k) * U ^ k) := by
  rw [map_sum, map_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  have : (X : R⟦X⟧) ^ (3 * k) ∣ C (c k) * U ^ k := by
    rw [pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hU k) _
  exact X_pow_dvd_iff.1 this N (by omega)

lemma key (φ : ℤ →+* R) (L : List ℤ) (m : ℕ) :
    let A : List ℤ := L ++ [0]
    let A3 := mulT (m + 2) (mulT (m + 2) A A) A
    let U : List ℤ := (List.range (m + 3)).map fun i =>
      (if i = 3 then 1 else 0) + (if i = 0 then 0 else 15 * A3.getD (i - 1) 0)
    let r : ℤ := ∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 * powCoeff (m + 2) U k
    φ (A3.getD (m + 2) 0 - r) =
      coeff (m + 2) (F φ A ^ 3 - ∑ k ∈ Finset.range ((m + 2) / 3 + 1),
        C (φ (A.getD k 0)) * (X ^ 3 + C (φ 15) * X * F φ A ^ 3) ^ k) := by
  intro A A3 U r
  have h3 : π (m + 2) (F φ A3) = π (m + 2) (F φ A ^ 3) := by
    simp only [A3]
    rw [F_mulT, F_mulT, map_pow]
    ring
  have h3' := (π_iff _ _ _).1 h3
  have hU : π (m + 2) (F φ U) = π (m + 2) (X ^ 3 + C (φ 15) * X * F φ A ^ 3) := by
    rw [π_iff]
    intro i hi
    have e : coeff i (F φ U) = φ (U.getD i 0) := by simp [F]
    rw [e]
    simp only [U]
    rw [getD_map_range, if_pos (by omega), map_add, map_add, coeff_X_pow, mul_assoc, coeff_C_mul]
    congr 1
    · split_ifs <;> simp
    · cases i with
      | zero => simp
      | succ i =>
        rw [if_neg (by omega), coeff_succ_X_mul, map_mul, ← h3' i (by omega)]
        simp [F]
  rw [map_sub, map_sub]
  congr 1
  · rw [← h3' _ le_rfl]; simp [F]
  · simp only [r, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, powCoeff_eq, coeff_C_mul]
    congr 1
    exact (π_iff _ _ _).1 (by rw [map_pow, map_pow, hU]) _ le_rfl

end

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance : CharP (ZMod 3)⟦X⟧ 3 := charP_of_injective_ringHom (C_injective) 3
instance : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom (C_injective) 2

lemma div3 (L : List ℤ) (m : ℕ) :
    let A : List ℤ := L ++ [0]
    let A3 := mulT (m + 2) (mulT (m + 2) A A) A
    let U : List ℤ := (List.range (m + 3)).map fun i =>
      (if i = 3 then 1 else 0) + (if i = 0 then 0 else 15 * A3.getD (i - 1) 0)
    let r : ℤ := ∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 * powCoeff (m + 2) U k
    (3 : ℤ) ∣ A3.getD (m + 2) 0 - r := by
  intro A A3 U r
  let φ := Int.castRingHom (ZMod 3)
  have h : φ (A3.getD (m + 2) 0 - r) = 0 := by
    rw [key φ L m]
    have h15 : φ 15 = 0 := by
      show ((15 : ℤ) : ZMod 3) = 0
      decide
    rw [h15, map_zero, zero_mul, zero_mul, add_zero]
    have hX : (X : (ZMod 3)⟦X⟧) ^ 3 ∣ X ^ 3 := dvd_rfl
    rw [map_sub, sub_eq_zero,
      ← trunc_sum (fun k => φ (A.getD k 0)) _ hX (m+2) ((m+2)/3+1) (m+3) (by omega) (by omega)]
    have hG : π (m + 2) (F φ A) =
        π (m + 2) (∑ k ∈ Finset.range (m + 3), C (φ (A.getD k 0)) * X ^ k) := by
      rw [π_iff]
      intro i hi
      rw [map_sum]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]
      simp [F]
    have hG3 : π (m + 2) (F φ A ^ 3) =
        π (m + 2) (∑ k ∈ Finset.range (m + 3), C (φ (A.getD k 0)) * (X ^ 3) ^ k) := by
      rw [map_pow, hG, ← map_pow, sum_pow_char]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm k]
    exact (π_iff _ _ _).1 hG3 _ le_rfl
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h

open Classical in
noncomputable def b (n : ℕ) : ZMod 2 := if ∃ k : ℕ, n = 2 ^ k then 1 else 0

noncomputable def B : (ZMod 2)⟦X⟧ := PowerSeries.mk b

lemma b0 : b 0 = 0 := by
  unfold b
  rw [if_neg]
  rintro ⟨k, hk⟩
  have := Nat.two_pow_pos k
  omega

lemma b1 : b 1 = 1 := by
  unfold b
  rw [if_pos ⟨0, rfl⟩]

lemma b_double (n : ℕ) (hn : 1 ≤ n) : b (2 * n) = b n := by
  unfold b
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [pow_succ]; omega⟩

lemma b_odd (n : ℕ) (hn : 1 ≤ n) : b (2 * n + 1) = 0 := by
  unfold b
  rw [if_neg]
  rintro ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k => rw [pow_succ] at hk; omega

lemma sq_coeff (f : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  have hG : π n f = π n (∑ k ∈ Finset.range (n + 1), C (coeff k f) * X ^ k) := by
    rw [π_iff]
    intro i hi
    rw [map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]
  have hG2 : π n (f ^ 2) = π n (∑ k ∈ Finset.range (n + 1), C (coeff k f) * X ^ (2 * k)) := by
    rw [map_pow, hG, ← map_pow, sum_pow_char]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm k]
  rw [(π_iff _ _ _).1 hG2 n le_rfl, map_sum]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (n / 2)]
    · rw [if_pos (by omega)]
    · intro k _ hk
      rw [if_neg (by omega)]
    · intro hk
      exact absurd (Finset.mem_range.2 (by omega)) hk
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega)]

lemma two0 : (2 : (ZMod 2)⟦X⟧) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)⟦X⟧ 2

lemma B_sq : B ^ 2 = B + X := by
  ext n
  rw [sq_coeff, map_add, coeff_X]
  simp only [B, coeff_mk]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (by omega), if_neg (by omega), add_zero, show 2 * k / 2 = k by omega]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [b_double k hk]
  · rw [if_neg (by omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [b1]
      decide
    · rw [b_odd k hk, if_neg (by omega), add_zero]

noncomputable def V : (ZMod 2)⟦X⟧ := X ^ 3 + X * B ^ 3

lemma X_dvd_B : X ∣ B := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
  simp [B, b0]

lemma V_dvd : X ^ 3 ∣ V := by
  unfold V
  refine dvd_add dvd_rfl (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd X_dvd_B 3) _)

noncomputable def S (J : ℕ) : (ZMod 2)⟦X⟧ := ∑ j ∈ Finset.range J, V ^ (2 ^ j)

lemma S_eq (J : ℕ) : S J ^ 2 + S J = V + V ^ (2 ^ J) := by
  induction J with
  | zero =>
    simp [S]
    linear_combination (-V) * two0
  | succ J ih =>
    have e : S (J + 1) = S J + V ^ (2 ^ J) := Finset.sum_range_succ _ _
    have e2 : V ^ (2 ^ (J + 1)) = (V ^ (2 ^ J)) ^ 2 := by rw [← pow_mul, pow_succ]
    rw [e, e2]
    linear_combination ih + (S J * V ^ (2 ^ J) + V ^ (2 ^ J)) * two0

lemma S_sum (J : ℕ) : ∑ k ∈ Finset.range (2 ^ J), C (b k) * V ^ k = S J := by
  classical
  unfold S
  have h1 : ∑ k ∈ Finset.range (2 ^ J), C (b k) * V ^ k
      = ∑ k ∈ (Finset.range J).image (fun j => 2 ^ j), C (b k) * V ^ k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (Nat.pow_lt_pow_right (by omega) (Finset.mem_range.1 hj))
    · intro k hk hk'
      have : b k = 0 := by
        unfold b
        rw [if_neg]
        rintro ⟨j, rfl⟩
        apply hk'
        refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, rfl⟩
        exact (Nat.pow_lt_pow_iff_right (by omega)).1 (Finset.mem_range.1 hk)
      rw [this, map_zero, zero_mul]
  rw [h1, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have : b (2 ^ j) = 1 := by
      unfold b
      rw [if_pos ⟨j, rfl⟩]
    rw [this, map_one, one_mul]
  · intro x _ y _ h
    exact Nat.pow_right_injective le_rfl h

lemma main_eq (N K : ℕ) (hK : N < 3 * K) :
    coeff N (B ^ 3) = coeff N (∑ k ∈ Finset.range K, C (b k) * V ^ k) := by
  set J := N + K + 1 with hJ
  have hJlt : J < 2 ^ J := Nat.lt_two_pow_self
  rw [← trunc_sum b V V_dvd N K (2 ^ J) hK (by omega), S_sum]
  have hD : (B ^ 3) ^ 2 + B ^ 3 = V := by
    unfold V
    have h := B_sq
    have h3 : B ^ 3 = B + X + X * B := by
      linear_combination (B + 1) * h
    have h6 : (B ^ 3) ^ 2 = (B ^ 2) ^ 3 := by ring
    have hc : (B + X) ^ 3 = (B ^ 2 + X ^ 2) * (B + X) := by
      linear_combination (B ^ 2 * X + B * X ^ 2) * two0
    rw [h6, h, hc, h, h3]
    linear_combination h + (B * X + B + X) * two0
  have hE : (S J + B ^ 3) * (S J + B ^ 3 + 1) = V ^ (2 ^ J) := by
    linear_combination S_eq J + hD + (S J * B ^ 3 + V) * two0
  have hunit : IsUnit (S J + B ^ 3 + 1) := by
    rw [isUnit_iff_constantCoeff]
    have hV : constantCoeff V = 0 := X_dvd_iff.1 (dvd_trans (dvd_pow_self X (by norm_num)) V_dvd)
    have hB : constantCoeff B = 0 := X_dvd_iff.1 X_dvd_B
    have hS : constantCoeff (S J) = 0 := by
      unfold S
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_pow, hV, zero_pow (Nat.two_pow_pos j).ne']
    simp [hS, hB]
  have hdvd : X ^ (N + 1) ∣ S J + B ^ 3 := by
    rw [← IsUnit.dvd_mul_right hunit, hE]
    refine dvd_trans (pow_dvd_pow X ?_) (pow_dvd_pow_of_dvd
      (dvd_trans (dvd_pow_self X (by norm_num)) V_dvd) _)
    omega
  have := X_pow_dvd_iff.1 hdvd N (by omega)
  rw [map_add] at this
  have two : (2 : ZMod 2) = 0 := by decide
  linear_combination this - (coeff N (S J)) * two

lemma step_inv (L : List ℤ) (hm : 2 ≤ L.length)
    (h : ∀ i < L.length, ((L.getD i 0 : ℤ) : ZMod 2) = b i) :
    (step L).length = L.length + 1 ∧
      ∀ i < (step L).length, (((step L).getD i 0 : ℤ) : ZMod 2) = b i := by
  set m := L.length with hmdef
  set A : List ℤ := L ++ [0] with hA
  set A3 := mulT (m + 2) (mulT (m + 2) A A) A with hA3
  set U : List ℤ := (List.range (m + 3)).map fun i =>
      (if i = 3 then 1 else 0) + (if i = 0 then 0 else 15 * A3.getD (i - 1) 0) with hUdef
  set r : ℤ := ∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 * powCoeff (m + 2) U k with hr
  have hstep : step L = L ++ [-(A3.getD (m + 2) 0 - r) / 3] := rfl
  have hlen : (step L).length = m + 1 := by rw [hstep]; simp [← hmdef]
  refine ⟨hlen, fun i hi => ?_⟩
  rw [hlen] at hi
  rw [hstep]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
  · rw [List.getD_append _ _ _ _ (by omega)]
    exact h i hi'
  rw [List.getD_append_right _ _ _ _ (by omega), ← hmdef, Nat.sub_self, List.getD_cons_zero]
  let φ := Int.castRingHom (ZMod 2)
  have hd : (3 : ℤ) ∣ A3.getD (m + 2) 0 - r := div3 L m
  have hpar : ((-(A3.getD (m + 2) 0 - r) / 3 : ℤ) : ZMod 2) = φ (A3.getD (m + 2) 0 - r) := by
    show _ = ((A3.getD (m + 2) 0 - r : ℤ) : ZMod 2)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    omega
  rw [hpar]
  have hk := key φ L m
  simp only [← hA, ← hA3, ← hUdef, ← hr] at hk
  rw [hk]
  have h15 : φ 15 = 1 := by
    show ((15 : ℤ) : ZMod 2) = 1
    decide
  rw [h15, map_one, one_mul]
  set G := F φ A with hG
  have hAk : ∀ k < m, φ (A.getD k 0) = b k := by
    intro k hk
    rw [hA, List.getD_append _ _ _ _ (by omega)]
    exact h k hk

  have hdiff : X ^ m ∣ B - G := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, sub_eq_zero]
    simp only [B, hG, F, coeff_mk]
    exact (hAk k hk).symm
  obtain ⟨E, hE⟩ := hdiff
  have hBG : B = G + X ^ m * E := by rw [← hE]; ring
  have hGm : coeff m G = 0 := by
    simp only [hG, F, coeff_mk, hA]
    rw [List.getD_append_right _ _ _ _ (by omega), ← hmdef, Nat.sub_self]
    simp
  have hE0 : constantCoeff E = b m := by
    have := congrArg (coeff m) hE
    rw [map_sub, hGm, sub_zero] at this
    have e := coeff_X_pow_mul E m 0
    rw [zero_add, coeff_zero_eq_constantCoeff_apply] at e
    rw [e] at this
    simpa [B] using this.symm
  have hG1 : X ∣ G := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
    have := hAk 0 (by omega)
    simp only [hG, F, coeff_mk]
    rw [this, b0]
  have hG1c : coeff 1 G = 1 := by
    simp only [hG, F, coeff_mk]
    rw [hAk 1 (by omega), b1]
  obtain ⟨H, hH⟩ := hG1
  have hH0 : constantCoeff H = 1 := by
    have := hG1c
    rw [hH, show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at this
    exact this

  have hcube : B ^ 3 = G ^ 3 + X ^ (m + 2) * (3 * H ^ 2 * E)
      + X ^ (m + 3) * (3 * H * E ^ 2 * X ^ (m - 2)) + X ^ (m + 3) * (X ^ (2 * m - 3) * E ^ 3) := by
    have e1 : X ^ (m + 3) * X ^ (m - 2) = (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    have e2 : X ^ (m + 3) * X ^ (2 * m - 3) = (X : (ZMod 2)⟦X⟧) ^ (3 * m) := by
      rw [← pow_add]; congr 1; omega
    have f1 : (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1) = (X ^ m) ^ 2 * X := by
      rw [← pow_mul, ← pow_succ, mul_comm m]
    have f2 : (X : (ZMod 2)⟦X⟧) ^ (3 * m) = (X ^ m) ^ 3 := by
      rw [← pow_mul, mul_comm m]
    rw [hBG, hH]
    linear_combination (-(3 * H * E ^ 2)) * e1 - E ^ 3 * e2 - (3 * H * E ^ 2) * f1 - E ^ 3 * f2
  have hc3 : coeff (m + 2) (B ^ 3) = coeff (m + 2) (G ^ 3) + b m := by
    rw [hcube, map_add, map_add, map_add]
    have z : ∀ W : (ZMod 2)⟦X⟧, coeff (m + 2) (X ^ (m + 3) * W) = 0 := fun W =>
      X_pow_dvd_iff.1 (dvd_mul_right _ _) _ (by omega)
    rw [z, z, add_zero, add_zero]
    have e := coeff_X_pow_mul (3 * H ^ 2 * E) (m + 2) 0
    rw [zero_add, coeff_zero_eq_constantCoeff_apply] at e
    have e3 : constantCoeff (3 * H ^ 2 * E) = b m := by
      rw [map_mul, map_mul, map_pow, hH0, hE0, map_ofNat]
      have : (3 : ZMod 2) = 1 := by decide
      rw [this, one_pow, one_mul, one_mul]
    rw [e, e3]
  have hVW : π (m + 2) V = π (m + 2) (X ^ 3 + X * G ^ 3) := by
    unfold π V
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have h1 : X ^ (m + 2) ∣ B ^ 3 - G ^ 3 := by
      rw [hcube]
      have : (X : (ZMod 2)⟦X⟧) ^ (m + 2) ∣ X ^ (m + 3) := pow_dvd_pow _ (by omega)
      rw [add_assoc, add_assoc, add_sub_cancel_left]
      exact dvd_add (dvd_mul_right _ _) (dvd_add (this.mul_right _) (this.mul_right _))
    have : X ^ 3 + X * B ^ 3 - (X ^ 3 + X * G ^ 3) = X * (B ^ 3 - G ^ 3) := by ring
    rw [this, show m + 2 + 1 = (m + 2) + 1 from rfl, pow_succ']
    exact mul_dvd_mul_left _ h1
  have hsum : coeff (m + 2) (∑ k ∈ Finset.range ((m + 2) / 3 + 1),
        C (φ (A.getD k 0)) * (X ^ 3 + X * G ^ 3) ^ k) = coeff (m + 2) (B ^ 3) := by
    rw [main_eq (m + 2) ((m + 2) / 3 + 1) (by omega)]
    refine (π_iff (m + 2) _ _).1 ?_ _ le_rfl
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hAk k (by omega), map_mul, map_mul, map_pow, map_pow, hVW]
  rw [map_sub, hsum, hc3]
  have two : (2 : ZMod 2) = 0 := by decide
  linear_combination (-(b m)) * two

lemma inv (n : ℕ) : (step^[n] [0, 1]).length = n + 2 ∧
    ∀ i < (step^[n] [0, 1]).length, (((step^[n] [0, 1]).getD i 0 : ℤ) : ZMod 2) = b i := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    have : i < 2 := hi
    interval_cases i
    · simp [b0]
    · simp [b1]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := step_inv _ (by omega) ih.2
    exact ⟨by omega, this.2⟩

end BdrSol

public theorem solution : type_of% @_root_.OeisA392525.a_odd_iff := by
  intro n hn
  have h := BdrSol.inv (n - 1)
  have h2 := h.2 n (by omega)
  change ((a n : ℤ) : ZMod 2) = BdrSol.b n at h2
  have hz : ((a n : ℤ) : ZMod 2) = 0 ↔ ((2 : ℕ) : ℤ) ∣ a n := ZMod.intCast_zmod_eq_zero_iff_dvd _ 2
  unfold BdrSol.b at h2
  split_ifs at h2 with hk
  · refine ⟨fun _ => hk, fun _ => ?_⟩
    have : ¬ ((2 : ℕ) : ℤ) ∣ a n := fun hd => by
      rw [← hz, h2] at hd
      exact one_ne_zero hd
    omega
  · refine ⟨fun h1 => ?_, fun h1 => absurd h1 hk⟩
    have := hz.1 h2
    omega
