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
import Blackdrome.Statements.OEIS_A384270_1

open Polynomial OeisA384270

namespace Sol

abbrev R := (ZMod 2)[X]

lemma two0 : (2 : R) = 0 := by
  have : ((2 : ℕ) : R) = 0 := CharP.cast_eq_zero R 2
  simpa using this

def Rep (d : ℕ) (p : List ℤ) (P : R) : Prop := ∀ k ≤ d, ((p.getD k 0 : ℤ) : ZMod 2) = P.coeff k

lemma getD_map_range (d k : ℕ) (f : ℕ → ℤ) (hk : k ≤ d) :
    ((List.range (d + 1)).map f).getD k 0 = f k := by
  have h : k < d + 1 := by omega
  simp [List.getD_eq_getElem?_getD, h]

lemma rep_mulT {d p q P Q} (hp : Rep d p P) (hq : Rep d q Q) : Rep d (mulT d p q) (P * Q) := by
  intro k hk
  unfold mulT
  rw [getD_map_range d k _ hk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k + 1 := Finset.mem_range.1 hi
  rw [hp i (by omega), hq (k - i) (by omega)]

lemma rep_pow {d U W} (hU : Rep d U W) (k : ℕ) :
    Rep d ((List.range k).foldl (fun P _ => mulT d P U) [1]) (W ^ k) := by
  induction k with
  | zero =>
    intro j _
    cases j with
    | zero => simp
    | succ j => simp [coeff_one]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, pow_succ]
    exact rep_mulT ih hU

lemma coeff_comp_trunc (P W : R) (r K j : ℕ) (hW : X ^ r ∣ W) (hj : j < r * (K + 1)) :
    (P.comp W).coeff j = ∑ k ∈ Finset.range (K + 1), P.coeff k * (W ^ k).coeff j := by
  set n := max (K + 1) (P.natDegree + 1) with hn
  have h1 : P.comp W = ∑ k ∈ Finset.range n, C (P.coeff k) * W ^ k := by
    unfold Polynomial.comp
    exact eval₂_eq_sum_range' C (by omega) W
  rw [h1, finsetSum_coeff]
  simp only [coeff_C_mul]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    have h2 : X ^ (r * k) ∣ W ^ k := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hW k
    have h3 : j < r * k := lt_of_lt_of_le hj (Nat.mul_le_mul_left r hk)
    rw [X_pow_dvd_iff.1 h2 j h3, mul_zero]

noncomputable def T (N : ℕ) : R := ∑ k ∈ Finset.range N, X ^ (2 ^ k)

lemma T_eq (N : ℕ) : T N ^ 2 + T N = X + X ^ (2 ^ N) := by
  induction N with
  | zero =>
    simp [T]
    linear_combination (-(X : R)) * two0
  | succ N ih =>
    have h : T (N + 1) = T N + X ^ (2 ^ N) := Finset.sum_range_succ _ _
    have h2 : (X : R) ^ (2 ^ (N + 1)) = (X ^ (2 ^ N)) ^ 2 := by rw [← pow_mul, pow_succ]
    rw [h, h2]
    linear_combination ih + (T N * X ^ (2 ^ N) + X ^ (2 ^ N)) * two0

lemma key (N M : ℕ) (hM : M ≤ 2 ^ N) :
    X ^ M ∣ (T N).comp (X ^ 3 + X * T N ^ 3) - T N ^ 3 := by
  set t := T N with ht
  set V : R := X ^ 3 + X * t ^ 3 with hV
  set x' : R := X + X ^ (2 ^ N) with hx
  have e1 : t ^ 2 + t = x' := T_eq N
  have e2 : (t.comp V) ^ 2 + t.comp V = V + V ^ (2 ^ N) := by
    have := congrArg (fun p : R => p.comp V) (T_eq N)
    simpa [← ht] using this
  have hXt : X ∣ t := by
    rw [ht]
    exact Finset.dvd_sum fun k _ => dvd_pow_self X (by positivity)
  have hXV : X ∣ V := by
    rw [hV]
    exact dvd_add (dvd_pow_self X (by norm_num)) (dvd_mul_right _ _)
  have hXc : X ∣ t.comp V := by
    have : t.comp V = ∑ k ∈ Finset.range N, V ^ (2 ^ k) := by
      rw [ht]; unfold T; simp [Polynomial.sum_comp]
    rw [this]
    exact Finset.dvd_sum fun k _ => dvd_pow hXV (by positivity)
  set D := t.comp V + t ^ 3 with hD
  have hXD : X ∣ D := dvd_add hXc (dvd_pow hXt (by norm_num))
  have e3 : (t ^ 3) ^ 2 + t ^ 3 = x' ^ 3 + x' * t ^ 3 := by
    rw [← e1]
    linear_combination (-(2 * t ^ 5 + 2 * t ^ 4)) * two0
  have hbig : X ^ M ∣ D * (D + 1) := by
    have : D * (D + 1) = V ^ (2 ^ N) + (x' ^ 3 + x' * t ^ 3 - V) := by
      have : D * (D + 1) = (t.comp V ^ 2 + t.comp V) + ((t^3)^2 + t^3) + 2 * (t.comp V * t^3) := by
        rw [hD]; ring
      rw [this, e2, e3]
      linear_combination (t.comp V * t ^ 3 + V) * two0
    rw [this]
    apply dvd_add
    · exact (pow_dvd_pow X hM).trans (pow_dvd_pow_of_dvd hXV _)
    · have h1 : x' - X ∣ (x' ^ 3 + x' * t ^ 3) - V := by
        have : (x' ^ 3 + x' * t ^ 3) - V = (x' - X) * (x' ^ 2 + x' * X + X ^ 2 + t ^ 3) := by
          rw [hV]; ring
        rw [this]; exact dvd_mul_right _ _
      have h2 : x' - X = X ^ (2 ^ N) := by rw [hx]; ring
      rw [h2] at h1
      exact (pow_dvd_pow X hM).trans h1
  have hnd : ¬ (X : R) ∣ D + 1 := by
    intro h
    have : (X : R) ∣ 1 := (dvd_add_right hXD).1 h
    exact not_isUnit_X (isUnit_of_dvd_one this)
  have hDM : X ^ M ∣ D := prime_X.pow_dvd_of_dvd_mul_right M hnd hbig
  have : t.comp V - t ^ 3 = D := by
    rw [hD]; linear_combination (-(t ^ 3)) * two0
  rw [this]; exact hDM

open Classical in
noncomputable def τ (i : ℕ) : ZMod 2 := if ∃ k : ℕ, i = 2 ^ k then 1 else 0

lemma coeff_T (N i : ℕ) (hi : i < 2 ^ N) : (T N).coeff i = τ i := by
  unfold T τ
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hk : k < N := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hi
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Nat.pow_right_injective le_rfl h).symm
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  · exact Finset.sum_eq_zero fun k _ => if_neg fun e => h ⟨k, e⟩

lemma tau0 : τ 0 = 0 := by
  unfold τ
  rw [if_neg]
  rintro ⟨k, hk⟩
  have : 0 < 2 ^ k := by positivity
  omega

lemma tau1 : τ 1 = 1 := by
  unfold τ
  rw [if_pos ⟨0, rfl⟩]

noncomputable def ofList (L : List ℤ) : R :=
  ∑ i ∈ Finset.range L.length, C ((L.getD i 0 : ℤ) : ZMod 2) * X ^ i

lemma coeff_ofList (L : List ℤ) (k : ℕ) : (ofList L).coeff k = ((L.getD k 0 : ℤ) : ZMod 2) := by
  unfold ofList
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    simp [List.getD_eq_getElem?_getD, h]

lemma step_spec (L : List ℤ) (hL : 2 ≤ L.length)
    (h : ∀ i < L.length, ((L.getD i 0 : ℤ) : ZMod 2) = τ i) :
    ∃ x : ℤ, step L = L ++ [x] ∧ (x : ZMod 2) = τ L.length := by
  refine ⟨_, rfl, ?_⟩
  set m := L.length with hm
  set d := m + 3 with hd
  set P := ofList L with hP
  set A : List ℤ := L ++ [0] with hA
  have rA : ∀ k, ((A.getD k 0 : ℤ) : ZMod 2) = P.coeff k := by
    intro k
    rw [hP, coeff_ofList, hA]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs with hk
    · rfl
    · rw [List.getElem?_eq_none (l := L) (by omega)]
      cases h : k - L.length with
      | zero => simp
      | succ n => simp
  have RA : Rep d A P := fun k _ => rA k
  set A3 := mulT d (mulT d A A) A with hA3
  set A4 := mulT d (mulT d A A) (mulT d A A) with hA4
  have R3 : Rep d A3 (P * P * P) := rep_mulT (rep_mulT RA RA) RA
  set V : List ℤ := (List.range (d + 1)).map fun i =>
    (if i = 3 then 1 else 0) + (if i = 0 then 0 else 3 * A3.getD (i - 1) 0) with hVl
  set U : List ℤ := (List.range (d + 1)).map fun i =>
    (if i = 4 then 1 else 0) + (if i = 0 then 0 else 4 * A4.getD (i - 1) 0) with hUl
  set VP : R := X ^ 3 + X * P ^ 3 with hVP
  have c3 : ((3 : ℤ) : ZMod 2) = 1 := by decide
  have c4 : ((4 : ℤ) : ZMod 2) = 0 := by decide
  have RV : Rep d V VP := by
    intro k hk
    rw [hVl, getD_map_range d k _ hk, hVP, coeff_add, coeff_X_pow]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, Int.cast_add, Int.cast_mul,
        c3, one_mul, R3 k (by omega)]
      congr 1
      · split_ifs <;> simp
      · congr 1; ring
  have RU : Rep d U (X ^ 4) := by
    intro k hk
    rw [hUl, getD_map_range d k _ hk, coeff_X_pow, Int.cast_add]
    have : (((if k = 0 then 0 else 4 * A4.getD (k - 1) 0 : ℤ)) : ZMod 2) = 0 := by
      split_ifs
      · simp
      · rw [Int.cast_mul, c4, zero_mul]
    rw [this, add_zero]
    split_ifs <;> simp
  have hXP : X ∣ P := by
    rw [X_dvd_iff, hP, coeff_ofList, h 0 (by omega), tau0]
  have hXVP : X ^ 3 ∣ VP := by
    rw [hVP]
    refine dvd_add dvd_rfl ?_
    have : (X : R) ^ 3 ∣ P ^ 3 := pow_dvd_pow_of_dvd hXP 3
    exact this.mul_left X
  set LL : List ℤ := (List.range (d + 1) |>.map fun j => (∑ k ∈ Finset.range (d / 3 + 1), A.getD k 0 *
    ((List.range k).foldl (fun P _ => mulT d P V) [1]).getD j 0)) with hLL
  have RL : Rep d LL (P.comp VP) := by
    intro j hj
    rw [hLL, getD_map_range d j _ hj, coeff_comp_trunc P VP 3 (d / 3) j hXVP (by omega)]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, rA k, rep_pow RV k j hj]
  have e1 : (((mulT d A LL).getD d 0 : ℤ) : ZMod 2) = (P * P.comp VP).coeff d :=
    rep_mulT RA RL d le_rfl
  have e2 : ((compCoeff d (d / 4) A U : ℤ) : ZMod 2) = (P ^ 4).coeff d := by
    have : P ^ 4 = P.comp (X ^ 4) := by
      rw [← expand_eq_comp_X_pow, show (4 : ℕ) = 2 * 2 from rfl, ← expand_expand,
        ZMod.expand_card, ZMod.expand_card, ← pow_mul]
    rw [this, coeff_comp_trunc P (X ^ 4) 4 (d / 4) d dvd_rfl (by omega)]
    unfold compCoeff
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, rA k, rep_pow RU k d le_rfl]
  rw [Int.cast_neg, Int.cast_sub, e1, e2, ZMod.neg_eq_self_mod_two, CharTwo.sub_eq_add,
    ← coeff_add]

  set N := m + 4 with hN
  have hN2 : m + 4 < 2 ^ N := Nat.lt_two_pow_self
  set t := T N with ht
  have htc : ∀ i ≤ m + 4, t.coeff i = τ i := fun i hi => coeff_T N i (by omega)
  have hXt : X ∣ t := by rw [X_dvd_iff, htc 0 (by omega), tau0]
  set E := P - t with hE
  have hXE : X ^ m ∣ E := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [hE, coeff_sub, htc i (by omega), hP, coeff_ofList, h i hi, sub_self]
  set VT : R := X ^ 3 + X * t ^ 3 with hVT
  have hXVT : X ^ 3 ∣ VT := by
    rw [hVT]
    refine dvd_add dvd_rfl ?_
    have : (X : R) ^ 3 ∣ t ^ 3 := pow_dvd_pow_of_dvd hXt 3
    exact this.mul_left X
  have big : X ^ (m + 4) ∣ (P * P.comp VP + P ^ 4) - E * t ^ 3 := by
    have split : (P * P.comp VP + P ^ 4) - E * t ^ 3
        = P * (P.comp VP - P.comp VT) + P * (E.comp VT) + P * (t.comp VT - t ^ 3) + E ^ 4 := by
      rw [hE, sub_comp]
      linear_combination (2 * P ^ 3 * t - 3 * P ^ 2 * t ^ 2 + 2 * P * t ^ 3) * two0
    rw [split]
    have lift : ∀ Q : R, X ^ (m + 3) ∣ Q → X ^ (m + 4) ∣ P * Q := by
      intro Q hQ
      rw [show m + 4 = 1 + (m + 3) by omega, pow_add, pow_one]
      exact mul_dvd_mul hXP hQ
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · apply lift
      have h1 : VP - VT ∣ P.comp VP - P.comp VT := by
        have := sub_dvd_eval_sub VP VT (P.map C)
        simpa [eval_map, Polynomial.comp] using this
      refine dvd_trans ?_ h1
      have h2 : VP - VT = X * (E * (P ^ 2 + P * t + t ^ 2)) := by
        rw [hVP, hVT, hE]; ring
      rw [h2, show m + 3 = 1 + (m + 2) by omega, pow_add, pow_one, pow_add]
      refine mul_dvd_mul_left X (mul_dvd_mul hXE ?_)
      rw [sq (X : R)]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · rw [sq P]; exact mul_dvd_mul hXP hXP
      · exact mul_dvd_mul hXP hXt
      · rw [sq t]; exact mul_dvd_mul hXt hXt
    · apply lift
      obtain ⟨Q, hQ⟩ := hXE
      rw [hQ, mul_comp, X_pow_comp]
      refine Dvd.dvd.mul_right ?_ _
      have : (X : R) ^ (3 * m) ∣ VT ^ m := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hXVT m
      exact (pow_dvd_pow X (by omega)).trans this
    · exact (key N (m + 4) (by omega)).mul_left P
    · have : (X : R) ^ (m * 4) ∣ E ^ 4 := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hXE 4
      exact (pow_dvd_pow X (by omega)).trans this
  have c0 := X_pow_dvd_iff.1 big d (by omega)
  rw [coeff_sub, sub_eq_zero] at c0
  rw [c0]
  obtain ⟨Q, hQ⟩ := hXE
  obtain ⟨S, hS⟩ := hXt
  have hS0 : S.coeff 0 = 1 := by
    have := htc 1 (by omega)
    rw [hS, coeff_X_mul, tau1] at this
    exact this
  have : E * t ^ 3 = (Q * S ^ 3) * X ^ d := by
    rw [hQ, hS, hd]; ring
  rw [this]
  have := coeff_mul_X_pow (Q * S ^ 3) d 0
  rw [Nat.zero_add] at this
  rw [this, mul_coeff_zero]
  have hS3 : (S ^ 3).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hS0, one_pow]
  rw [hS3, mul_one]
  have hQm : E.coeff m = Q.coeff 0 := by
    rw [hQ]
    have := coeff_X_pow_mul Q m 0
    rwa [Nat.zero_add] at this
  rw [← hQm, hE, coeff_sub, htc m (by omega), hP, coeff_ofList]
  have : L.getD m 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, hm]
  rw [this, Int.cast_zero, zero_sub, ZMod.neg_eq_self_mod_two]

lemma inv (n : ℕ) : (step^[n] [0, 1]).length = n + 2 ∧
    ∀ i < n + 2, (((step^[n] [0, 1]).getD i 0 : ℤ) : ZMod 2) = τ i := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    interval_cases i
    · simp [tau0]
    · simp [tau1]
  | succ n ih =>
    obtain ⟨hl, hc⟩ := ih
    rw [Function.iterate_succ_apply']
    set L := step^[n] [0, 1] with hL
    obtain ⟨x, hx, hx2⟩ := step_spec L (by omega) (by rw [hl]; exact hc)
    rw [hx]
    refine ⟨by simp [hl], fun i hi => ?_⟩
    by_cases h : i < L.length
    · have : (L ++ [x]).getD i 0 = L.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      rw [this]
      exact hc i (by omega)
    · have hi' : i = L.length := by omega
      have : (L ++ [x]).getD i 0 = x := by
        simp [List.getD_eq_getElem?_getD, hi']
      rw [this, hx2, hi']

end Sol

theorem solution : type_of% @_root_.OeisA384270.a_odd_iff := by
  intro n hn
  have h := (Sol.inv (n - 1)).2 n (by omega)
  have h' : ((a n : ℤ) : ZMod 2) = Sol.τ n := h
  have h2 : a n % 2 = 1 ↔ ((a n : ℤ) : ZMod 2) = 1 := by
    have := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    simpa using this.symm
  rw [h2, h']
  unfold Sol.τ
  split_ifs with hk
  · simp [hk]
  · simp [hk]
