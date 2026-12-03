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
public import Blackdrome.Statements.OEIS_A230218_1
import Blackdrome.Statements.OEIS_A230218_1

open OeisA230218 PowerSeries Finset

namespace BdrA230218

lemma coeff_XD (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (X * d⁄dX ℤ f) = (n : ℤ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

lemma miller (G : PowerSeries ℤ) (hG : coeff 0 G = 1) (e k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * coeff (k + 1) (G ^ e) =
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i G * coeff (k + 1 - i) (G ^ e) := by
  have key : G * (X * d⁄dX ℤ (G ^ e)) = (e : PowerSeries ℤ) * ((X * d⁄dX ℤ G) * G ^ e) := by
    rw [derivative_pow]
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have h := congrArg (coeff (k + 1)) key
  have hC : (e : PowerSeries ℤ) = C (e : ℤ) := (map_natCast C e).symm
  rw [hC, coeff_C_mul, coeff_mul, coeff_mul, Finset.mul_sum] at h
  have h2 : ∑ p ∈ antidiagonal (k + 1),
      (((e : ℤ) * p.1 - p.2) * coeff p.1 G * coeff p.2 (G ^ e)) = 0 := by
    rw [← sub_eq_zero.mpr h.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_XD, coeff_XD]; ring
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((e : ℤ) * i - j) * coeff i G * coeff j (G ^ e))] at h2
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h2
  have h3 : Finset.Ico (0 + 1) (k + 1).succ = Finset.Icc 1 (k + 1) := by
    ext x; simp
  rw [h3] at h2
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.sub_zero, hG, mul_one] at h2
  have h4 : ∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i G * coeff (k + 1 - i) (G ^ e)
      = ∑ x ∈ Finset.Icc 1 (k + 1),
        ((e : ℤ) * x - ((k + 1 - x : ℕ) : ℤ)) * coeff x G * coeff (k + 1 - x) (G ^ e) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [h4]
  linear_combination -h2

lemma powCoeff_eq (B : List ℤ) (hB : B.getD 0 0 = 1) (e d : ℕ) :
    powCoeff B e d = coeff d ((mk fun i => B.getD i 0) ^ e) := by
  set G : PowerSeries ℤ := mk fun i => B.getD i 0 with hGdef
  have hG : coeff 0 G = 1 := by rw [hGdef, coeff_mk]; exact hB
  have main : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1] = (List.range (d + 1)).map (fun j => coeff j (G ^ e)) := by
    intro d
    induction d with
    | zero =>
      have : constantCoeff G = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hG
      simp [this]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.range_succ (n := d + 1), List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hs : ∑ i ∈ Finset.Icc 1 (d + 1),
          (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (d + 1)).map (fun j => coeff j (G ^ e))).getD (d + 1 - i) 0
          = ((d + 1 : ℕ) : ℤ) * coeff (d + 1) (G ^ e) := by
        rw [miller G hG e d]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        congr 1
        · rw [hGdef, coeff_mk]
        · rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
          simp
      rw [hs, Int.mul_ediv_cancel_left]
      exact_mod_cast Nat.succ_ne_zero d
  unfold powCoeff
  rw [main d, List.getD_eq_getElem _ _ (by simp)]
  simp

noncomputable def f (n : ℕ) : ZMod 2 := by
  classical
  exact if n = 0 ∨ ∃ k, n = 2 ^ k then 1 else 0

noncomputable def F : PowerSeries (ZMod 2) := mk f

lemma two0 : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have := congrArg (C (R := ZMod 2)) h
  rwa [map_ofNat, map_zero] at this

lemma sq_idem (x : ZMod 2) : x * x = x := by
  revert x; decide

lemma add_self2 (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma coeff_sq (g : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (g * g) = if n % 2 = 0 then coeff (n / 2) g else 0 := by
  rw [coeff_mul, ← Finset.sum_filter_add_sum_filter_not (antidiagonal n) (fun p => p.1 = p.2)]
  have h0 : ∑ p ∈ (antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      coeff p.1 g * coeff p.2 g = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (coeff p.2 g)]
      exact add_self2 _
    · intro p hp _ h
      rw [Finset.mem_filter] at hp
      exact hp.2 (congrArg Prod.snd h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨by omega, by omega⟩
    · intro p _
      simp
  rw [h0, add_zero]
  split_ifs with h
  · have : (antidiagonal n).filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      omega
    rw [this, Finset.sum_singleton]
    exact sq_idem _
  · have : (antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      dsimp only at hp ⊢
      omega
    rw [this, Finset.sum_empty]

lemma F_sq : F * F = F + X := by
  ext n
  rw [coeff_sq, map_add, coeff_X]
  simp only [F, coeff_mk]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · have : f 1 = 1 := by
        unfold f; rw [if_pos]; exact Or.inr ⟨0, rfl⟩
      simp [this, add_self2]
  · have hn1 : n ≠ 1 := by omega
    rw [if_neg hn1, add_zero]
    split_ifs with he
    · unfold f
      have : (n / 2 = 0 ∨ ∃ k, n / 2 = 2 ^ k) ↔ (n = 0 ∨ ∃ k, n = 2 ^ k) := by
        constructor
        · rintro (h0 | ⟨k, hk⟩)
          · omega
          · exact Or.inr ⟨k + 1, by rw [pow_succ]; omega⟩
        · rintro (h0 | ⟨k, hk⟩)
          · omega
          · cases k with
            | zero => simp at hk; omega
            | succ k => exact Or.inr ⟨k, by rw [pow_succ] at hk; omega⟩
      classical
      exact if_congr this rfl rfl
    · unfold f
      rw [if_neg]
      rintro (h0 | ⟨k, hk⟩)
      · omega
      · cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega

lemma F_const : constantCoeff F = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [F, f]

lemma lucas (m : ℕ) : ∀ k, coeff k (F ^ m + (F + 1) ^ m) =
    if k < m then ((Nat.choose (m - 1 - k) k : ℕ) : ZMod 2) else 0 := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro k
    have : F ^ 0 + (F + 1) ^ 0 = 0 := by
      rw [pow_zero, pow_zero]; linear_combination two0
    rw [this, map_zero, if_neg (Nat.not_lt_zero k)]
  | one =>
    intro k
    have : F ^ 1 + (F + 1) ^ 1 = 1 := by
      rw [pow_one, pow_one]; linear_combination F * two0
    rw [this, coeff_one]
    cases k with
    | zero => simp
    | succ k => simp
  | more m ih1 ih2 =>
    intro k
    have h1 : F ^ 2 = F + X := by rw [sq]; exact F_sq
    have h2 : (F + 1) ^ 2 = (F + 1) + X := by
      linear_combination h1 + F * two0
    have rec' : F ^ (m + 2) + (F + 1) ^ (m + 2) =
        (F ^ (m + 1) + (F + 1) ^ (m + 1)) + X * (F ^ m + (F + 1) ^ m) := by
      rw [pow_add F m 2, pow_add (F + 1) m 2, h1, h2]; ring
    rw [rec', map_add]
    cases k with
    | zero => simp [ih2 0]
    | succ k =>
      rw [coeff_succ_X_mul, ih2, ih1]
      by_cases hk : k < m
      · rw [if_pos hk, if_pos (show k + 1 < m + 2 by omega)]
        by_cases hk2 : k + 1 < m + 1
        · rw [if_pos hk2]
          have e1 : m + 2 - 1 - (k + 1) = (m - 1 - k) + 1 := by omega
          have e2 : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
          rw [e1, e2, Nat.choose_succ_succ', Nat.cast_add, add_comm]
        · omega
      · rw [if_neg hk, if_neg (show ¬ k + 1 < m + 1 by omega), add_zero]
        split_ifs with h
        · have : m + 2 - 1 - (k + 1) = 0 := by omega
          rw [this, Nat.choose_zero_succ, Nat.cast_zero]
        · rfl

lemma choose_even (m : ℕ) (hm : 2 ≤ m) : ((Nat.choose (m ^ 2) m : ℕ) : ZMod 2) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (j + 2) ^ 2 = N + 2 := ⟨(j + 2) ^ 2 - 2, by
    have : 2 ≤ (j + 2) ^ 2 := by nlinarith
    omega⟩
  have h1 := Nat.add_one_mul_choose_eq (N + 1) (j + 1)
  have h2 := Nat.add_one_mul_choose_eq N j
  have hA : Nat.choose (N + 2) (j + 2) = (j + 2) * Nat.choose (N + 1) (j + 1) := by
    have : Nat.choose (N + 2) (j + 2) * (j + 2)
        = ((j + 2) * Nat.choose (N + 1) (j + 1)) * (j + 2) := by
      calc Nat.choose (N + 2) (j + 2) * (j + 2) = (N + 2) * Nat.choose (N + 1) (j + 1) := h1.symm
        _ = _ := by rw [← hN]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hB : Nat.choose (N + 1) (j + 1) = (j + 3) * Nat.choose N j := by
    have hN1 : N + 1 = (j + 3) * (j + 1) := by nlinarith
    have : Nat.choose (N + 1) (j + 1) * (j + 1) = ((j + 3) * Nat.choose N j) * (j + 1) := by
      calc Nat.choose (N + 1) (j + 1) * (j + 1) = (N + 1) * Nat.choose N j := h2.symm
        _ = _ := by rw [hN1]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  rw [ZMod.natCast_eq_zero_iff_even, hN, hA, hB, ← mul_assoc]
  exact (Nat.even_mul_succ_self (j + 2)).mul_right _

lemma E_odd (m : ℕ) : ((m ^ 2 + m + 1 : ℕ) : ZMod 2) = 1 := by
  have : Even (m ^ 2 + m) := by
    have := Nat.even_mul_succ_self m
    rwa [show m * (m + 1) = m ^ 2 + m by ring] at this
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff_even).mpr this, zero_add, Nat.cast_one]

lemma F_pow_coeff (m : ℕ) (hm : 2 ≤ m) : coeff m (F ^ (m ^ 2 + m + 1)) = 0 := by
  have h := lucas (m ^ 2 + m + 1) m
  rw [if_pos (by omega), map_add] at h
  have h0 : coeff m ((F + 1) ^ (m ^ 2 + m + 1)) = 0 := by
    have hX : X ∣ F + 1 := by
      rw [X_dvd_iff, map_add, F_const, map_one]; decide
    have := pow_dvd_pow_of_dvd hX (m ^ 2 + m + 1)
    exact X_pow_dvd_iff.mp this m (by omega)
  have e : m ^ 2 + m + 1 - 1 - m = m ^ 2 := by omega
  rw [h0, add_zero, e] at h
  rw [h, choose_even m hm]

lemma step_inv (L : List ℤ) (m : ℕ) (hm : 2 ≤ m) (hlen : L.length = m)
    (h00 : L.getD 0 0 = 1) (hL : ∀ i < m, ((L.getD i 0 : ℤ) : ZMod 2) = f i) :
    (step L).length = m + 1 ∧ (step L).getD 0 0 = 1 ∧ ∀ i < m + 1, (((step L).getD i 0 : ℤ) : ZMod 2) = f i := by
  have hstep : step L = L ++ [-(powCoeff (L ++ [0]) (m ^ 2 + m + 1) m) /
      ((m ^ 2 + m + 1 : ℕ) : ℤ)] := by
    unfold step; rw [hlen]
  set t : ℤ := -(powCoeff (L ++ [0]) (m ^ 2 + m + 1) m) / ((m ^ 2 + m + 1 : ℕ) : ℤ) with ht
  refine ⟨by rw [hstep]; simp [hlen],
    by rw [hstep, List.getD_append _ _ _ _ (by omega)]; exact h00, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [hstep, List.getD_append _ _ _ _ (by omega)]
    exact hL i hi
  have hget : (step L).getD i 0 = t := by
    rw [hstep, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  rw [hget]
  set E := i ^ 2 + i + 1 with hE
  set G : PowerSeries ℤ := mk fun j => (L ++ [0]).getD j 0 with hGdef
  have hf0 : f 0 = 1 := by simp [f]
  have hB0 : (L ++ [0]).getD 0 0 = L.getD 0 0 := List.getD_append _ _ _ _ (by omega)
  have hB : (L ++ [0]).getD 0 0 = 1 := by
    rw [hB0]; exact h00
  have hc : powCoeff (L ++ [0]) E i = coeff i (G ^ E) := powCoeff_eq _ hB E i
  have hdvd : (E : ℤ) ∣ coeff i (G ^ E) := by
    have h1 : (E : ℤ) ∣ coeff i (G ^ E) * (i : ℤ) := by
      obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h := coeff_derivative (G ^ E) j
      rw [derivative_pow] at h
      have hC : (E : PowerSeries ℤ) = C (E : ℤ) := (map_natCast C E).symm
      rw [hC, mul_assoc, coeff_C_mul] at h
      refine ⟨coeff j (G ^ (E - 1) * d⁄dX ℤ G), ?_⟩
      rw [h, hj]; push_cast; ring
    have hco : IsCoprime (E : ℤ) (i : ℤ) :=
      ⟨1, -((i : ℤ) + 1), by rw [hE]; push_cast; ring⟩
    exact hco.dvd_of_dvd_mul_right h1
  have hct : coeff i (G ^ E) = -((E : ℤ) * t) := by
    rw [ht, hc, Int.neg_ediv_of_dvd hdvd, mul_neg, neg_neg, Int.mul_ediv_cancel' hdvd]
  set g : PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom (ZMod 2)) G with hg
  have hgc : ∀ j, coeff j g = (((L ++ [0]).getD j 0 : ℤ) : ZMod 2) := by
    intro j; rw [hg, coeff_map, hGdef, coeff_mk]; rfl
  have hglt : ∀ j < i, coeff j g = f j := by
    intro j hj
    rw [hgc, List.getD_append _ _ _ _ (by omega)]
    exact hL j hj
  have hgm : coeff i g = 0 := by
    rw [hgc, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    simp
  have hg0 : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hglt 0 (by omega), hf0]
  have hdiff : coeff i (F ^ E) - coeff i (g ^ E) = f i := by
    have hX : X ^ i ∣ F - g := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [map_sub, hglt j hj]
      simp [F]
    obtain ⟨q, hq⟩ := hX
    have hq0 : constantCoeff q = f i := by
      have := congrArg (coeff i) hq
      have h2 := coeff_X_pow_mul q i 0
      rw [Nat.zero_add] at h2
      rw [h2, map_sub, hgm, sub_zero, coeff_zero_eq_constantCoeff_apply] at this
      rw [← this]; simp [F]
    rw [← map_sub, ← geom_sum₂_mul F g E, hq, mul_comm, mul_assoc]
    have h2 := coeff_X_pow_mul (q * ∑ j ∈ Finset.range E, F ^ j * g ^ (E - 1 - j)) i 0
    rw [Nat.zero_add] at h2
    rw [h2, coeff_zero_eq_constantCoeff_apply, map_mul, hq0, map_sum]
    simp only [map_mul, map_pow, F_const, hg0, one_pow, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [hE, E_odd, mul_one]
  rw [hE, F_pow_coeff i hm, ← hE, zero_sub] at hdiff
  have hcast : coeff i (g ^ E) = ((coeff i (G ^ E) : ℤ) : ZMod 2) := by
    rw [hg, ← map_pow, coeff_map]; rfl
  rw [hcast, hct, Int.cast_neg, neg_neg, Int.cast_mul, Int.cast_natCast, hE, E_odd, one_mul] at hdiff
  exact hdiff

lemma iter_inv (k : ℕ) : (step^[k] [1, 1]).length = k + 2 ∧ (step^[k] [1, 1]).getD 0 0 = 1 ∧
    ∀ i < k + 2, (((step^[k] [1, 1]).getD i 0 : ℤ) : ZMod 2) = f i := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have h0 : f 0 = 1 := by simp [f]
    have h1 : f 1 = 1 := by
      unfold f; rw [if_pos]; exact Or.inr ⟨0, rfl⟩
    interval_cases i
    · simp [h0]
    · simp [h1]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_inv _ (k + 2) (by omega) ih.1 ih.2.1 ih.2.2

end BdrA230218

open BdrA230218 in
public theorem solution : type_of% @_root_.OeisA230218.a_odd_iff := by
  intro n hn
  have h : ((a n : ℤ) : ZMod 2) = f n := (iter_inv (n - 1)).2.2 n (by omega)
  have key : a n % 2 = 1 ↔ f n = 1 := by
    have h2 := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    rw [Int.cast_one] at h2
    rw [← h, h2]
    norm_num
  rw [key]
  unfold f
  have hn0 : n ≠ 0 := by omega
  split_ifs with hc
  · simp only [true_iff]
    exact hc.resolve_left hn0
  · constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd (Or.inr h) hc
