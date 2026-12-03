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
import Blackdrome.Statements.OEIS_A008705_1

open Polynomial

namespace OeisA008705Sol
open OeisA008705

def Agree (N : ℕ) (l : List ℤ) (F : ℤ[X]) : Prop := ∀ i ≤ N, l.getD i 0 = F.coeff i

lemma getD_map_range (N i : ℕ) (h : i ≤ N) (f : ℕ → ℤ) :
    ((List.range (N + 1)).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma mulT_agree (N : ℕ) (f g : List ℤ) (F G : ℤ[X]) (hf : Agree N f F) (hg : Agree N g G) :
    Agree N (mulT N f g) (F * G) := by
  intro i hi
  unfold mulT
  rw [getD_map_range N i hi, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hf j (by omega), hg (i - j) (by omega)]

lemma one_agree (N : ℕ) (f : List ℤ) : Agree N (powT N f 0) 1 := by
  intro i hi
  simp only [powT]
  rw [getD_map_range N i hi, coeff_one]

lemma powT_agree (N : ℕ) (f : List ℤ) (F : ℤ[X]) (hf : Agree N f F) (m : ℕ) :
    Agree N (powT N f m) (F ^ m) := by
  induction m with
  | zero => simpa using one_agree N f
  | succ m ih =>
    simp only [powT]
    rw [pow_succ]
    exact mulT_agree N _ _ _ _ ih hf

lemma omx_agree (N m : ℕ) (hm : 1 ≤ m) : Agree N (omx N m) (1 - X ^ m) := by
  intro i hi
  unfold omx
  rw [getD_map_range N i hi, coeff_sub, coeff_one, coeff_X_pow]
  by_cases h0 : i = 0
  · subst h0
    have : (0 : ℕ) ≠ m := by omega
    simp [this]
  · have hm0 : m ≠ 0 := by omega
    by_cases h1 : i = m <;> simp [h0, h1, hm0]

lemma prodT_agree (N n : ℕ) : Agree N (prodT N n) (∏ k ∈ Finset.range n, (1 - X ^ (k + 1))) := by
  induction n with
  | zero => simpa [prodT] using one_agree N []
  | succ n ih =>
    unfold prodT at ih ⊢
    rw [List.range_succ, List.foldl_append, Finset.prod_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    exact mulT_agree N _ _ _ _ ih (omx_agree N (n + 1) (by omega))

lemma a_eq (n : ℕ) : a n = ((∏ k ∈ Finset.range n, (1 - X ^ (k + 1) : ℤ[X])) ^ n).coeff n := by
  unfold a
  exact powT_agree n _ _ (prodT_agree n n) n n le_rfl

lemma keyW (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ W : ℤ[X], (1 - X) ^ p = 1 - X ^ p + C (p : ℤ) * W ∧
      W.coeff 0 = 0 ∧ W.coeff 1 = -1 ∧ W.coeff p = 0 := by
  have h1 : (1 - X : ℤ[X]) ^ p = -((X + C (-1)) ^ p) := by
    rw [← hodd.neg_pow]; congr 1; simp [sub_eq_add_neg, add_comm]
  have hc : ∀ k, ((1 - X : ℤ[X]) ^ p - 1 + X ^ p).coeff k =
      -((-1) ^ (p - k) * (p.choose k : ℤ)) - (if k = 0 then 1 else 0) + (if k = p then 1 else 0) := by
    intro k
    rw [coeff_add, coeff_sub, h1, coeff_neg, coeff_X_add_C_pow, coeff_one, coeff_X_pow]
  have hdvd : C (p : ℤ) ∣ ((1 - X : ℤ[X]) ^ p - 1 + X ^ p) := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    rw [hc k]
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      have hp0 : (0 : ℕ) ≠ p := hp.ne_zero.symm
      simp [hp0, hodd.neg_one_pow]
    rcases lt_trichotomy k p with hlt | heq | hgt
    · have : (p : ℤ) ∣ (p.choose k : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) hlt
      have hk0 : k ≠ 0 := by omega
      have hkp : k ≠ p := by omega
      simp only [hk0, hkp, if_false, sub_zero, add_zero]
      exact (dvd_neg).2 (Dvd.dvd.mul_left this _)
    · subst heq
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    · have hk0 : k ≠ 0 := by omega
      have hkp : k ≠ p := by omega
      simp [hk0, hkp, Nat.choose_eq_zero_of_lt hgt]
  obtain ⟨W, hW⟩ := hdvd
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hWc : ∀ k, (p : ℤ) * W.coeff k = -((-1) ^ (p - k) * (p.choose k : ℤ)) -
      (if k = 0 then 1 else 0) + (if k = p then 1 else 0) := by
    intro k; rw [← hc k, hW, coeff_C_mul]
  refine ⟨W, by linear_combination hW, ?_, ?_, ?_⟩
  · have h0p : (0 : ℕ) ≠ p := hp.ne_zero.symm
    apply mul_left_cancel₀ hpz
    rw [hWc 0]
    simp [h0p, hodd.neg_one_pow]
  · have := hWc 1
    have hp1 : (1 : ℕ) ≠ p := hp.one_lt.ne
    have he : Even (p - 1) := by
      obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    simp [hp1, he.neg_one_pow] at this
    apply mul_left_cancel₀ hpz
    linear_combination this
  · apply mul_left_cancel₀ hpz
    rw [hWc p]
    simp [hp.ne_zero]

lemma prod_one_add {R : Type*} [CommRing R] (q : R) (hq : q ^ 2 = 0) (s : Finset ℕ) (b : ℕ → R) :
    ∏ k ∈ s, (1 + q * b k) = 1 + q * ∑ k ∈ s, b k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
    linear_combination (b x * ∑ k ∈ s, b k) * hq

theorem main (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : a p ≡ -1 - (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨W, hW, hW0, hW1, hWp⟩ := keyW p hp hodd
  set w : ℕ → ℤ[X] := fun k => expand ℤ (k + 1) W with hw
  have hfac : ∀ k, (1 - X ^ (k + 1) : ℤ[X]) ^ p = 1 - X ^ ((k + 1) * p) + C (p : ℤ) * w k := by
    intro k
    have := congrArg (expand ℤ (k + 1)) hW
    simpa [pow_mul] using this
  obtain ⟨m, hm⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  have hr : Finset.range p = Finset.range (m + 2 + 1) := by rw [hm]
  set F : ℤ[X] := (∏ k ∈ Finset.range p, (1 - X ^ (k + 1) : ℤ[X])) ^ p with hF
  set T : ℤ[X] := ∑ k ∈ Finset.range (m + 2), w (k + 1) with hT
  set G : ℤ[X] := 1 - X ^ p + C (p : ℤ) * (T + w 0) - C (p : ℤ) * (X ^ p * T) with hG
  set I : Ideal ℤ[X] := Ideal.span {C ((p : ℤ) ^ 2), X ^ (p + 1)} with hI
  have hmemcoeff : ∀ f ∈ I, (p : ℤ) ^ 2 ∣ f.coeff p := by
    intro f hf
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hf
    rw [← huv, coeff_add, mul_comm u, coeff_C_mul, coeff_mul_X_pow']
    simp

  let π := Ideal.Quotient.mk I
  have hq : (π (C (p : ℤ))) ^ 2 = 0 := by
    rw [← map_pow, ← C_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hx : ∀ j, p + 1 ≤ j → π (X ^ j) = 0 := by
    intro j hj
    rw [Ideal.Quotient.eq_zero_iff_mem, show j = (p + 1) + (j - (p + 1)) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hFG : π F = π G := by
    rw [hF, ← Finset.prod_pow, hr, Finset.prod_range_succ']
    simp only [hfac]
    have h1 : ∀ k ∈ Finset.range (m + 2),
        π (1 - X ^ ((k + 1 + 1) * p) + C (p : ℤ) * w (k + 1)) = 1 + π (C (p : ℤ)) * π (w (k + 1)) := by
      intro k _
      rw [map_add, map_sub, map_one, map_mul, hx _ (by nlinarith)]
      ring
    rw [map_mul, map_prod, Finset.prod_congr rfl h1, prod_one_add _ hq, hG, hT]
    simp only [map_add, map_sub, map_mul, map_one, map_sum, zero_add, one_mul]
    linear_combination (∑ k ∈ Finset.range (m + 2), π (w (k + 1))) * π (w 0) * hq
  have hdiff : (p : ℤ) ^ 2 ∣ F.coeff p - G.coeff p := by
    rw [← coeff_sub]
    exact hmemcoeff _ (Ideal.Quotient.eq.1 hFG)
  have hwc0 : ∀ k, (w k).coeff 0 = 0 := by
    intro k; simp [hw, coeff_expand (Nat.succ_pos k), hW0]
  have hwcp : ∀ k, (w k).coeff p = if k + 1 ∣ p then W.coeff (p / (k + 1)) else 0 := by
    intro k; simp [hw, coeff_expand (Nat.succ_pos k)]
  have hTp : T.coeff p = -1 := by
    rw [hT, finsetSum_coeff, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero]
    · rw [hwcp, if_pos (by rw [hm]), show p / (m + 2 + 1) = 1 by rw [hm]; exact Nat.div_self (by omega), hW1]
      simp
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [hwcp, if_neg]
      intro hd
      rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
  have hT0 : T.coeff 0 = 0 := by
    rw [hT, finsetSum_coeff]; simp [hwc0]
  have hGp : G.coeff p = -1 - (p : ℤ) := by
    rw [hG, coeff_sub, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_one, coeff_X_pow,
      coeff_X_pow_mul', coeff_add, hTp, hwcp]
    simp [hp.ne_zero, hT0, hWp]
    ring
  have : a p = F.coeff p := a_eq p
  rw [this, ← hGp]
  exact (Int.modEq_iff_dvd.2 hdiff).symm

end OeisA008705Sol

theorem solution : type_of% @_root_.OeisA008705.a_prime_modEq := by
  intro p hp h3
  exact OeisA008705Sol.main p hp h3
