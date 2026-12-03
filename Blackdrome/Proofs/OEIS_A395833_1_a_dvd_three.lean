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
import Blackdrome.Statements.OEIS_A395833_1

open OeisA395833 PowerSeries

namespace BdrSol

def c (L : List ℤ) (i : ℕ) : ZMod 3 := ((L.getD i 0 : ℤ) : ZMod 3)

noncomputable def J : (ZMod 3)⟦X⟧ := rescale (-1 : ZMod 3) (PowerSeries.mk 1)

lemma coeff_J (i : ℕ) : coeff i J = (-1) ^ i := by
  simp [J, coeff_rescale]

lemma c_mulT (D : ℕ) (p q : List ℤ) (k : ℕ) (hk : k ≤ D) :
    c (mulT D p q) k = ∑ i ∈ Finset.range (k + 1), c p i * c q (k - i) := by
  have h : k < D + 1 := by omega
  simp [c, mulT, List.getD_eq_getElem?_getD, h]

lemma c_invT (L : List ℤ) (hL : ∀ i, c L i = if i ≤ 1 then 1 else 0) (d : ℕ) :
    (invT d L).length = d + 1 ∧ ∀ i ≤ d, c (invT d L) i = (-1) ^ i := by
  induction d with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [c, invT]
  | succ d ih =>
    obtain ⟨hl, hc⟩ := ih
    refine ⟨by simp [invT, hl], fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (d + 1) with h | h
    · rw [← hc i (by omega)]
      have : i < (invT d L).length := by omega
      simp only [c, invT, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    · obtain rfl : i = d + 1 := by omega
      have e : c (invT (d + 1) L) (d + 1)
          = -∑ j ∈ Finset.Icc 1 (d + 1), c L j * c (invT d L) (d + 1 - j) := by
        simp only [c, invT, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hl]
      rw [e, Finset.sum_eq_single 1]
      · rw [hL 1, show d + 1 - 1 = d by omega, hc d le_rfl, pow_succ]
        simp
      · intro j hj hj1
        have := Finset.mem_Icc.1 hj
        rw [hL j, if_neg (by omega), zero_mul]
      · intro h1
        exact absurd (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) h1

lemma c_pow (k : ℕ) (I : List ℤ) (hI : ∀ i ≤ k, c I i = (-1) ^ i) (m : ℕ) :
    ∀ i ≤ k, c ((List.range m).foldl (fun P _ => mulT k P I)
      ((List.range (k + 1)).map fun i => if i = 0 then 1 else 0)) i = coeff i (J ^ m) := by
  induction m with
  | zero =>
    intro i hi
    have h : i < k + 1 := by omega
    by_cases h0 : i = 0 <;> simp [c, List.getD_eq_getElem?_getD, h, h0, coeff_one]
  | succ m ih =>
    intro i hi
    rw [List.range_succ (n := m), List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [c_mulT _ _ _ _ hi, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (J ^ m) * coeff b J)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [ih j (by omega), hI (i - j) (by omega), coeff_J]

lemma choose3 (m : ℕ) (hm : 1 ≤ m) : 3 ∣ Nat.choose (3 * m) m := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (3 * t + 2) t
  have e : 3 * t + 2 + 1 = 3 * (t + 1) := by ring
  rw [e] at h
  refine ⟨Nat.choose (3 * t + 2) t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t)
  rw [Nat.succ_eq_add_one, ← h]
  ring

lemma coeff_J_pow_zero (k : ℕ) (hk : 2 ≤ k) : coeff (k - 1) (J ^ (2 * k - 1)) = 0 := by
  have e : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  rw [J, ← map_pow, e, mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk]
  have h3 : 3 ∣ Nat.choose (2 * k - 2 + (k - 1)) (2 * k - 2) := by
    have e1 : 2 * k - 2 + (k - 1) = 3 * (k - 1) := by omega
    have e2 : 2 * k - 2 = 3 * (k - 1) - (k - 1) := by omega
    rw [e1, e2, Nat.choose_symm (by omega)]
    exact choose3 _ (by omega)
  rw [(ZMod.natCast_eq_zero_iff _ _).2 h3, mul_zero]

lemma c_modify (l : List ℤ) (x : ℤ) (i : ℕ) (hi : i < l.length) :
    c (l.modify 0 (· + x)) i = c l i + if i = 0 then (x : ZMod 3) else 0 := by
  by_cases h : i = 0
  · subst h
    simp [c, List.getD_eq_getElem?_getD, hi]
  · simp [c, List.getD_eq_getElem?_getD, h, Ne.symm h]

lemma len_mulT (D : ℕ) (p q : List ℤ) : (mulT D p q).length = D + 1 := by
  simp [mulT]

lemma c_horner (D : ℕ) (B : List ℤ) (x : ℤ) (acc : List ℤ) (i : ℕ) (hi : i ≤ D) :
    c ((mulT D B acc).modify 0 (· + x)) i
      = (∑ j ∈ Finset.range (i + 1), c B j * c acc (i - j)) + if i = 0 then (x : ZMod 3) else 0 := by
  rw [c_modify _ _ _ (by rw [len_mulT]; omega), c_mulT _ _ _ _ hi]

lemma c_tail (D : ℕ) (B R : List ℤ) (hR : ∀ x ∈ R, (x : ZMod 3) = 0) :
    ∀ i ≤ D, c (compT D R B) i = 0 := by
  induction R with
  | nil =>
    intro i hi
    have h : i < D + 1 := by omega
    simp [compT, c, List.getD_eq_getElem?_getD, h]
  | cons x R ih =>
    intro i hi
    have e : compT D (x :: R) B = (mulT D B (compT D R B)).modify 0 (· + x) := rfl
    rw [e, c_horner _ _ _ _ _ hi, hR x (by simp), Finset.sum_eq_zero, ite_self, add_zero]
    intro j _
    rw [ih (fun y hy => hR y (by simp [hy])) (i - j) (by omega), mul_zero]

lemma c_comp (D : ℕ) (B R : List ℤ) (x y : ℤ) (hx : (x : ZMod 3) = 1) (hy : (y : ZMod 3) = 1)
    (hR : ∀ z ∈ R, (z : ZMod 3) = 0) (k : ℕ) (hk : k ≤ D) (hk0 : k ≠ 0) :
    c (compT D (x :: y :: R) B) k = c B k := by
  have e : compT D (x :: y :: R) B
      = (mulT D B ((mulT D B (compT D R B)).modify 0 (· + y))).modify 0 (· + x) := rfl
  have h1 : ∀ i ≤ D, c ((mulT D B (compT D R B)).modify 0 (· + y)) i = if i = 0 then 1 else 0 := by
    intro i hi
    rw [c_horner _ _ _ _ _ hi, hy, Finset.sum_eq_zero, zero_add]
    intro j _
    rw [c_tail D B R hR (i - j) (by omega), mul_zero]
  rw [e, c_horner _ _ _ _ _ hk, if_neg hk0, add_zero, Finset.sum_eq_single k]
  · rw [Nat.sub_self, h1 0 (by omega), if_pos rfl, mul_one]
  · intro j hj hjk
    have := Finset.mem_range.1 hj
    rw [h1 (k - j) (by omega), if_neg (by omega), mul_zero]
  · intro h
    simp at h

def Good (L : List ℤ) : Prop := ∀ i, c L i = if i ≤ 1 then 1 else 0

lemma step_good (L : List ℤ) (hlen : 2 ≤ L.length) (hL : Good L) :
    (step L).length = L.length + 1 ∧ Good (step L) := by
  refine ⟨by simp [step], ?_⟩
  set k := L.length with hk
  have hA : ∀ i, c (L ++ [0]) i = if i ≤ 1 then 1 else 0 := by
    intro i
    rw [← hL i]
    rcases Nat.lt_or_ge i L.length with h | h
    · simp only [c, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · simp only [c, List.getD_eq_getElem?_getD, List.getElem?_append_right h,
        List.getElem?_eq_none h]
      cases i - L.length <;> simp
  set A := L ++ [0] with hAdef
  set Pe := (List.range (2 * k - 1)).foldl (fun P _ => mulT k P (invT k A))
    ((List.range (k + 1)).map fun i => if i = 0 then 1 else 0) with hPe
  set B := 0 :: Pe.take k with hB
  have hs : step L = L ++ [-((compT k A B).getD k 0)] := rfl
  have hPlen : Pe.length = k + 1 := by
    rw [hPe]
    have : ∀ (l : List ℕ) (P : List ℤ), P.length = k + 1 →
        (l.foldl (fun P _ => mulT k P (invT k A)) P).length = k + 1 := by
      intro l
      induction l with
      | nil => intro P h; simpa using h
      | cons a l ih => intro P _; exact ih _ (len_mulT _ _ _)
    exact this _ _ (by simp)
  have hBk : c B k = 0 := by
    have h1 : c B k = c Pe (k - 1) := by
      have e : k = (k - 1) + 1 := by omega
      have h2 : k - 1 < k := by omega
      unfold c
      congr 1
      rw [hB]
      conv_lhs => arg 2; rw [e]
      rw [List.getD_cons_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [if_pos (by omega)]
    rw [h1, hPe, c_pow k _ (c_invT A hA k).2 _ _ (by omega)]
    exact coeff_J_pow_zero k hlen
  have hcomp : c (compT k A B) k = 0 := by
    obtain ⟨x, y, R, hxy⟩ : ∃ x y R, A = x :: y :: R := by
      have : 2 ≤ A.length := by simp [hAdef]; omega
      match A, this with
      | x :: y :: R, _ => exact ⟨x, y, R, rfl⟩
    have hx : (x : ZMod 3) = 1 := by simpa [c, hxy] using hA 0
    have hy : (y : ZMod 3) = 1 := by simpa [c, hxy] using hA 1
    have hR : ∀ z ∈ R, (z : ZMod 3) = 0 := by
      intro z hz
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hz
      have := hA (n + 2)
      rw [if_neg (by omega)] at this
      simpa [c, hxy, List.getD_eq_getElem?_getD, hn] using this
    have := c_comp k B R x y hx hy hR k le_rfl (by omega)
    rw [← hxy] at this
    rw [this, hBk]
  intro i
  rw [← hA i, hs, hAdef]
  have hv : ((-((compT k A B).getD k 0) : ℤ) : ZMod 3) = 0 := by
    rw [Int.cast_neg, neg_eq_zero]; exact hcomp
  rcases Nat.lt_or_ge i L.length with h | h
  · simp only [c, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp only [c, List.getD_eq_getElem?_getD, List.getElem?_append_right h]
    cases i - L.length with
    | zero => simpa using hv
    | succ n => simp

lemma iter (j : ℕ) : (step^[j] [1, 1]).length = j + 2 ∧ Good (step^[j] [1, 1]) := by
  induction j with
  | zero =>
    refine ⟨rfl, fun i => ?_⟩
    match i with
    | 0 => simp [c]
    | 1 => simp [c]
    | n + 2 => simp [c]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := step_good _ (by omega) ih.2
    exact ⟨by omega, this.2⟩

end BdrSol

theorem solution : type_of% @_root_.OeisA395833.a_dvd_three := by
  intro n hn
  have h := (BdrSol.iter (n - 1)).2 n
  rw [if_neg (by omega)] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h
