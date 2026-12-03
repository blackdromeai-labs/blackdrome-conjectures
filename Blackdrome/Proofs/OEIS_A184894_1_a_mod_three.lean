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
import Blackdrome.Statements.OEIS_A184894_1

open Polynomial OeisA184894

namespace BdrSol

noncomputable def P (p : List ℤ) : (ZMod 3)[X] :=
  ∑ i ∈ Finset.range p.length, C ((p.getD i 0 : ℤ) : ZMod 3) * X ^ i

lemma getD_eq_zero (p : List ℤ) (i : ℕ) (h : p.length ≤ i) : p.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma coeff_P (p : List ℤ) (k : ℕ) : (P p).coeff k = ((p.getD k 0 : ℤ) : ZMod 3) := by
  unfold P
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    rw [getD_eq_zero p k h]; simp

lemma list_sum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma getD_map_range (d k : ℕ) (f : ℕ → ℤ) :
    ((List.range d).map f).getD k 0 = if k < d then f k else 0 := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma mulT_coeff (d k : ℕ) (p q : List ℤ) :
    (((mulT d p q).getD k 0 : ℤ) : ZMod 3) = if k < d then (P p * P q).coeff k else 0 := by
  unfold mulT
  rw [getD_map_range]
  split_ifs with h
  · rw [list_sum_range, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    simp [coeff_P]
  · simp

lemma coeff_mul_congr (A B C' : (ZMod 3)[X]) (k : ℕ) (h : ∀ i ≤ k, A.coeff i = B.coeff i) :
    (A * C').coeff k = (B * C').coeff k := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

lemma stepT_coeff (d k : ℕ) (p : List ℤ) (hk : k < d) :
    (((stepT d p).getD k 0 : ℤ) : ZMod 3) = ((p.getD k 0 : ℤ) : ZMod 3) +
      (if 3 ∣ k then ((p.getD (k / 3) 0 : ℤ) : ZMod 3) else 0) := by
  simp only [stepT]
  rw [getD_map_range, if_pos hk]
  push_cast
  congr 1
  rw [mulT_coeff, if_pos hk]
  have : (P (mulT d p p) * P p).coeff k = (P p ^ 3).coeff k := by
    rw [pow_succ]
    apply coeff_mul_congr
    intro i hi
    rw [coeff_P, mulT_coeff, if_pos (by omega), sq]
  rw [this, ← ZMod.expand_card, coeff_expand (by norm_num)]
  simp [coeff_P]

def G (j k : ℕ) : ZMod 3 :=
  if 3 ^ Nat.log 3 k = k then (j.choose (Nat.log 3 k) : ZMod 3) else 0

lemma G_succ (j k : ℕ) : G (j + 1) k = G j k + (if 3 ∣ k then G j (k / 3) else 0) := by
  by_cases h3 : 3 ∣ k
  · obtain ⟨m, rfl⟩ := h3
    rw [if_pos (dvd_mul_right 3 m)]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [G]
    · have hl : Nat.log 3 (3 * m) = Nat.log 3 m + 1 := by
        rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)
      have hdiv : 3 * m / 3 = m := by omega
      have hiff : 3 ^ (Nat.log 3 m + 1) = 3 * m ↔ 3 ^ Nat.log 3 m = m := by
        rw [pow_succ]; generalize 3 ^ Nat.log 3 m = t; omega
      simp only [G, hl, hdiv, hiff]
      split_ifs
      · rw [Nat.choose_succ_succ']; push_cast; ring
      · simp
  · rw [if_neg h3, add_zero]
    unfold G
    split_ifs with h
    · have : Nat.log 3 k = 0 := by
        by_contra hne
        apply h3; rw [← h]; exact dvd_pow_self 3 hne
      simp [this]
    · rfl

def init (d : ℕ) : List ℤ := (List.range d).map fun k => if k = 1 then 1 else 0

lemma iter_coeff (d j k : ℕ) (hk : k < d) :
    ((((stepT d)^[j] (init d)).getD k 0 : ℤ) : ZMod 3) = G j k := by
  induction j generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id, init]
    rw [getD_map_range, if_pos hk]
    unfold G
    by_cases h1 : k = 1
    · subst h1; simp
    · rw [if_neg h1]
      split_ifs with h
      · have : Nat.log 3 k ≠ 0 := by
          intro h0; rw [h0] at h; omega
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
      · simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', stepT_coeff _ _ _ hk, ih k hk, G_succ]
    congr 1
    split_ifs with h
    · rw [ih _ (by omega)]
    · rfl

lemma a365 : (3 : ℤ) ∣ a 365 := by
  suffices h : ((a 365 : ℤ) : ZMod 3) = 0 by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a 365) 3).mp h
  have : a 365 = ((stepT 730)^[365] (init 730)).getD 729 0 := rfl
  rw [this, iter_coeff 730 365 729 (by norm_num)]
  have hl : Nat.log 3 729 = 6 := by
    rw [show (729 : ℕ) = 3 ^ 6 by norm_num, Nat.log_pow (by norm_num)]
  simp only [G, hl]
  rw [if_pos (by norm_num)]
  have hc : Nat.choose 365 6 = 3151277509380 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  rw [hc, ZMod.natCast_eq_zero_iff]
  norm_num

end BdrSol

theorem solution : ¬ (type_of% @_root_.OeisA184894.a_mod_three) := by
  intro h
  exact ((h 365 (by norm_num)).mp BdrSol.a365) ⟨6, by norm_num⟩
