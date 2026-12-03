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
import Blackdrome.Statements.OEIS_A383377_1

open OeisA383377 PowerSeries

namespace BdrA383377

lemma step_length (L : List ℤ) : (step L).length = L.length + 1 := by
  simp [step]

lemma iter_length (n : ℕ) : ((step^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', step_length, ih]

lemma step_getD_lt (L : List ℤ) (k : ℕ) (hk : k < L.length) :
    (step L).getD k 0 = L.getD k 0 := by
  unfold step
  exact List.getD_append _ _ _ _ hk

lemma iter_getD (n k : ℕ) (hk : k ≤ n) : ((step^[n]) [1]).getD k 0 = a k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [Function.iterate_succ_apply', step_getD_lt _ _ (by rw [iter_length]; exact h)]
      exact ih (by omega)
    · obtain rfl : k = n + 1 := by omega
      rfl

lemma invT_length (L : List ℤ) (d : ℕ) : (invT L d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [invT, ih]

lemma invT_getD (L : List ℤ) (d : ℕ)
    (hL : ∀ i, 1 ≤ i → i ≤ d → ((L.getD i 0 : ℤ) : ZMod 2) = if i = 1 then 1 else 0) :
    ∀ i ≤ d, (((invT L d).getD i 0 : ℤ) : ZMod 2) = 1 := by
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [invT]
  | succ d ih =>
    have ih' := ih (fun i h1 h2 => hL i h1 (by omega))
    intro i hi
    simp only [invT]
    rcases Nat.lt_or_ge i (d + 1) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [invT_length]; exact h)]
      exact ih' i (by omega)
    · obtain rfl : i = d + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [invT_length])]
      rw [invT_length, Nat.sub_self, List.getD_cons_zero, Int.cast_neg, Int.cast_sum]
      rw [Finset.sum_eq_single 1]
      · rw [Int.cast_mul, hL 1 le_rfl (by omega), ih' (d + 1 - 1) (by omega)]
        simp [ZMod.neg_eq_self_mod_two]
      · intro j hj hj1
        rw [Finset.mem_Icc] at hj
        rw [Int.cast_mul, hL j hj.1 hj.2, if_neg hj1, zero_mul]
      · intro h1
        exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1

lemma mulT_getD (d : ℕ) (p q : List ℤ) (k : ℕ) (hk : k ≤ d) :
    (mulT d p q).getD k 0 = ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
  have h : k < d + 1 := by omega
  simp [mulT, List.getD_eq_getElem?_getD, h]

lemma pow_getD (d : ℕ) (I : List ℤ) (hI : ∀ j ≤ d, ((I.getD j 0 : ℤ) : ZMod 2) = 1) (m : ℕ) :
    ∀ k ≤ d, ((((List.range m).foldl (fun P _ => mulT d P I) [1]).getD k 0 : ℤ) : ZMod 2)
      = coeff k ((PowerSeries.mk 1 : PowerSeries (ZMod 2)) ^ m) := by
  induction m with
  | zero =>
    intro k _
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | succ m ih =>
    intro k hk
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mulT_getD _ _ _ _ hk, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Int.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [Int.cast_mul, ih i (by omega), hI (k - i) (by omega)]
    simp

lemma abs_cast (c : ℤ) : ((|c| : ℤ) : ZMod 2) = (c : ZMod 2) := by
  rcases abs_choice c with h | h <;> rw [h]
  rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]

lemma main (n : ℕ) : ((a n : ℤ) : ZMod 2) = if n ≤ 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    cases n with
    | zero => simp [a]
    | succ n =>
      set L := (step^[n]) [1] with hLdef
      have hlen : L.length = n + 1 := iter_length n
      have ha : a (n + 1) = (step L).getD (n + 1) 0 := by
        unfold a
        rw [Function.iterate_succ_apply']
      have hI : ∀ i ≤ n, (((invT L n).getD i 0 : ℤ) : ZMod 2) = 1 := by
        apply invT_getD
        intro i h1 h2
        rw [hLdef, iter_getD n i h2, IH i (by omega)]
        by_cases h : i = 1
        · simp [h]
        · rw [if_neg h, if_neg (by omega)]
      have key : ((a (n + 1) : ℤ) : ZMod 2) = ((2 ^ n : ℕ) : ZMod 2) := by
        rw [ha]
        unfold step
        simp only [hlen]
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero,
          Int.cast_sum, ← Nat.sum_range_choose n, Nat.cast_sum]
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by congr 1) (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        rw [abs_cast, pow_getD (n + 1 - (1 + j)) (invT L (n + 1 - 1))
          (fun i hi => hI i (by omega)) (1 + j) _ le_rfl]
        rw [Nat.add_comm 1 j, mk_one_pow_eq_mk_choose_add, coeff_mk]
        congr 2
        omega
      rw [key]
      cases n with
      | zero => simp
      | succ n =>
        rw [if_neg (by omega), Nat.cast_pow]
        have : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [this, zero_pow (by omega)]

end BdrA383377

theorem solution : type_of% @_root_.OeisA383377.a_even := by
  intro n hn
  have h := BdrA383377.main n
  rw [if_neg (by omega)] at h
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
