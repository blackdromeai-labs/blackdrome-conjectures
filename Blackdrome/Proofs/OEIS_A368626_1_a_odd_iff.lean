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
import Blackdrome.Statements.OEIS_A368626_1

namespace OeisA368626Sol
open OeisA368626

noncomputable def S (n : ℕ) := (step^[n]) ([1], [1], [1], [1])

lemma S_succ (n : ℕ) : S (n+1) = step (S n) := Function.iterate_succ_apply' _ _ _

lemma step_fst (s : List ℤ × List ℤ × List ℤ × List ℤ) : (step s).1 = s.1 ++
    [if (s.1.length - 1) % 2 = 0 then s.2.2.1.getD (s.1.length-1) 0
      else s.2.1.getD (s.1.length-1) 0] := rfl

lemma step_snd (s : List ℤ × List ℤ × List ℤ × List ℤ) : (step s).2.1 = s.2.1 ++
    [∑ i ∈ Finset.range (s.1.length + 1),
      (step s).1.getD i 0 * (step s).1.getD (s.1.length - i) 0] := rfl

lemma step_thd (s : List ℤ × List ℤ × List ℤ × List ℤ) : (step s).2.2.1 = s.2.2.1 ++
    [∑ i ∈ Finset.range (s.1.length + 1),
      (step s).1.getD i 0 * (step s).2.1.getD (s.1.length - i) 0] := rfl

lemma len (n : ℕ) : (S n).1.length = n+1 ∧ (S n).2.1.length = n+1 ∧ (S n).2.2.1.length = n+1 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ, step_fst, step_snd, step_thd]
    simp [ih.1, ih.2.1, ih.2.2]

lemma getD_app (l : List ℤ) (x : ℤ) (i : ℕ) (h : i < l.length) : (l ++ [x]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_len (l : List ℤ) (x : ℤ) : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_app_len' (l : List ℤ) (x : ℤ) (k : ℕ) (h : l.length = k) : (l ++ [x]).getD k 0 = x := by
  subst h; exact getD_app_len l x

noncomputable def p2 (i : ℕ) : ℤ := (S i).2.1.getD i 0
noncomputable def p3 (i : ℕ) : ℤ := (S i).2.2.1.getD i 0

lemma stable (N i : ℕ) (h : i ≤ N) : (S N).1.getD i 0 = a i ∧ (S N).2.1.getD i 0 = p2 i ∧
    (S N).2.2.1.getD i 0 = p3 i := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl⟩
  | succ N hN ih =>
    obtain ⟨l1, l2, l3⟩ := len N
    rw [S_succ, step_fst, step_snd, step_thd]
    refine ⟨?_, ?_, ?_⟩
    · rw [getD_app _ _ _ (by omega)]; exact ih.1
    · rw [getD_app _ _ _ (by omega)]; exact ih.2.1
    · rw [getD_app _ _ _ (by omega)]; exact ih.2.2

lemma a_zero : a 0 = 1 := rfl
lemma p2_zero : p2 0 = 1 := rfl

lemma a_succ (n : ℕ) : a (n+1) = if n % 2 = 0 then p3 n else p2 n := by
  have h : a (n+1) = (S (n+1)).1.getD (n+1) 0 := rfl
  obtain ⟨l1, l2, l3⟩ := len n
  rw [h, S_succ, step_fst, l1]
  have : n + 1 = (S n).1.length := l1.symm
  conv_lhs => rw [show n + 1 = ((S n).1).length from l1.symm]
  rw [getD_app_len, l1, Nat.add_sub_cancel, (stable n n le_rfl).2.1, (stable n n le_rfl).2.2]

lemma p2_succ (n : ℕ) : p2 (n+1) = ∑ i ∈ Finset.range (n+2), a i * a (n+1-i) := by
  have h : p2 (n+1) = (S (n+1)).2.1.getD (n+1) 0 := rfl
  obtain ⟨l1, l2, l3⟩ := len n
  rw [h, S_succ, step_snd, getD_app_len' _ _ _ l2, l1, ← S_succ]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [(stable (n+1) i (by omega)).1, (stable (n+1) (n+1-i) (by omega)).1]

lemma p2_eq (n : ℕ) : p2 n = ∑ i ∈ Finset.range (n+1), a i * a (n-i) := by
  cases n with
  | zero => simp [p2_zero, a_zero]
  | succ n => exact p2_succ n

lemma p3_eq (n : ℕ) : p3 n = ∑ i ∈ Finset.range (n+1), a i * p2 (n-i) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : p3 (n+1) = (S (n+1)).2.2.1.getD (n+1) 0 := rfl
    obtain ⟨l1, l2, l3⟩ := len n
    rw [h, S_succ, step_thd, getD_app_len' _ _ _ l3, l1, ← S_succ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [(stable (n+1) i (by omega)).1, (stable (n+1) (n+1-i) (by omega)).2.1]

open Polynomial in
lemma frob (f : ℕ → ZMod 2) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), f i * f (k-i) = if k % 2 = 0 then f (k/2) else 0 := by
  set F : (ZMod 2)[X] := ∑ i ∈ Finset.range (k+1), C (f i) * X ^ i with hF
  have hc : ∀ j, j ≤ k → F.coeff j = f j := by
    intro j hj
    rw [hF, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]; omega
  have h1 : (F * F).coeff k = ∑ i ∈ Finset.range (k+1), f i * f (k-i) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * F.coeff j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hc i (by omega), hc (k-i) (by omega)]
  have h2 : F * F = expand (ZMod 2) 2 F := by
    rw [← sq, ← map_frobenius_expand 2 F, ZMod.frobenius_zmod, Polynomial.map_id]
  rw [← h1, h2, coeff_expand (by norm_num)]
  by_cases hk : k % 2 = 0
  · rw [if_pos (Nat.dvd_of_mod_eq_zero hk), if_pos hk, hc _ (Nat.div_le_self _ _)]
  · rw [if_neg (fun h => hk (Nat.mod_eq_zero_of_dvd h)), if_neg hk]

lemma p2c (k : ℕ) : (p2 k : ZMod 2) = if k % 2 = 0 then (a (k/2) : ZMod 2) else 0 := by
  rw [p2_eq]; push_cast; exact frob (fun i => (a i : ZMod 2)) k

lemma a_even (l : ℕ) : (a (2*l+2) : ZMod 2) = 0 := by
  rw [show 2*l+2 = (2*l+1)+1 by ring, a_succ, if_neg (by omega), p2c, if_neg (by omega)]

lemma p3c (j : ℕ) : (p3 (2*j) : ZMod 2) = (a j : ZMod 2) := by
  rw [p3_eq]; push_cast
  rw [Finset.sum_eq_single 0]
  · rw [p2c, if_pos (by omega)]; simp [a_zero]
  · intro b hb hb0
    rw [Finset.mem_range] at hb
    rcases Nat.even_or_odd' b with ⟨l, rfl | rfl⟩
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [show 2*(l'+1) = 2*l'+2 by ring, a_even]; simp
    · rw [p2c, if_neg (by omega)]; simp
  · simp

lemma a_odd (j : ℕ) : (a (2*j+1) : ZMod 2) = (a j : ZMod 2) := by
  rw [a_succ, if_pos (by omega), p3c]

lemma main (n : ℕ) : ((a n : ZMod 2) = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rcases j with _ | l
      · simp [a_zero]; exact ⟨0, rfl⟩
      · rw [show 2*(l+1) = 2*l+2 by ring, a_even]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · rw [pow_succ] at hk; omega
    · rw [a_odd, ih j (by omega)]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k+1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ] at hk; exact ⟨k, by omega⟩

end OeisA368626Sol

theorem solution : type_of% @_root_.OeisA368626.a_odd_iff := by
  intro n
  rw [← OeisA368626Sol.main n, show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by simp,
    ZMod.intCast_eq_intCast_iff']
  norm_num
