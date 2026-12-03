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
import Blackdrome.Statements.OEIS_A382318_1

namespace OeisA382318Sol
open OeisA382318 Polynomial

def stepF (p : List ℤ × List ℤ) (i : ℕ) : List ℤ × List ℤ :=
    let n := i + 1
    let an : ℤ := if n = 1 then 1 else ∑ x ∈ Finset.Ico 1 (n - 1), ∑ y ∈ Finset.Ico 1 (n - x), p.2[x]! * p.2[y]! * p.2[n - x - y]!
    let bn : ℤ := ∑ d ∈ Nat.divisors n, (if d = n then an else p.1[d]!)
    (p.1 ++ [an], p.2 ++ [bn])

lemma state_succ (N : ℕ) : state (N+1) = stepF (state N) N := by
  unfold state
  rw [List.range_succ, List.foldl_append]
  rfl

lemma state_len (N : ℕ) : (state N).1.length = N + 1 ∧ (state N).2.length = N + 1 := by
  induction N with
  | zero => simp [state]
  | succ N ih => simp [state_succ, stepF, ih.1, ih.2]

lemma state2_succ (N x : ℕ) (hx : x ≤ N) : (state (N+1)).2[x]! = (state N).2[x]! := by
  rw [state_succ]
  simp only [stepF]
  have hl := (state_len N).2
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]

lemma state2_eq_b (x N : ℕ) (hx : x ≤ N) : (state N).2[x]! = b x := by
  induction N, hx using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [state2_succ N x hN, ih]

lemma a_formula (m : ℕ) : a (m + 2) =
    ∑ x ∈ Finset.Ico 1 (m + 2 - 1), ∑ y ∈ Finset.Ico 1 (m + 2 - x), b x * b y * b (m + 2 - x - y) := by
  unfold a
  rw [state_succ]
  simp only [stepF]
  have hl := (state_len (m+1)).1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [hl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [if_neg (by omega)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_Ico] at hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_Ico] at hy
  rw [state2_eq_b x (m+1) (by omega), state2_eq_b y (m+1) (by omega),
    state2_eq_b (m + 2 - x - y) (m+1) (by omega)]

lemma key (f : ℕ → ZMod 3) (hf0 : f 0 = 0) (n : ℕ) (hn : ¬ 3 ∣ n) :
    ∑ x ∈ Finset.Ico 1 (n - 1), ∑ y ∈ Finset.Ico 1 (n - x), f x * f y * f (n - x - y) = 0 := by
  have inner : ∀ x ∈ Finset.Ico 1 (n - 1),
      ∑ y ∈ Finset.Ico 1 (n - x), f x * f y * f (n - x - y)
        = ∑ y ∈ Finset.range (n - x + 1), f x * f y * f (n - x - y) := by
    intro x hx
    simp only [Finset.mem_Ico] at hx
    apply Finset.sum_subset
    · intro y hy; simp only [Finset.mem_Ico, Finset.mem_range] at hy ⊢; omega
    · intro y hy hy'
      simp only [Finset.mem_Ico, Finset.mem_range] at hy hy'
      rcases (show y = 0 ∨ n - x - y = 0 by omega) with h | h <;> simp [h, hf0]
  have step1 : ∑ x ∈ Finset.Ico 1 (n - 1), ∑ y ∈ Finset.Ico 1 (n - x), f x * f y * f (n - x - y)
      = ∑ x ∈ Finset.range (n + 1), f x * ∑ y ∈ Finset.range (n - x + 1), f y * f (n - x - y) := by
    rw [Finset.sum_congr rfl inner]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    · intro x hx hx'
      simp only [Finset.mem_Ico, Finset.mem_range] at hx hx'
      apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_range] at hy
      rcases (show x = 0 ∨ y = 0 ∨ n - x - y = 0 by omega) with h | h | h <;> simp [h, hf0]
  rw [step1]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set P : (ZMod 3)[X] := ∑ i ∈ Finset.range (n + 1), monomial i (f i) with hPdef
  have hP : ∀ k ≤ n, P.coeff k = f k := by
    intro k hk
    rw [hPdef, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]; omega
  have h3 : (P * (P * P)).coeff n = 0 := by
    rw [← pow_three, ← ZMod.expand_card, coeff_expand (by norm_num), if_neg hn]
  rw [← h3, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_range] at hx
  rw [hP x (by omega), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_range] at hy
  rw [hP y (by omega), hP (n - x - y) (by omega)]

end OeisA382318Sol

open OeisA382318Sol in
theorem solution : type_of% @_root_.OeisA382318.a_three_mul_add := by
  intro n hn
  have hmain : ∀ k, 2 ≤ k → ¬ 3 ∣ k → OeisA382318.a k ≡ 0 [ZMOD 3] := by
    intro k hk h3
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [Int.modEq_zero_iff_dvd, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, a_formula]
    push_cast
    exact key (fun i => (OeisA382318.b i : ZMod 3)) (by simp [OeisA382318.b, OeisA382318.state]) (m + 2) h3
  exact ⟨hmain _ (by omega) (by omega), hmain _ (by omega) (by omega)⟩
