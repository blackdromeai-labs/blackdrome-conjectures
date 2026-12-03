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

namespace BdrSol
open OeisA382318 Polynomial

def stp (p : List ℤ × List ℤ) (i : ℕ) : List ℤ × List ℤ :=
    let n := i + 1
    let an : ℤ := if n = 1 then 1 else ∑ x ∈ Finset.Ico 1 (n - 1), ∑ y ∈ Finset.Ico 1 (n - x), p.2[x]! * p.2[y]! * p.2[n - x - y]!
    let bn : ℤ := ∑ d ∈ Nat.divisors n, (if d = n then an else p.1[d]!)
    (p.1 ++ [an], p.2 ++ [bn])

lemma state_succ (N : ℕ) : state (N+1) = stp (state N) N := by
  rw [state, List.range_succ, List.foldl_append]; rfl

lemma state_len (N : ℕ) : (state N).1.length = N+1 ∧ (state N).2.length = N+1 := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih => simp [state_succ, stp, ih.1, ih.2]

lemma pre (N k : ℕ) (h : k ≤ N) : (state N).1[k]! = a k ∧ (state N).2[k]! = b k := by
  induction N with
  | zero => obtain rfl : k = 0 := by omega
            exact ⟨rfl, rfl⟩
  | succ N ih =>
    rcases Nat.lt_or_ge k (N+1) with hk | hk
    · obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨l1, l2⟩ := state_len N
      rw [state_succ, stp]
      constructor
      · rw [← ih1, getElem!_pos ((state N).1 ++ _) k (by simp; omega),
          getElem!_pos (state N).1 k (by omega), List.getElem_append_left]
      · rw [← ih2, getElem!_pos ((state N).2 ++ _) k (by simp; omega),
          getElem!_pos (state N).2 k (by omega), List.getElem_append_left]
    · obtain rfl : k = N + 1 := by omega
      exact ⟨rfl, rfl⟩

lemma a_eq (N : ℕ) (hN : 1 ≤ N) : a (N+1) =
    ∑ x ∈ Finset.Ico 1 (N+1 - 1), ∑ y ∈ Finset.Ico 1 (N+1 - x), b x * b y * b (N+1 - x - y) := by
  obtain ⟨l1, l2⟩ := state_len N
  have e : a (N+1) = (state (N+1)).1[N+1]! := rfl
  rw [e, state_succ, stp]
  simp only
  rw [getElem!_pos _ (N+1) (by simp; omega), List.getElem_append_right (by omega)]
  simp only [l1, Nat.sub_self, List.getElem_cons_zero]
  rw [if_neg (by omega)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_Ico] at hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_Ico] at hy
  rw [(pre N x (by omega)).2, (pre N y (by omega)).2, (pre N (N+1-x-y) (by omega)).2]

lemma zero_term (f : ℕ → ZMod 3) (h0 : f 0 = 0) (m x y : ℕ)
    (h : x = 0 ∨ y = 0 ∨ m - x - y = 0) : f x * f y * f (m-x-y) = 0 := by
  rcases h with h|h|h <;> simp [h, h0]

lemma conv (f : ℕ → ZMod 3) (h0 : f 0 = 0) (m : ℕ) :
    ∑ x ∈ Finset.Ico 1 (m-1), ∑ y ∈ Finset.Ico 1 (m-x), f x * f y * f (m-x-y) =
    ∑ x ∈ Finset.range (m+1), ∑ y ∈ Finset.range (m-x+1), f x * f y * f (m-x-y) := by
  calc _ = ∑ x ∈ Finset.Ico 1 (m-1), ∑ y ∈ Finset.range (m-x+1), f x * f y * f (m-x-y) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_subset
        · intro y hy; simp at hy ⊢; omega
        · intro y hy hy'
          simp at hy hy'
          apply zero_term f h0; omega
    _ = _ := by
        apply Finset.sum_subset
        · intro x hx; simp at hx ⊢; omega
        · intro x hx hx'
          simp at hx hx'
          apply Finset.sum_eq_zero
          intro y hy; simp at hy
          apply zero_term f h0; omega

lemma coeffP (f : ℕ → ZMod 3) (M j : ℕ) (hj : j < M) :
    (∑ i ∈ Finset.range M, C (f i) * X ^ i).coeff j = f j := by
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hj]

lemma coeff3 (f : ℕ → ZMod 3) (m : ℕ) :
    (let P := ∑ i ∈ Finset.range (m+1), C (f i) * X ^ i; (P * (P * P)).coeff m) =
    ∑ x ∈ Finset.range (m+1), ∑ y ∈ Finset.range (m-x+1), f x * f y * f (m-x-y) := by
  simp only
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_range] at hx
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, coeffP f _ _ hx]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_range] at hy
  rw [coeffP f _ _ (by omega), coeffP f _ _ (by omega)]
  ring

lemma frob (f : ℕ → ZMod 3) (M : ℕ) :
    (∑ i ∈ Finset.range M, C (f i) * X ^ i) ^ 3 = ∑ i ∈ Finset.range M, C (f i) * X ^ (3 * i) := by
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← C_pow, ZMod.pow_card, ← pow_mul, mul_comm i 3]

lemma comb (f : ℕ → ZMod 3) (h0 : f 0 = 0) (n : ℕ) :
    ∑ x ∈ Finset.Ico 1 (3*n-1), ∑ y ∈ Finset.Ico 1 (3*n-x), f x * f y * f (3*n-x-y) = f n := by
  rw [conv f h0, ← coeff3]
  simp only
  rw [show ∀ P : (ZMod 3)[X], P * (P * P) = P ^ 3 from fun P => by ring, frob]
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  intro h; omega

theorem main (n : ℕ) : a (3 * n) ≡ b n [ZMOD 3] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  obtain ⟨N, hN⟩ : ∃ N, 3 * n = N + 1 := ⟨3*n-1, by omega⟩
  have := a_eq N (by omega)
  rw [← hN] at this
  rw [this]
  push_cast
  exact comb (fun i => (b i : ZMod 3)) (by rw [show b 0 = 0 from rfl, Int.cast_zero]) n

end BdrSol

theorem solution : type_of% @_root_.OeisA382318.a_three_mul := BdrSol.main
