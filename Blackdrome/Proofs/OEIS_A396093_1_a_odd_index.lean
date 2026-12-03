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
import Blackdrome.Statements.OEIS_A396093_1

namespace BdrA396093

open Finset

def T (n i : ℕ) : ℕ := if i = 0 then (if n = 0 then 1 else 0) else Nat.choose (n + i - 1) (2 * i - 1)

def S (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), T n i * c i

lemma T_eq_zero {n i : ℕ} (h : n < i) : T n i = 0 := by
  unfold T
  rw [if_neg (by omega)]
  exact Nat.choose_eq_zero_of_lt (by omega)

lemma T_rec (n j : ℕ) : T (n + 2) (j + 1) + T n (j + 1) = 2 * T (n + 1) (j + 1) + T (n + 1) j := by
  rcases j with _ | i
  · simp [T]; omega
  · unfold T
    simp only [show i + 1 + 1 ≠ 0 by omega, show i + 1 ≠ 0 by omega, if_false]
    rw [show n + 2 + (i + 1 + 1) - 1 = (n + i + 2) + 1 by omega,
      show 2 * (i + 1 + 1) - 1 = (2 * i + 2) + 1 by omega,
      show n + (i + 1 + 1) - 1 = n + i + 1 by omega,
      show n + 1 + (i + 1 + 1) - 1 = (n + i + 1) + 1 by omega,
      show n + 1 + (i + 1) - 1 = n + i + 1 by omega,
      show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
    rw [Nat.choose_succ_succ (n + i + 2), Nat.choose_succ_succ (n + i + 1) (2 * i + 1),
      Nat.choose_succ_succ (n + i + 1) (2 * i + 2)]
    ring

lemma S_ext (c : ℕ → ℕ) {n N : ℕ} (h : n ≤ N) :
    S c n = ∑ i ∈ range (N + 1), T n i * c i := by
  unfold S
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro i hi hni
  simp only [Finset.mem_range] at hi hni
  rw [T_eq_zero (by omega)]; simp

lemma S_rec (c : ℕ → ℕ) (n : ℕ) :
    S c (n + 2) + S c n = 2 * S c (n + 1) + S (fun i => c (i + 1)) (n + 1)
      + (if n = 0 then c 0 else 0) := by
  rw [S_ext c (show n ≤ n + 2 by omega), S_ext c (show n + 1 ≤ n + 2 by omega)]
  unfold S
  beta_reduce
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 2),
    Finset.sum_range_succ' _ (n + 2)]
  have key : ∑ i ∈ range (n + 2), T (n + 2) (i + 1) * c (i + 1)
      + ∑ i ∈ range (n + 2), T n (i + 1) * c (i + 1)
      = 2 * ∑ i ∈ range (n + 2), T (n + 1) (i + 1) * c (i + 1)
      + ∑ i ∈ range (n + 1 + 1), T (n + 1) i * c (i + 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := T_rec n i
    rw [← add_mul, this]; ring
  have h0 : T (n + 2) 0 = 0 := by simp [T]
  have h1 : T (n + 1) 0 = 0 := by simp [T]
  rw [h0, h1]
  by_cases hn : n = 0
  · subst hn; simp [T] at key ⊢; omega
  · have h2 : T n 0 = 0 := by simp [T, hn]
    rw [h2, if_neg hn]; omega

lemma S_rec2 (c : ℕ → ℕ) (n : ℕ) :
    S c (n + 2) % 2 = (S c n + S (fun i => c (i + 1)) (n + 1)
      + (if n = 0 then c 0 else 0)) % 2 := by
  have := S_rec c n
  omega

lemma S_zero (c : ℕ → ℕ) : S c 0 = c 0 := by simp [S, T]

lemma S_one (c : ℕ → ℕ) : S c 1 = c 1 := by
  simp [S, T, Finset.sum_range_succ]

def bit (C i : ℕ) : ℕ := C / 2 ^ i % 2

def F1 (r n : ℕ) : ℕ := if n = 0 then r else bit 1314 (r * 6 + n % 6)

def F2 (r n : ℕ) : ℕ := if n = 0 then bit 34 r else bit 293299489970668170 (r * 10 + n % 10)

lemma step1 (r : ℕ) (hr : r < 2) (n : ℕ) :
    F1 r (n + 2) = (F1 r n + F1 ((r + 1) % 2) (n + 1) + (if n = 0 then r else 0)) % 2 := by
  rcases n with _ | m
  · interval_cases r <;> decide
  · unfold F1
    simp only [show m + 1 + 2 ≠ 0 by omega, show m + 1 + 1 ≠ 0 by omega,
      show m + 1 ≠ 0 by omega, if_false, add_zero]
    rw [show (m + 1 + 2) % 6 = (m % 6 + 3) % 6 by omega,
      show (m + 1 + 1) % 6 = (m % 6 + 2) % 6 by omega,
      show (m + 1) % 6 = (m % 6 + 1) % 6 by omega]
    have ht := Nat.mod_lt m (show 6 > 0 by omega)
    generalize m % 6 = t at *
    interval_cases r <;> interval_cases t <;> decide

lemma L1 (n : ℕ) : ∀ k, S (fun j => j + k) n % 2 = F1 (k % 2) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n, ih with
    | 0, _ => simp [S_zero, F1]
    | 1, _ =>
      rw [S_one]
      have h := Nat.mod_lt k (show 2 > 0 by omega)
      have e : (1 + k) % 2 = (k % 2 + 1) % 2 := by omega
      rw [e]
      generalize k % 2 = r at *
      interval_cases r <;> decide
    | n + 2, ih =>
      rw [S_rec2, step1 (k % 2) (Nat.mod_lt _ (by omega)) n]
      have h1 := ih n (by omega) k
      have hf : (fun i => (fun j => j + k) (i + 1)) = (fun j => j + (k + 1)) := by
        funext i; show i + 1 + k = i + (k + 1); omega
      rw [hf]
      have h2 := ih (n + 1) (by omega) (k + 1)
      rw [show (k % 2 + 1) % 2 = (k + 1) % 2 by omega]
      split_ifs with hn
      · subst hn; beta_reduce at *; omega
      · omega

def b (n : ℕ) : ℕ := S (fun j => j) n

lemma b_mod (n : ℕ) : b n % 2 = F1 0 n := by
  simpa [b] using L1 n 0

lemma bF (k : ℕ) : b k % 2 = F2 (k % 6) 0 := by
  rw [b_mod]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; decide
  · unfold F1 F2
    rw [if_neg (by omega)]
    simp only [if_true, zero_mul, zero_add]
    have ht := Nat.mod_lt k (show 6 > 0 by omega)
    generalize k % 6 = t at *
    interval_cases t <;> decide

lemma step2 (r : ℕ) (hr : r < 6) (n : ℕ) :
    F2 r (n + 2) = (F2 r n + F2 ((r + 1) % 6) (n + 1) + (if n = 0 then F2 r 0 else 0)) % 2 := by
  rcases n with _ | m
  · interval_cases r <;> decide
  · unfold F2
    simp only [show m + 1 + 2 ≠ 0 by omega, show m + 1 + 1 ≠ 0 by omega,
      show m + 1 ≠ 0 by omega, if_false, add_zero]
    rw [show (m + 1 + 2) % 10 = (m % 10 + 3) % 10 by omega,
      show (m + 1 + 1) % 10 = (m % 10 + 2) % 10 by omega,
      show (m + 1) % 10 = (m % 10 + 1) % 10 by omega]
    have ht := Nat.mod_lt m (show 10 > 0 by omega)
    generalize m % 10 = t at *
    interval_cases r <;> interval_cases t <;> decide

lemma L2 (n : ℕ) : ∀ k, S (fun i => b (i + k)) n % 2 = F2 (k % 6) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n, ih with
    | 0, _ => rw [S_zero]; simpa using bF k
    | 1, _ =>
      rw [S_one, bF]
      have h := Nat.mod_lt k (show 6 > 0 by omega)
      have e : (1 + k) % 6 = (k % 6 + 1) % 6 := by omega
      rw [e]
      generalize k % 6 = r at *
      interval_cases r <;> decide
    | n + 2, ih =>
      rw [S_rec2, step2 (k % 6) (Nat.mod_lt _ (by omega)) n]
      have h1 := ih n (by omega) k
      have hf : (fun i => (fun i => b (i + k)) (i + 1)) = (fun i => b (i + (k + 1))) := by
        funext i; show b (i + 1 + k) = b (i + (k + 1)); rw [show i + 1 + k = i + (k + 1) by omega]
      rw [hf]
      have h2 := ih (n + 1) (by omega) (k + 1)
      rw [show (k % 6 + 1) % 6 = (k + 1) % 6 by omega]
      have h3 := bF k
      split_ifs with hn
      · simp only [zero_add] at h1 h2 h3 ⊢; omega
      · omega

lemma icc_range (g : ℕ → ℕ) (n : ℕ) : ∑ i ∈ Icc 1 n, g i = ∑ i ∈ range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

lemma a_eq (n : ℕ) : OeisA396093.a n = S b n := by
  unfold OeisA396093.a
  rw [icc_range]
  unfold S
  rw [Finset.sum_range_succ']
  have hb0 : b 0 = 0 := by simp [b, S_zero]
  rw [hb0, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  unfold b S
  rw [icc_range, Finset.sum_range_succ' (fun x => T (i + 1) x * x), mul_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [T, show i + 1 ≠ 0 by omega, show j + 1 ≠ 0 by omega, if_false]
  ring

lemma a_mod (n : ℕ) : OeisA396093.a n % 2 = F2 0 n := by
  rw [a_eq]
  simpa using L2 n 0

end BdrA396093

open BdrA396093 in
theorem solution : type_of% @_root_.OeisA396093.a_odd_index := by
  intro n hn
  rw [Nat.dvd_iff_mod_eq_zero, a_mod]
  unfold F2
  rw [if_neg (by omega)]
  simp only [zero_mul, zero_add]
  have e : (2 * n - 1) % 10 = (2 * (n % 5) + 9) % 10 := by omega
  rw [e]
  constructor
  · intro h
    have ht := Nat.mod_lt n (show 5 > 0 by omega)
    have : n % 5 = 3 := by
      generalize n % 5 = t at *
      interval_cases t <;> simp_all [bit]
    exact ⟨(n + 2) / 5, by omega, by omega⟩
  · rintro ⟨k, hk, hk2⟩
    have : n % 5 = 3 := by omega
    rw [this]; decide
