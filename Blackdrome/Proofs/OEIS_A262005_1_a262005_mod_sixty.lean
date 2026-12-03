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
import Blackdrome.Statements.OEIS_A262005_1

open OeisA262005

namespace A262005Sol

def c (k : ℕ) : ℤ := (k:ℤ)^4 - (k:ℤ)^3 + (k:ℤ)^2 - (k:ℤ) + 1

def h (m : ℕ) : ℤ := ∏ k ∈ Finset.range m, c (k+1)

def F (m : ℕ) : ℤ := ((m:ℤ)+1) * h m

lemma h_succ (m : ℕ) : h (m+1) = h m * c (m+1) := by
  unfold h; rw [Finset.prod_range_succ]

lemma f_eq (m : ℕ) : f m = (m.factorial : ℤ) * F m := by
  induction m with
  | zero => simp [f, F, h]
  | succ m ih =>
    have : f (m+1) = f m * ((((m+1 : ℕ)) : ℤ)^5 + 1) := by
      unfold f; rw [Finset.prod_range_succ]
    rw [this, ih]
    unfold F
    rw [h_succ, Nat.factorial_succ]
    unfold c
    push_cast
    ring

lemma key_mod : ∀ x : ZMod 60, x^2 * (x^4 - 1) = 0 := by decide

lemma F_step (m : ℕ) : (((m:ZMod 60))+1) * (F (m+1) : ZMod 60) = ((m:ZMod 60)+2) * (F m : ZMod 60) := by
  have k := key_mod ((m:ZMod 60)+1)
  unfold F
  rw [h_succ]
  unfold c
  push_cast
  linear_combination (h m : ZMod 60) * k

lemma F_sum (n : ℕ) : (n : ZMod 60) * (F n : ZMod 60) = 2 * ∑ j ∈ Finset.range n, (F j : ZMod 60) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    push_cast
    rw [F_step]
    ring

def L (n : ℕ) : ℤ := (lAux n).headD 0

lemma getD_lAux (n : ℕ) : ∀ i < n, (lAux n).getD i 0 = L (n - i) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [L, lAux]
    | succ i =>
      have : (lAux (n+1)).getD (i+1) 0 = (lAux n).getD i 0 := by
        simp [lAux]
      rw [this, ih i (by omega)]
      congr 1
      omega

lemma L_succ (n : ℕ) : L (n+1) = f (n+1) - ∑ k ∈ Finset.range n, (n.choose k : ℤ) * L (k+1) * f (n - k) := by
  have : L (n+1) = f (n + 1) - ∑ k ∈ Finset.range n, (n.choose k : ℤ) * (lAux n).getD (n - 1 - k) 0 * f (n - k) := by
    simp [L, lAux]
  rw [this]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [getD_lAux n _ (by omega)]
  congr 3
  omega

lemma main (n : ℕ) : ∃ b : ℤ, L (n+1) = (n.factorial : ℤ) * b ∧ (b : ZMod 60) = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! b hb hb2 using ih
    refine ⟨((n:ℤ)+1) * F (n+1) - ∑ k ∈ Finset.range n, b k * F (n-k), ?_, ?_⟩
    · rw [L_succ, mul_sub, Finset.mul_sum]
      congr 1
      · rw [f_eq, Nat.factorial_succ]; push_cast; ring
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [hb k hk, f_eq, ← Nat.choose_mul_factorial_mul_factorial hk.le]
        push_cast
        ring
    · have hs : ∑ k ∈ Finset.range n, (b k : ZMod 60) * (F (n-k) : ZMod 60)
          = 2 * ∑ j ∈ Finset.range n, (F (j+1) : ZMod 60) := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => 2 * (F (j+1) : ZMod 60)) n]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [hb2 k hk]
        have : n - 1 - k + 1 = n - k := by omega
        rw [this]
      have h1 := F_sum (n+1)
      rw [Finset.sum_range_succ'] at h1
      have h0 : F 0 = 1 := by simp [F, h]
      rw [h0] at h1
      push_cast at h1 ⊢
      rw [hs, h1]
      ring

end A262005Sol

theorem solution : type_of% @_root_.OeisA262005.a262005_mod_sixty := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hb, hb2⟩ := A262005Sol.main m
  have ha : a (m+1) = b := by
    unfold a
    change A262005Sol.L (m+1) / _ = b
    rw [hb, Nat.add_sub_cancel]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast m.factorial_ne_zero)
  rw [ha]
  have : ((b : ℤ) : ZMod 60) = ((2 : ℤ) : ZMod 60) := by simpa using hb2
  rw [ZMod.intCast_eq_intCast_iff'] at this
  simpa using this
