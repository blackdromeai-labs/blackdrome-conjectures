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
import Blackdrome.Statements.OEIS_A320625_1

namespace BdrA320625

open Finset

def c (x : ℕ) : ℤ := if x % 3 = 1 then 1 else if x % 3 = 2 then -1 else 0

def G (M N : ℕ) : ℤ := ∑ k ∈ range N, c (N - k) * (M.choose k : ℤ)

lemma c_zero : c 0 = 0 := by decide

lemma G_rec (M N : ℕ) : G (M + 1) (N + 1) = G M N + G M (N + 1) := by
  unfold G
  rw [sum_range_succ' (fun k => c (N + 1 - k) * ((M+1).choose k : ℤ)),
    sum_range_succ' (fun k => c (N + 1 - k) * (M.choose k : ℤ))]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ', Nat.cast_add, mul_add,
    sum_add_distrib, Nat.choose_zero_right]
  ring

lemma G_ext (M N L : ℕ) (h : N ≤ L) :
    G M N = ∑ k ∈ range L, c (N - k) * (M.choose k : ℤ) := by
  unfold G
  apply sum_subset (range_mono h)
  intro k _ hk
  rw [mem_range, not_lt] at hk
  rw [Nat.sub_eq_zero_of_le hk, c_zero, zero_mul]

lemma c_three (x : ℕ) : c (x + 2) + c (x + 1) + c x = 0 := by
  unfold c
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [Nat.add_mod, h]

lemma G_central (N : ℕ) :
    G (2 * N + 2) (N + 1) = G (2 * N) N + ((2 * N).choose N : ℤ) := by
  cases N with
  | zero => decide
  | succ p =>
    set N := p + 1 with hN
    have h1 : G (2 * N + 2) (N + 1) = G (2*N+1) N + G (2*N+1) (N+1) := G_rec (2*N+1) N
    have h2 : G (2*N+1) N = G (2*N) p + G (2*N) N := G_rec (2*N) p
    have h3 : G (2*N+1) (N+1) = G (2*N) N + G (2*N) (N+1) := G_rec (2*N) N
    have h4 : G (2*N) p + G (2*N) N + G (2*N) (N+1) = ((2 * N).choose N : ℤ) := by
      rw [G_ext (2*N) p (N+1) (by omega), G_ext (2*N) N (N+1) (by omega),
        G_ext (2*N) (N+1) (N+1) le_rfl, ← sum_add_distrib, ← sum_add_distrib,
        sum_range_succ]
      rw [sum_eq_zero, zero_add]
      · have e1 : p - N = 0 := by omega
        have e2 : N - N = 0 := by omega
        have e3 : N + 1 - N = 1 := by omega
        rw [e1, e2, e3, c_zero]
        simp [c]
      · intro k hk
        rw [mem_range] at hk
        have e1 : N - k = (p - k) + 1 := by omega
        have e2 : N + 1 - k = (p - k) + 2 := by omega
        rw [e1, e2, ← add_mul, ← add_mul]
        have := c_three (p - k)
        have h0 : c (p - k) + c (p - k + 1) + c (p - k + 2) = 0 := by linarith
        rw [h0, zero_mul]
    rw [h1, h2, h3]
    linarith

lemma sum_eq_G (N : ℕ) : (∑ k ∈ range N, (Nat.centralBinom k : ℤ)) = G (2 * N) N := by
  induction N with
  | zero => simp [G]
  | succ N ih =>
    rw [sum_range_succ, ih, show 2 * (N+1) = 2 * N + 2 by ring, G_central,
      Nat.centralBinom_eq_two_mul_choose]

lemma S_formula (q m : ℕ) (hq : q + 1 = 2 * (m + 1)) (hm : m % 3 = 1) :
    (OeisA320625.A006134 m : ℤ) = ∑ k ∈ range (m+1), c k * (q.choose k : ℤ) := by
  unfold OeisA320625.A006134
  rw [Nat.cast_sum, sum_eq_G, ← hq, G_rec, G_ext q m (m+1) (by omega),
    G_ext q (m+1) (m+1) le_rfl, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [← add_mul]
  congr 1
  have e : m + 1 - k = (m - k) + 1 := by omega
  rw [e]
  unfold c
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h
  · have h' : (m - k) % 3 = 1 := by omega
    simp [Nat.add_mod, h, h']
  · have h' : (m - k) % 3 = 0 := by omega
    simp [Nat.add_mod, h, h']
  · have h' : (m - k) % 3 = 2 := by omega
    simp [Nat.add_mod, h, h']

lemma choose_pred (n j : ℕ) (hj : j < 3 ^ n) :
    (((3^n - 1).choose j : ℕ) : ZMod 3) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hq : 3 ^ n = (3^n - 1) + 1 := by omega
    have hd : 3 ∣ (3^n).choose (j+1) :=
      Nat.Prime.dvd_choose_pow Nat.prime_three (by omega) (by omega)
    have h0 : (((3^n).choose (j+1) : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hd
    have hp : (3^n).choose (j+1) = (3^n-1).choose j + (3^n-1).choose (j+1) := by
      conv_lhs => rw [hq]
      rw [Nat.choose_succ_succ']
    rw [hp, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

def f (k : ℕ) : ZMod 3 := if k % 3 = 0 then 0 else (-1) ^ (k + 1)

lemma term (n k : ℕ) (hk : k < 3 ^ n) :
    ∃ t : ℤ, c k * ((3^n).choose k : ℤ) = (3^n : ℤ) * t ∧ (t : ZMod 3) = f k := by
  by_cases h : k % 3 = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [c, h]
    · simp [f, h]
  · have hk0 : k ≠ 0 := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hq : 3 ^ n = (3^n - 1) + 1 := by omega
    have hid : 3^n * (3^n-1).choose j = (3^n).choose (j+1) * (j+1) := by
      have := Nat.add_one_mul_choose_eq (3^n-1) j
      rwa [← hq] at this
    have hco : Nat.Coprime (3^n) (j+1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    have hdvd : 3^n ∣ (3^n).choose (j+1) :=
      hco.dvd_of_dvd_mul_right ⟨_, hid.symm⟩
    obtain ⟨s, hs⟩ := hdvd
    have hs' : (3^n-1).choose j = s * (j+1) := by
      have hpos : 0 < 3^n := by positivity
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hid, hs, mul_assoc]
    refine ⟨c (j+1) * s, ?_, ?_⟩
    · rw [show j.succ = j+1 from rfl, hs]
      push_cast
      ring
    · have hc : ((c (j+1) : ℤ) : ZMod 3) = ((j+1 : ℕ) : ZMod 3) := by
        rw [← ZMod.natCast_mod (j+1) 3]
        unfold c
        have : (j+1) % 3 = 1 ∨ (j+1) % 3 = 2 := by omega
        rcases this with h' | h'
        · rw [h']; decide
        · rw [h']; decide
      have h2 := choose_pred n j (by omega)
      rw [hs', Nat.cast_mul] at h2
      unfold f
      rw [if_neg h, Int.cast_mul, hc, Int.cast_natCast, mul_comm, show j.succ + 1 = j + 2 from rfl,
        h2, pow_add]
      simp

def W (M : ℕ) : ZMod 3 := ∑ k ∈ range M, f k

lemma f_period (k : ℕ) : f (k + 6) = f k := by
  unfold f
  rw [show (k+6) % 3 = k % 3 by omega, show k + 6 + 1 = (k+1) + 6 by ring, pow_add]
  have : ((-1 : ZMod 3))^6 = 1 := by decide
  rw [this, mul_one]

lemma W_period (M : ℕ) : W (M + 6) = W M := by
  induction M with
  | zero => decide
  | succ M ih =>
    unfold W at *
    rw [show M + 1 + 6 = (M + 6) + 1 by ring, sum_range_succ, ih, f_period, ← sum_range_succ]

lemma W_mod (j r : ℕ) : W (6 * j + r) = W r := by
  induction j with
  | zero => simp
  | succ j ih => rw [show 6 * (j+1) + r = (6*j+r) + 6 by ring, W_period, ih]

lemma shape (n : ℕ) (hn : 0 < n) :
    ∃ j, (n % 2 = 1 ∧ 3^n = 2 * (6*j+1) + 1) ∨ (n % 2 = 0 ∧ 3^n = 2 * (6*j+4) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  | succ n _ ih =>
    obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih
    · refine ⟨3*j, Or.inr ⟨by omega, ?_⟩⟩
      rw [pow_succ, h2]; ring
    · refine ⟨3*j+2, Or.inl ⟨by omega, ?_⟩⟩
      rw [pow_succ, h2]; ring

lemma main (n m : ℕ) (hq : 3^n = 2*m+1) (hm : m % 3 = 1) :
    ((OeisA320625.a n : ℕ) : ZMod 3) = W (m+1) := by
  have hS := S_formula (3^n) m (by omega) hm
  have ht : ∀ k, ∃ t : ℤ, k < m+1 →
      c k * ((3^n).choose k : ℤ) = (3^n : ℤ) * t ∧ (t : ZMod 3) = f k := by
    intro k
    by_cases h : k < m+1
    · obtain ⟨t, ht⟩ := term n k (by omega)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose t ht using ht
  have hS2 : (OeisA320625.A006134 m : ℤ) = (3^n : ℤ) * ∑ k ∈ range (m+1), t k := by
    rw [hS, mul_sum]
    exact sum_congr rfl fun k hk => (ht k (mem_range.1 hk)).1
  have ha : (OeisA320625.a n : ℤ) = ∑ k ∈ range (m+1), t k := by
    unfold OeisA320625.a
    rw [show (3^n - 1)/2 = m by omega, Int.natCast_div, hS2]
    push_cast
    rw [Int.mul_ediv_cancel_left]
    positivity
  have := congrArg (fun z : ℤ => (z : ZMod 3)) ha
  simp only [Int.cast_natCast, Int.cast_sum] at this
  rw [this]
  exact sum_congr rfl fun k hk => (ht k (mem_range.1 hk)).2

end BdrA320625

theorem solution : type_of% @_root_.OeisA320625.a320625_mod := by
  intro n hn
  obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := BdrA320625.shape n hn
  · have h := BdrA320625.main n _ h2 (by omega)
    rw [show 6*j+1+1 = 6*j+2 by ring, BdrA320625.W_mod,
      show BdrA320625.W 2 = ((1 : ℕ) : ZMod 3) by decide, ZMod.natCast_eq_natCast_iff'] at h
    rw [if_pos h1]
    exact h
  · have h := BdrA320625.main n _ h2 (by omega)
    rw [show 6*j+4+1 = 6*j+5 by ring, BdrA320625.W_mod,
      show BdrA320625.W 5 = ((2 : ℕ) : ZMod 3) by decide, ZMod.natCast_eq_natCast_iff'] at h
    rw [if_neg (by omega)]
    exact h
