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
import Blackdrome.Statements.OEIS_A368628_1

namespace OeisA368628Sol
open OeisA368628 Polynomial

def S (n : ℕ) : List ℤ × List ℤ × List ℤ × List ℤ := step^[n] ([1], [1], [1], [1])

lemma S_succ (n : ℕ) : S (n + 1) = step (S n) := Function.iterate_succ_apply' _ _ _

lemma len_step (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).1.length = s.1.length + 1 ∧ (step s).2.1.length = s.2.1.length + 1 ∧
    (step s).2.2.1.length = s.2.2.1.length + 1 ∧ (step s).2.2.2.length = s.2.2.2.length + 1 := by
  simp [step]

lemma len_S (n : ℕ) : (S n).1.length = n + 1 ∧ (S n).2.1.length = n + 1 ∧
    (S n).2.2.2.length = n + 1 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ]
    have := len_step (S n)
    omega

lemma step_pre (s : List ℤ × List ℤ × List ℤ × List ℤ) (j : ℕ) :
    (j < s.1.length → (step s).1.getD j 0 = s.1.getD j 0) ∧
    (j < s.2.1.length → (step s).2.1.getD j 0 = s.2.1.getD j 0) ∧
    (j < s.2.2.2.length → (step s).2.2.2.getD j 0 = s.2.2.2.getD j 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  simp only [step, List.getD_eq_getElem?_getD] <;>
  rw [List.getElem?_append_left h]

def P2 (n : ℕ) : ℤ := (S n).2.1.getD n 0
def P4 (n : ℕ) : ℤ := (S n).2.2.2.getD n 0

lemma S_get (n j : ℕ) (hj : j ≤ n) :
    (S n).1.getD j 0 = a j ∧ (S n).2.1.getD j 0 = P2 j ∧ (S n).2.2.2.getD j 0 = P4 j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · obtain ⟨l1, l2, l4⟩ := len_S n
      obtain ⟨i1, i2, i4⟩ := ih (by omega)
      obtain ⟨p1, p2, p4⟩ := step_pre (S n) j
      rw [S_succ, p1 (by omega), p2 (by omega), p4 (by omega)]
      exact ⟨i1, i2, i4⟩
    · obtain rfl : j = n + 1 := by omega
      exact ⟨rfl, rfl, rfl⟩

lemma step_new (s : List ℤ × List ℤ × List ℤ × List ℤ) (h2 : s.2.1.length = s.1.length)
    (h4 : s.2.2.2.length = s.1.length) :
    (step s).1.getD s.1.length 0 = (if (s.1.length - 1) % 2 = 0 then s.2.2.2.getD (s.1.length - 1) 0
      else s.2.1.getD (s.1.length - 1) 0) ∧
    (step s).2.1.getD s.1.length 0 = ∑ i ∈ Finset.range (s.1.length + 1),
      (step s).1.getD i 0 * (step s).1.getD (s.1.length - i) 0 ∧
    (step s).2.2.2.getD s.1.length 0 = ∑ i ∈ Finset.range (s.1.length + 1),
      (step s).2.1.getD i 0 * (step s).2.1.getD (s.1.length - i) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [step]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [h2, h4]

lemma a_succ (n : ℕ) : a (n + 1) = if n % 2 = 0 then P4 n else P2 n := by
  obtain ⟨l1, l2, l4⟩ := len_S n
  have h := (step_new (S n) (by omega) (by omega)).1
  rw [l1, Nat.add_sub_cancel] at h
  rw [(S_get n n le_rfl).2.1, (S_get n n le_rfl).2.2] at h
  show (S (n + 1)).1.getD (n + 1) 0 = _
  rw [S_succ, h]

lemma P2_eq (n : ℕ) : P2 n = ∑ i ∈ Finset.range (n + 1), a i * a (n - i) := by
  cases n with
  | zero => rfl
  | succ k =>
    obtain ⟨l1, l2, l4⟩ := len_S k
    have h := (step_new (S k) (by omega) (by omega)).2.1
    rw [l1, ← S_succ] at h
    show (S (k + 1)).2.1.getD (k + 1) 0 = _
    rw [h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [(S_get (k + 1) i (by omega)).1, (S_get (k + 1) (k + 1 - i) (by omega)).1]

lemma P4_eq (n : ℕ) : P4 n = ∑ i ∈ Finset.range (n + 1), P2 i * P2 (n - i) := by
  cases n with
  | zero => rfl
  | succ k =>
    obtain ⟨l1, l2, l4⟩ := len_S k
    have h := (step_new (S k) (by omega) (by omega)).2.2
    rw [l1, ← S_succ] at h
    show (S (k + 1)).2.2.2.getD (k + 1) 0 = _
    rw [h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [(S_get (k + 1) i (by omega)).2.1, (S_get (k + 1) (k + 1 - i) (by omega)).2.1]

lemma conv_mod2 (f : ℕ → ZMod 2) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), f i * f (m - i) = if 2 ∣ m then f (m / 2) else 0 := by
  set p : (ZMod 2)[X] := ∑ i ∈ Finset.range (m + 1), monomial i (f i) with hpdef
  have hp : ∀ j ≤ m, p.coeff j = f j := by
    intro j hj
    simp [p, coeff_monomial]
    omega
  have h1 : (p ^ 2).coeff m = ∑ i ∈ Finset.range (m + 1), f i * f (m - i) := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hp i (by omega), hp (m - i) (by omega)]
  rw [← h1, ← ZMod.expand_card, coeff_expand (by norm_num)]
  split_ifs
  · exact hp _ (by omega)
  · rfl

lemma int_mod2 (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  have := ZMod.intCast_eq_intCast_iff' x 1 2
  simpa using this.symm

lemma P2_mod2 (n : ℕ) : (P2 n : ZMod 2) = if 2 ∣ n then (a (n / 2) : ZMod 2) else 0 := by
  rw [P2_eq]; push_cast; exact conv_mod2 (fun i => (a i : ZMod 2)) n

lemma P4_mod2 (n : ℕ) : (P4 n : ZMod 2) = if 2 ∣ n then (P2 (n / 2) : ZMod 2) else 0 := by
  rw [P4_eq]; push_cast; exact conv_mod2 (fun i => (P2 i : ZMod 2)) n

lemma arith (n : ℕ) : (∃ k : ℕ, 3 * (n + 1) + 1 = 4 ^ k) ↔ 4 ∣ n ∧ ∃ k : ℕ, 3 * (n / 4) + 1 = 4 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k => rw [pow_succ] at hk; exact ⟨by omega, k, by omega⟩
  · rintro ⟨h4, k, hk⟩
    exact ⟨k + 1, by rw [pow_succ]; omega⟩

lemma a_mod2 (n : ℕ) : (a n : ZMod 2) = 1 ↔ ∃ k : ℕ, 3 * n + 1 = 4 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => rw [a_0]; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp⟩
  | succ n =>
    rw [arith, a_succ]
    split_ifs with hn
    · rw [P4_mod2, if_pos (by omega), P2_mod2]
      split_ifs with h4
      · rw [show n / 2 / 2 = n / 4 by omega, ih (n / 4) (by omega)]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by omega)⟩
    · rw [P2_mod2, if_neg (by omega)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by omega)⟩

end OeisA368628Sol

theorem solution : type_of% @_root_.OeisA368628.a_odd_iff := by
  intro n
  rw [OeisA368628Sol.int_mod2, OeisA368628Sol.a_mod2]
