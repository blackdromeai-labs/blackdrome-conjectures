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
import Blackdrome.Statements.OEIS_A380710_1

namespace A380710Sol
open OeisA380710 PowerSeries

def S (n : ℕ) := step^[n] ([1], [1], [1], [1])

lemma S_succ (n : ℕ) : S (n+1) = step (S n) := Function.iterate_succ_apply' _ _ _

lemma len (n : ℕ) : (S n).1.length = n+1 ∧ (S n).2.1.length = n+1 ∧
    (S n).2.2.1.length = n+1 ∧ (S n).2.2.2.length = n+1 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [S_succ]
    simp only [step, List.length_append, List.length_singleton]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

def aS (n : ℕ) : ℤ := (S n).1.getD n 0
def iS (n : ℕ) : ℤ := (S n).2.1.getD n 0
def qS (n : ℕ) : ℤ := (S n).2.2.1.getD n 0
def pS (n : ℕ) : ℤ := (S n).2.2.2.getD n 0

lemma pre (n i : ℕ) (hi : i ≤ n) : (S (n+1)).1.getD i 0 = (S n).1.getD i 0 ∧
    (S (n+1)).2.1.getD i 0 = (S n).2.1.getD i 0 ∧
    (S (n+1)).2.2.1.getD i 0 = (S n).2.2.1.getD i 0 ∧
    (S (n+1)).2.2.2.getD i 0 = (S n).2.2.2.getD i 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := len n
  rw [S_succ]
  simp only [step]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [List.getD_append] <;> omega

lemma stab (n : ℕ) : ∀ i ≤ n, (S n).1.getD i 0 = aS i ∧ (S n).2.1.getD i 0 = iS i ∧
    (S n).2.2.1.getD i 0 = qS i ∧ (S n).2.2.2.getD i 0 = pS i := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n+1) with h | h
    · obtain ⟨p1, p2, p3, p4⟩ := pre n i (by omega)
      obtain ⟨q1, q2, q3, q4⟩ := ih i (by omega)
      rw [p1, p2, p3, p4]
      exact ⟨q1, q2, q3, q4⟩
    · obtain rfl : i = n + 1 := by omega
      exact ⟨rfl, rfl, rfl, rfl⟩

lemma S1 (n : ℕ) : (S (n+1)).1 = (S n).1 ++ [∑ i ∈ Finset.range (S n).1.length,
    (S n).1.getD i 0 * (S n).2.2.2.getD ((S n).1.length - 1 - i) 0] := by
  rw [S_succ]; rfl

lemma S2 (n : ℕ) : (S (n+1)).2.1 = (S n).2.1 ++ [-∑ i ∈ Finset.Icc 1 (S n).1.length,
    (S (n+1)).1.getD i 0 * (S n).2.1.getD ((S n).1.length - i) 0] := by
  rw [S_succ]; rfl

lemma S3 (n : ℕ) : (S (n+1)).2.2.1 = (S n).2.2.1 ++ [∑ i ∈ Finset.range ((S n).1.length + 1),
    (S (n+1)).2.1.getD i 0 * (S (n+1)).2.1.getD ((S n).1.length - i) 0] := by
  rw [S_succ]; rfl

lemma S4 (n : ℕ) : (S (n+1)).2.2.2 = (S n).2.2.2 ++ [|∑ i ∈ Finset.range ((S n).1.length + 1),
    (S (n+1)).2.1.getD i 0 * (S (n+1)).2.1.getD ((S n).1.length - i) 0|] := by
  rw [S_succ]; rfl

lemma getD_last (l : List ℤ) (x : ℤ) (k : ℕ) (hk : l.length = k) : (l ++ [x]).getD k 0 = x := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hk]

lemma a_succ (n : ℕ) : aS (n+1) = ∑ i ∈ Finset.range (n+1), aS i * pS (n - i) := by
  obtain ⟨h1, h2, h3, h4⟩ := len n
  show (S (n+1)).1.getD (n+1) 0 = _
  rw [S1, getD_last _ _ _ (by omega), h1]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [(stab n i (by omega)).1, (stab n (n + 1 - 1 - i) (by omega)).2.2.2]
  congr 2

lemma i_succ (n : ℕ) : iS (n+1) = -∑ k ∈ Finset.range (n+1), aS (k+1) * iS (n - k) := by
  obtain ⟨h1, h2, h3, h4⟩ := len n
  show (S (n+1)).2.1.getD (n+1) 0 = _
  rw [S2, getD_last _ _ _ (by omega), h1]
  have : Finset.Icc 1 (n+1) = Finset.Ico 1 (n+2) := by ext; simp; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  congr 1
  apply Finset.sum_congr (by congr 1)
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [(stab (n+1) (1 + k) (by omega)).1, (stab n (n + 1 - (1 + k)) (by omega)).2.1]
  congr 2 <;> omega

lemma q_eq (n : ℕ) : qS n = ∑ k ∈ Finset.range (n+1), iS k * iS (n - k) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨h1, h2, h3, h4⟩ := len n
    show (S (n+1)).2.2.1.getD (n+1) 0 = _
    rw [S3, getD_last _ _ _ (by omega), h1]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [(stab (n+1) k (by omega)).2.1, (stab (n+1) (n + 1 - k) (by omega)).2.1]

lemma p_eq (n : ℕ) : pS n = |qS n| := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨h1, h2, h3, h4⟩ := len n
    show (S (n+1)).2.2.2.getD (n+1) 0 = |(S (n+1)).2.2.1.getD (n+1) 0|
    rw [S3, S4, getD_last _ _ _ (by omega), getD_last _ _ _ (by omega)]

lemma add_self2 (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
lemma mul_self2 (x : ZMod 2) : x * x = x := by revert x; decide

lemma frob_odd (f : PowerSeries (ZMod 2)) (n : ℕ) : coeff (2*n+1) (f*f) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (coeff p.2 f)]
    exact add_self2 _
  · intro p hp _ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have := congrArg Prod.fst h
    simp at this
    omega
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · intro p _
    exact Prod.swap_swap p

lemma frob_even (f : PowerSeries (ZMod 2)) (n : ℕ) : coeff (2*n) (f*f) = coeff n f := by
  have hm : (n, n) ∈ Finset.HasAntidiagonal.antidiagonal (2*n) := by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hm]
  have : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2*n)).erase (n, n), coeff p.1 f * coeff p.2 f = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (coeff p.2 f)]
      exact add_self2 _
    · intro p hp _ h
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have := congrArg Prod.fst h
      simp at this
      apply hp.1
      ext <;> simp <;> omega
    · intro p hp
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      refine ⟨?_, ?_⟩
      · intro h; apply hp.1
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp at h1 h2
        ext <;> simp <;> omega
      · simp; omega
    · intro p _
      exact Prod.swap_swap p
  rw [this, add_zero]
  exact mul_self2 _

noncomputable def A : PowerSeries (ZMod 2) := mk fun n => (aS n : ZMod 2)
noncomputable def I : PowerSeries (ZMod 2) := mk fun n => (iS n : ZMod 2)
noncomputable def Q : PowerSeries (ZMod 2) := mk fun n => (qS n : ZMod 2)

lemma hAI : A * I = 1 := by
  ext n
  cases n with
  | zero =>
    have h0 : aS 0 = 1 := rfl
    have h1 : iS 0 = 1 := rfl
    simp [coeff_mul, A, I, h0, h1]
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    have h0 : aS 0 = 1 := rfl
    simp only [A, I, coeff_mk, coeff_one, Nat.sub_zero, Nat.add_sub_add_right,
      if_neg (Nat.succ_ne_zero n), h0]
    rw [i_succ]
    push_cast
    ring

lemma hQ : Q = I * I := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Q, I, coeff_mk]
  rw [q_eq]
  push_cast
  rfl

lemma cast_abs2 (x : ℤ) : ((|x| : ℤ) : ZMod 2) = (x : ZMod 2) := by
  rcases abs_choice x with h | h <;> rw [h]
  push_cast
  exact ZMod.neg_eq_self_mod_two _

lemma hA : A = 1 + X * (A * Q) := by
  ext n
  cases n with
  | zero =>
    simp [A]
    rfl
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [A, Q, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
    rw [a_succ]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [p_eq, cast_abs2]

lemma hAA : A * A = A + X := by
  have h1 := hA
  have h2 := hQ
  have h3 := hAI
  linear_combination A * h1 + (X * A * A) * h2 + X * (A * I + 1) * h3

lemma c_rec (n : ℕ) : coeff (2*n+1) A = (if n = 0 then 1 else 0) ∧
    (0 < n → coeff (2*n) A = coeff n A) := by
  have e := fun k => congrArg (coeff k) hAA
  refine ⟨?_, ?_⟩
  · have := e (2*n+1)
    rw [frob_odd, map_add, coeff_X] at this
    split_ifs at this ⊢ <;>
      first | omega | linear_combination -this - add_self2 1 | linear_combination -this
  · intro hn
    have := e (2*n)
    rw [frob_even, map_add, coeff_X, if_neg (by omega), add_zero] at this
    exact this.symm

lemma c_main (n : ℕ) (hn : 0 < n) : coeff n A = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hm : 0 < m := by omega
      rw [(c_rec m).2 hm, ih m (by omega) hm]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k+1, by rw [pow_succ]; ring⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => rw [pow_zero] at hk; omega
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · rw [(c_rec m).1]
      by_cases h : m = 0
      · subst h; simp only [if_true, true_iff]; exact ⟨0, rfl⟩
      · rw [if_neg h]
        simp only [zero_ne_one, false_iff]
        rintro ⟨k, hk⟩
        cases k with
        | zero => rw [pow_zero] at hk; omega
        | succ k => rw [pow_succ] at hk; omega

lemma cast_one_iff (x : ℤ) : (x : ZMod 2) = 1 ↔ x % 2 = 1 := by
  have e : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := (ZMod.intCast_mod x 2).symm
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [e, h] <;> simp

end A380710Sol

theorem solution : type_of% @_root_.OeisA380710.a_odd_iff := by
  intro n hn
  have h := A380710Sol.c_main n hn
  simp only [A380710Sol.A, PowerSeries.coeff_mk, A380710Sol.cast_one_iff] at h
  exact h
