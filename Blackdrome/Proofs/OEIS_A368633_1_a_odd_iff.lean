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
import Blackdrome.Statements.OEIS_A368633_1

namespace OeisA368633Sol
open OeisA368633

def init : List ℤ × List ℤ × List ℤ × List ℤ := ([1], [1], [1], [1])

def S (k : ℕ) := (step^[k]) init

lemma step_fst (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).1 = s.1 ++ [(if (s.1.length - 1) % 2 = 0 then 1 else 3) *
      s.2.1.getD (s.1.length - 1) 0] := rfl

lemma step_snd (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).2.1 = s.2.1 ++ [∑ i ∈ Finset.range (s.1.length + 1),
      (step s).1.getD i 0 * (step s).1.getD (s.1.length - i) 0] := rfl

lemma S_succ (k : ℕ) : S (k+1) = step (S k) := by
  unfold S; rw [Function.iterate_succ_apply']

lemma len (k : ℕ) : (S k).1.length = k + 1 ∧ (S k).2.1.length = k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [S_succ, step_fst, step_snd]
    simp [ih.1, ih.2]

lemma stableA (k j i : ℕ) (hi : i ≤ k) : (S (k + j)).1.getD i 0 = (S k).1.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, S_succ, step_fst, List.getD_append _ _ _ _ (by rw [(len _).1]; omega), ih]

lemma stableP (k j i : ℕ) (hi : i ≤ k) : (S (k + j)).2.1.getD i 0 = (S k).2.1.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, S_succ, step_snd, List.getD_append _ _ _ _ (by rw [(len _).2]; omega), ih]

lemma a_eq (k i : ℕ) (hi : i ≤ k) : (S k).1.getD i 0 = a i := by
  have := stableA i (k - i) i le_rfl
  rw [Nat.add_sub_cancel' hi] at this
  rw [this]; rfl

def p (n : ℕ) : ℤ := (S n).2.1.getD n 0

lemma p_eq (k i : ℕ) (hi : i ≤ k) : (S k).2.1.getD i 0 = p i := by
  have := stableP i (k - i) i le_rfl
  rw [Nat.add_sub_cancel' hi] at this
  rw [this]; rfl

def c (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 3

lemma a_succ (n : ℕ) : a (n+1) = c n * p n := by
  rw [← a_eq (n+1) (n+1) le_rfl, S_succ, step_fst, (len n).1]
  rw [List.getD_append_right _ _ _ _ (by rw [(len n).1])]
  rw [(len n).1, Nat.sub_self, List.getD_cons_zero, Nat.add_sub_cancel, p_eq n n le_rfl]
  rfl

lemma p_formula (n : ℕ) : p n = ∑ i ∈ Finset.range (n + 1), a i * a (n - i) := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    unfold p
    rw [S_succ, step_snd, (len n).1, List.getD_append_right _ _ _ _ (by rw [(len n).2])]
    simp only [(len n).2, Nat.sub_self, List.getD_cons_zero]
    rw [← S_succ]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [a_eq _ _ (by omega), a_eq _ _ (by omega)]

def f (n : ℕ) : ZMod 2 := (a n : ZMod 2)

lemma conv_odd (g : ℕ → ZMod 2) (n : ℕ) (hn : n % 2 = 1) :
    ∑ i ∈ Finset.range (n + 1), g i * g (n - i) = 0 := by
  refine Finset.sum_involution (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.sub_sub_self (by omega), mul_comm, CharTwo.add_self_eq_zero]
  · intro i hi _
    rw [Finset.mem_range] at hi
    omega
  · intro i hi
    rw [Finset.mem_range] at hi ⊢; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega

lemma conv_even (g : ℕ → ZMod 2) (n : ℕ) (hn : n % 2 = 0) :
    ∑ i ∈ Finset.range (n + 1), g i * g (n - i) = g (n / 2) := by
  have hm : n / 2 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ hm]
  have h2 : n - n / 2 = n / 2 := by omega
  rw [h2]
  have : ∑ i ∈ (Finset.range (n + 1)).erase (n / 2), g i * g (n - i) = 0 := by
    refine Finset.sum_involution (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi
      rw [Nat.sub_sub_self (by omega), mul_comm, CharTwo.add_self_eq_zero]
    · intro i hi _
      rw [Finset.mem_erase, Finset.mem_range] at hi
      omega
    · intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi ⊢; omega
    · intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi
      omega
  rw [this, add_zero]
  have hx : ∀ x : ZMod 2, x * x = x := by decide
  exact hx _

lemma f_succ (n : ℕ) : f (n+1) = ∑ i ∈ Finset.range (n + 1), f i * f (n - i) := by
  unfold f
  rw [a_succ, p_formula]
  have hc : ((c n : ℤ) : ZMod 2) = 1 := by
    unfold c; split_ifs
    · simp
    · decide
  push_cast
  rw [hc, one_mul]

lemma f_zero : f 0 = 1 := by
  unfold f; rw [show a 0 = 1 by decide +kernel]; simp

lemma main (n : ℕ) : f n = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [f_zero]; exact ⟨0, rfl⟩
    | succ n =>
      rw [f_succ]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [conv_even f n h, ih (n / 2) (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
      · rw [conv_odd f n h]
        constructor
        · intro h'; exact absurd h' (by decide)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k => rw [pow_succ] at hk; omega

lemma f_iff (n : ℕ) : f n = 1 ↔ a n % 2 = 1 := by
  unfold f
  rcases Int.emod_two_eq_zero_or_one (a n) with h | h
  · have : ((a n : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    rw [this, h]; decide
  · have : ((a n - 1 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    push_cast at this
    rw [sub_eq_zero.mp this, h]; simp

end OeisA368633Sol

theorem solution : type_of% @_root_.OeisA368633.a_odd_iff := by
  intro n
  rw [← OeisA368633Sol.f_iff, OeisA368633Sol.main]
