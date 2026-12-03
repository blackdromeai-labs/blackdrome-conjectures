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
module

public import Blackdrome.Statements.OEIS_A368629_1
import Blackdrome.Statements.OEIS_A368629_1

open OeisA368629

namespace BdrSol

def c2 (f : ℕ → ℤ) (m : ℕ) : ℤ := ∑ i ∈ Finset.range (m + 1), f i * f (m - i)

def L (f : ℕ → ℤ) (n : ℕ) : List ℤ := (List.range n).map f

lemma L_succ (f : ℕ → ℤ) (n : ℕ) : L f (n + 1) = L f n ++ [f n] := by
  simp [L, List.range_succ]

lemma L_len (f : ℕ → ℤ) (n : ℕ) : (L f n).length = n := by simp [L]

lemma L_getD (f : ℕ → ℤ) (n i : ℕ) (h : i < n) : (L f n).getD i 0 = f i := by
  simp [L, List.getD_eq_getElem?_getD, h]

abbrev S (n : ℕ) := (step^[n]) ([1], [1], [1], [1])

lemma S_succ (n : ℕ) : S (n + 1) = step (S n) := by
  simp [S, Function.iterate_succ_apply']

lemma step_fst (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    ∃ v, (step s).1 = s.1 ++ [v] := ⟨_, rfl⟩

lemma S_len (n : ℕ) : (S n).1.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v, hv⟩ := step_fst (S n)
    rw [S_succ, hv]; simp [ih]

lemma a_def (n : ℕ) : a n = (S n).1.getD n 0 := rfl

lemma conv_eq (l1 l2 : List ℤ) (f g : ℕ → ℤ) (n : ℕ)
    (h1 : l1 = L f (n + 1)) (h2 : l2 = L g (n + 1)) :
    ∑ i ∈ Finset.range (n + 1), l1.getD i 0 * l2.getD (n - i) 0
      = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  rw [h1, h2, L_getD _ _ _ hi', L_getD _ _ _ (by omega)]

lemma inv (n : ℕ) : (S n).1 = L a (n + 1) ∧ (S n).2.1 = L (c2 a) (n + 1) ∧
    (S n).2.2.2 = L (c2 (c2 a)) (n + 1) ∧
    a (n + 1) = (if n % 2 = 0 then c2 a n else c2 (c2 a) n) := by
  have key : ∀ n, (S n).1 = L a (n + 1) → (S n).2.1 = L (c2 a) (n + 1) →
      (S n).2.2.2 = L (c2 (c2 a)) (n + 1) →
      a (n + 1) = (if n % 2 = 0 then c2 a n else c2 (c2 a) n) := by
    intro n h1 h2 h4
    have hl := S_len n
    have : (S (n+1)).1 = (S n).1 ++ [if n % 2 = 0 then c2 a n else c2 (c2 a) n] := by
      rw [S_succ]
      simp only [step, hl, Nat.add_sub_cancel]
      rw [h2, h4, L_getD _ _ _ (Nat.lt_succ_self n), L_getD _ _ _ (Nat.lt_succ_self n)]
    rw [a_def, this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hl]
  suffices h : (S n).1 = L a (n + 1) ∧ (S n).2.1 = L (c2 a) (n + 1) ∧
      (S n).2.2.2 = L (c2 (c2 a)) (n + 1) from
    ⟨h.1, h.2.1, h.2.2, key n h.1 h.2.1 h.2.2⟩
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  | succ n ih =>
    obtain ⟨h1, h2, h4⟩ := ih
    have hv := key n h1 h2 h4
    have hl := S_len n
    have hA : (S n).1 ++ [if n % 2 = 0 then (S n).2.1.getD n 0 else (S n).2.2.2.getD n 0]
        = L a (n + 1 + 1) := by
      rw [L_succ a (n+1), hv, h1, h2, h4, L_getD _ _ _ (Nat.lt_succ_self n),
        L_getD _ _ _ (Nat.lt_succ_self n)]
    have hP2 : (S (n+1)).2.1 = L (c2 a) (n + 1 + 1) := by
      rw [S_succ]
      simp only [step, hl, Nat.add_sub_cancel]
      rw [L_succ (c2 a) (n+1), h2]
      congr 2
      rw [← h2]
      exact conv_eq _ _ a a (n+1) hA hA
    refine ⟨?_, hP2, ?_⟩
    · rw [S_succ]
      simp only [step, hl, Nat.add_sub_cancel]
      exact hA
    · have e : (S (n+1)).2.2.2 = (S n).2.2.2 ++
          [∑ i ∈ Finset.range (n + 1 + 1),
            (S (n+1)).2.1.getD i 0 * (S (n+1)).2.1.getD (n + 1 - i) 0] := by
        rw [S_succ]
        simp only [step, hl, Nat.add_sub_cancel]
      rw [e, L_succ (c2 (c2 a)) (n+1), h4]
      congr 2
      exact conv_eq _ _ (c2 a) (c2 a) (n+1) hP2 hP2

lemma two0 (x : ZMod 2) : x + x = 0 := by revert x; decide

lemma sq2 (x : ZMod 2) : x * x = x := by revert x; decide

lemma c2_odd (f : ℕ → ℤ) (j : ℕ) : ((c2 f (2*j+1) : ℤ) : ZMod 2) = 0 := by
  unfold c2
  push_cast
  rw [show 2*j+1+1 = (j+1) + (j+1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun x => (f (j+1+x) : ZMod 2) * (f (2*j+1 - (j+1+x)) : ZMod 2)) (j+1)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.1 hi
  rw [show j+1+(j+1-1-i) = 2*j+1-i by omega, show 2*j+1-(2*j+1-i) = i by omega,
    mul_comm (f (2*j+1-i) : ZMod 2)]
  exact two0 _

lemma c2_even (f : ℕ → ℤ) (j : ℕ) : ((c2 f (2*j) : ℤ) : ZMod 2) = (f j : ZMod 2) := by
  unfold c2
  push_cast
  rw [show 2*j+1 = (j+1) + j by omega, Finset.sum_range_add, Finset.sum_range_succ,
    ← Finset.sum_range_reflect (fun x => (f (j+1+x) : ZMod 2) * (f (2*j - (j+1+x)) : ZMod 2)) j]
  rw [add_right_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, zero_add,
    show 2*j - j = j by omega, sq2]
  intro i hi
  have := Finset.mem_range.1 hi
  rw [show j+1+(j-1-i) = 2*j-i by omega, show 2*j-(2*j-i) = i by omega,
    mul_comm (f (2*j-i) : ZMod 2)]
  exact two0 _

lemma rec_odd (j : ℕ) : (a (2*j+1) : ZMod 2) = (a j : ZMod 2) := by
  rw [(inv (2*j)).2.2.2, if_pos (by omega), c2_even]

lemma rec_even (j : ℕ) : (a (2*j+2) : ZMod 2) = 0 := by
  rw [show 2*j+2 = (2*j+1)+1 by omega, (inv (2*j+1)).2.2.2, if_neg (by omega), c2_odd]

lemma main (n : ℕ) : (a n : ZMod 2) = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · cases j with
      | zero =>
        constructor
        · intro _; exact ⟨0, rfl⟩
        · intro _
          have : a 0 = 1 := by decide +kernel
          simp [this]
      | succ j =>
        rw [show 2*(j+1) = 2*j+2 by omega, rec_even]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k => rw [pow_succ] at hk; omega
    · rw [rec_odd, ih j (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k+1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩

end BdrSol

public theorem solution : type_of% @_root_.OeisA368629.a_odd_iff := by
  intro n
  rw [← BdrSol.main n]
  have h : ∀ z : ℤ, z % 2 = 1 ↔ (z : ZMod 2) = 1 := by
    intro z
    have := ZMod.intCast_eq_intCast_iff' z 1 2
    simpa using this.symm
  exact h (a n)
