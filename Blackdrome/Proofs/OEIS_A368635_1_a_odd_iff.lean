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
import Blackdrome.Statements.OEIS_A368635_1

namespace OeisA368635

def st (k : ℕ) : List ℤ × List ℤ × List ℤ × List ℤ := step^[k] ([1], [1], [1], [1])

lemma st_succ (k : ℕ) : st (k + 1) = step (st k) := by
  unfold st; rw [Function.iterate_succ_apply']

lemma step_fst (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).1 = s.1 ++ [(if (s.1.length - 1) % 2 = 0 then 1 else 5) * s.2.1.getD (s.1.length - 1) 0] := rfl

lemma step_snd (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).2.1 = s.2.1 ++ [∑ i ∈ Finset.range (s.1.length + 1),
      (step s).1.getD i 0 * (step s).1.getD (s.1.length - i) 0] := rfl

lemma len (k : ℕ) : (st k).1.length = k + 1 ∧ (st k).2.1.length = k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [st_succ, step_fst, step_snd]
    simp [ih.1, ih.2]

lemma A_mono (k j i : ℕ) (hi : i ≤ k) : (st (k + j)).1.getD i 0 = (st k).1.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, st_succ, step_fst, List.getD_append _ _ _ _ (by rw [(len _).1]; omega), ih]

lemma P_mono (k j i : ℕ) (hi : i ≤ k) : (st (k + j)).2.1.getD i 0 = (st k).2.1.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, st_succ, step_snd, List.getD_append _ _ _ _ (by rw [(len _).2]; omega), ih]

lemma A_get (k i : ℕ) (hi : i ≤ k) : (st k).1.getD i 0 = a i := by
  have := A_mono i (k - i) i le_rfl
  rw [show i + (k - i) = k by omega] at this
  rw [this]; rfl

lemma P_get (j : ℕ) : (st j).2.1.getD j 0 = ∑ i ∈ Finset.range (j + 1), a i * a (j - i) := by
  cases j with
  | zero => rfl
  | succ k =>
    rw [st_succ, step_snd, List.getD_append_right _ _ _ _ (by rw [(len _).2]), (len _).1,
      (len _).2, Nat.sub_self]
    simp only [List.getD_cons_zero]
    rw [← st_succ]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [A_get _ _ (by omega), A_get _ _ (by omega)]

def c (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 5

lemma c_odd (n : ℕ) : Odd (c n) := by
  unfold c; split_ifs <;> decide

lemma a_succ (n : ℕ) : a (n + 1) = c n * ∑ i ∈ Finset.range (n + 1), a i * a (n - i) := by
  rw [← A_get (n + 1) (n + 1) le_rfl, st_succ, step_fst,
    List.getD_append_right _ _ _ _ (by rw [(len _).1]), (len _).1, Nat.sub_self]
  simp only [List.getD_cons_zero, Nat.add_sub_cancel]
  rw [P_get]; rfl

lemma sum_even (f : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), f i * f (2 * m - i)
      = 2 * ∑ i ∈ Finset.range m, f i * f (2 * m - i) + f m * f m := by
  rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ']
  have h : ∑ x ∈ Finset.range m, f (m + (x + 1)) * f (2 * m - (m + (x + 1)))
      = ∑ i ∈ Finset.range m, f i * f (2 * m - i) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show m + (m - 1 - i + 1) = 2 * m - i by omega,
      show 2 * m - (2 * m - i) = i by omega, mul_comm]
  rw [h, show 2 * m - (m + 0) = m by omega, Nat.add_zero]
  ring

lemma sum_odd (f : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1 + 1), f i * f (2 * m + 1 - i)
      = 2 * ∑ i ∈ Finset.range (m + 1), f i * f (2 * m + 1 - i) := by
  rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range (m + 1), f (m + 1 + x) * f (2 * m + 1 - (m + 1 + x))
      = ∑ i ∈ Finset.range (m + 1), f i * f (2 * m + 1 - i) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show m + 1 + (m + 1 - 1 - i) = 2 * m + 1 - i by omega,
      show 2 * m + 1 - (2 * m + 1 - i) = i by omega, mul_comm]
  rw [h]
  ring

lemma odd_a_odd (m : ℕ) : Odd (a (2 * m + 1)) ↔ Odd (a m) := by
  rw [a_succ, sum_even a m, Int.odd_mul]
  have e := even_two_mul (∑ i ∈ Finset.range m, a i * a (2 * m - i))
  constructor
  · rintro ⟨-, h⟩
    have := h.sub_even e
    rw [add_sub_cancel_left, Int.odd_mul] at this
    exact this.1
  · intro h
    exact ⟨c_odd _, e.add_odd (h.mul h)⟩

lemma even_a_even (m : ℕ) : ¬ Odd (a (2 * m + 1 + 1)) := by
  rw [a_succ, sum_odd a m, Int.odd_mul]
  simp [parity_simps]

lemma main (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
      · rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
        refine ⟨fun h => absurd h (even_a_even m), ?_⟩
        rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ] at hk; omega
    · rw [odd_a_odd, ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · exact ⟨k, by rw [pow_succ] at hk; omega⟩

end OeisA368635

theorem solution : type_of% @_root_.OeisA368635.a_odd_iff := by
  intro n
  rw [← Int.odd_iff]
  exact OeisA368635.main n
