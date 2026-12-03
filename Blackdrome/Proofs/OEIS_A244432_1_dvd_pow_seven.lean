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
import Blackdrome.Statements.OEIS_A244432_1

namespace OeisA244432Sol
open OeisA244432

lemma egfList_length (N : ℕ) : (egfList g N).length = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [egfList, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    rw [← egfList, ih]

lemma egfList_succ (N : ℕ) : egfList g (N + 1) = egfList g N ++
    [∑ k ∈ Finset.range (N + 1), N.choose k * g (k + 1) * (egfList g N)[N - k]!] := by
  rw [egfList, List.range_succ, List.foldl_append]
  rfl

lemma egfList_get (N i : ℕ) (hi : i ≤ N) : (egfList g N)[i]! = a i := by
  induction N with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ N ih =>
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · rw [egfList_succ, getElem!_pos, List.getElem_append_left, ← getElem!_pos, ih (by omega)]
      all_goals simp [egfList_length]; omega
    · obtain rfl : i = N + 1 := by omega
      rfl

lemma a_succ (n : ℕ) : a (n + 1) =
    ∑ k ∈ Finset.range (n + 1), n.descFactorial k * pell (k + 1) * a (n - k) := by
  conv_lhs => rw [a, egfList_succ]
  rw [getElem!_pos, List.getElem_append_right]
  · simp only [egfList_length, Nat.sub_self, List.getElem_cons_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [egfList_get _ _ (by omega), g, Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  · simp [egfList_length]
  · simp [egfList_length]

lemma a_rec (n : ℕ) : a (n + 2) = (2 * n + 3) * a (n + 1) + (n + 1) * n * a n := by
  have h1 := a_succ (n + 1)
  rw [Finset.sum_range_succ'] at h1
  simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, pell] at h1
  have h2 : ∀ k ∈ Finset.range (n + 1),
      (n + 1) * n.descFactorial k * (2 * pell (k + 1) + pell k) * a (n + 1 - (k + 1)) =
      (n + 1) * (2 * (n.descFactorial k * pell (k + 1) * a (n - k)) +
        n.descFactorial k * pell k * a (n - k)) := by
    intro k _
    rw [show n + 1 - (k + 1) = n - k by omega]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← a_succ] at h1
  have h3 : ∑ k ∈ Finset.range (n + 1), n.descFactorial k * pell k * a (n - k) = n * a n := by
    cases n with
    | zero => simp [pell]
    | succ n =>
      rw [Finset.sum_range_succ', a_succ, Finset.mul_sum]
      simp only [pell, mul_zero, zero_mul, add_zero, Nat.succ_descFactorial_succ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
      ring
  rw [h3] at h1
  rw [h1]
  ring

lemma step (k : ℕ) (h : ∀ j, 7 ^ k ∣ a (7 * k + j)) : ∀ j, 7 ^ (k + 1) ∣ a (7 * (k + 1) + j) := by
  choose b hb using h
  have hr : ∀ j, ((b (j + 2) : ℕ) : ZMod 7) =
      (2 * j + 3) * (b (j + 1) : ZMod 7) + (j + 1) * j * (b j : ZMod 7) := by
    intro j
    have e := a_rec (7 * k + j)
    rw [show 7 * k + j + 2 = 7 * k + (j + 2) by ring, show 7 * k + j + 1 = 7 * k + (j + 1) by ring,
      hb, hb, hb] at e
    have e' : b (j + 2) = (2 * (7 * k + j) + 3) * b (j + 1) + (7 * k + j + 1) * (7 * k + j) * b j := by
      have hp : 0 < 7 ^ k := by positivity
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [e]; ring
    rw [e']
    push_cast
    have : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
    push_cast at this
    rw [this]
    ring
  have h7 : ((b 7 : ℕ) : ZMod 7) = 0 ∧ ((b 8 : ℕ) : ZMod 7) = 0 := by
    have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3
    have r4 := hr 4; have r5 := hr 5; have r6 := hr 6
    norm_num at r0 r1 r2 r3 r4 r5 r6
    simp only [r6, r5, r4, r3, r2, r1, r0]
    generalize (b 1 : ZMod 7) = y
    revert y
    decide
  have d7 : 7 ^ (k + 1) ∣ a (7 * (k + 1)) := by
    rw [show 7 * (k + 1) = 7 * k + 7 by ring, hb, pow_succ]
    exact Nat.mul_dvd_mul_left _ ((CharP.cast_eq_zero_iff (ZMod 7) 7 _).mp h7.1)
  have d8 : 7 ^ (k + 1) ∣ a (7 * (k + 1) + 1) := by
    rw [show 7 * (k + 1) + 1 = 7 * k + 8 by ring, hb, pow_succ]
    exact Nat.mul_dvd_mul_left _ ((CharP.cast_eq_zero_iff (ZMod 7) 7 _).mp h7.2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simpa using d7
    | 1, _ => exact d8
    | j + 2, ih =>
      rw [show 7 * (k + 1) + (j + 2) = 7 * (k + 1) + j + 2 by ring, a_rec]
      exact dvd_add (dvd_mul_of_dvd_right (ih (j + 1) (by omega)) _)
        (dvd_mul_of_dvd_right (ih j (by omega)) _)

lemma main (k : ℕ) : ∀ j, 7 ^ k ∣ a (7 * k + j) := by
  induction k with
  | zero => simp
  | succ k ih => exact step k ih

end OeisA244432Sol

theorem solution : type_of% @_root_.OeisA244432.dvd_pow_seven := by
  intro k n _ hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact OeisA244432Sol.main k j
