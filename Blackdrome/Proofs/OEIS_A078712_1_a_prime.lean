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
import Blackdrome.Statements.OEIS_A078712_1

namespace OeisA078712Sol

open Matrix OeisA078712

def M (R : Type) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 0, 0, 1; 1, 0, -1]

lemma M_sq (R : Type) [CommRing R] : M R ^ 2 = !![0, 0, 1; 1, 0, -1; -1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

lemma M_cube (R : Type) [CommRing R] : M R ^ 3 = -(M R ^ 2) + 1 := by
  rw [pow_succ, M_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_three]

lemma tr_rec (R : Type) [CommRing R] (n : ℕ) :
    trace (M R ^ (n + 3)) = -trace (M R ^ (n + 2)) + trace (M R ^ n) := by
  rw [pow_add, M_cube, mul_add, mul_neg, mul_one, trace_add, trace_neg, ← pow_add]

lemma key (R : Type) [CommRing R] (n : ℕ) :
    ((tri n).1 : R) = -trace (M R ^ n) ∧ ((tri n).2.1 : R) = -trace (M R ^ (n + 1)) ∧
      ((tri n).2.2 : R) = -trace (M R ^ (n + 2)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [tri, trace]
    · simp [tri, trace, Fin.sum_univ_three, M]
    · rw [M_sq]; simp [tri, trace, Fin.sum_univ_three]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [tri]; exact h2
    · simp only [tri]; exact h3
    · simp only [tri]
      push_cast
      rw [h3, h1, show n + 1 + 2 = n + 3 by ring, tr_rec]
      ring

end OeisA078712Sol

open OeisA078712Sol in
theorem solution : type_of% @_root_.OeisA078712.a_prime := by
  intro p hp
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := (key (ZMod p) p).1
  unfold OeisA078712.a
  rw [h]
  rw [ZMod.trace_pow_card]
  have : Matrix.trace (M (ZMod p)) = -1 := by
    simp [M, Matrix.trace, Fin.sum_univ_three]
  rw [this, ZMod.pow_card]
  simp
