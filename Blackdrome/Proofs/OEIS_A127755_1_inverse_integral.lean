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
import Blackdrome.Statements.OEIS_A127755_1

open Matrix

theorem solution : type_of% @_root_.OeisA127755.inverse_integral := by
  intro N i j

  let B : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun n k => if (k : ℕ) ≤ n ∧ (n : ℕ) ≤ 2 * k then 1 else 0
  have htri : B.BlockTriangular OrderDual.toDual := by
    intro a b hab
    have h : (a : ℕ) < b := hab
    simp only [B, Matrix.of_apply]
    rw [if_neg]
    omega
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_lowerTriangular B htri]
    apply Finset.prod_eq_one
    intro a _
    simp only [B, Matrix.of_apply]
    rw [if_pos]
    omega
  have hB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hdet]; exact isUnit_one)
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hBQ : B.map f * (B⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, hB, Matrix.map_one f (map_zero f) (map_one f)]
  have hA : OeisA127755.A N
      = Matrix.diagonal (fun n : Fin N => 1 / ((n : ℕ).factorial : ℚ)) * B.map f := by
    ext a b
    rw [Matrix.diagonal_mul]
    simp only [OeisA127755.A, B, Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp
  have hinv : (OeisA127755.A N)⁻¹
      = (B⁻¹).map f * Matrix.diagonal (fun n : Fin N => ((n : ℕ).factorial : ℚ)) := by
    apply Matrix.inv_eq_right_inv
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc (B.map f), hBQ, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext n
    have : ((n : ℕ).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  refine ⟨B⁻¹ i j * ((j : ℕ).factorial : ℤ), ?_⟩
  rw [hinv, Matrix.mul_diagonal]
  simp [f]
