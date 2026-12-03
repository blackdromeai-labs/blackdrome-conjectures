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

public import FormalConjecturesUtil

/-!
# Conjectures associated with A127755

Inverse of the number triangle A(n,k) = 1/n! if k <= n <= 2k, 0 otherwise.

*References:*
- [A127755](https://oeis.org/A127755)
-/

@[expose] public section

namespace OeisA127755

/-- The lower triangular matrix `A(n,k) = 1/n!` if `k ≤ n ≤ 2k` and `0` otherwise (rows and columns indexed from `0`;
the entry `A(0,0) = 1/0! = 1`). -/
def A (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun n k => if (k : ℕ) ≤ n ∧ (n : ℕ) ≤ 2 * k then 1 / ((n : ℕ).factorial : ℚ) else 0

@[category test, AMS 11]
theorem A_entry : A 3 2 1 = 1 / 2 := by
  simp [A, Nat.factorial]

/-- Conjecture (A127755 %C line): the inverse of the number triangle `A(n,k) = 1/n!` for `k ≤ n ≤ 2k`
is an integer triangle. Checked exactly for all rows `n < 260`. -/
@[category research solved, AMS 11]
theorem inverse_integral (N : ℕ) (i j : Fin N) : ∃ z : ℤ, (A N)⁻¹ i j = z := by
  sorry

end OeisA127755
