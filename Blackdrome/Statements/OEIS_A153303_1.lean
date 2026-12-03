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
# Conjectures associated with A153303

G.f.: cm4(x)^4 = Sum_{n>=0} a(n)*x^(4n)/(4n)!, where cm4(x) is defined by A153300.

*References:*
- [A153303](https://oeis.org/A153303)
-/

@[expose] public section

namespace OeisA153303

/-- Truncated product of coefficient lists over `ℚ`, keeping degrees `0..D`. -/
def mulQ (D : ℕ) (p q : List ℚ) : List ℚ :=
  (List.range (D + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- Formal integral (constant term `0`) of a truncated series, degrees `0..D`. -/
def integQ (D : ℕ) (p : List ℚ) : List ℚ :=
  (List.range (D + 1)).map fun k => if k = 0 then 0 else p.getD (k - 1) 0 / (k : ℚ)

/-- One step of the fixed-point iteration `A ↦ 1 + ∫ (∫ A^3)^3` (degrees `0..D`). -/
def stepQ (D : ℕ) (A : List ℚ) : List ℚ :=
  let I := integQ D (mulQ D (mulQ D A A) A)
  (integQ D (mulQ D (mulQ D I I) I)).modify 0 (· + 1)

/-- A153303: `a(n) = (4n)! [x^(4n)] A(x)^4` where `A(x) = 1 + ∫ (∫ A(x)^3)^3`, i.e. `A = cm4(x)`
(A153300), so that `cm4(x)^4 = ∑ a(n) x^(4n)/(4n)!`. Exact rational arithmetic; the iteration is run `4n + 1` times,
which is enough to fix all coefficients up to degree `4n`. -/
def a (n : ℕ) : ℚ :=
  let D := 4 * n
  let A := ((stepQ D)^[D + 1]) (List.replicate (D + 1) 0)
  (Nat.factorial D : ℚ) * (mulQ D (mulQ D A A) (mulQ D A A)).getD D 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 24192 := by decide +kernel

/-- Conjecture (A153303 %F line, Paul D. Hanna): `a(n) / 2^(4n-1)` is an odd integer for `n > 0`.
Checked exactly for `n ≤ 22`. -/
@[category research solved, AMS 11]
theorem a_div_pow_odd (n : ℕ) (hn : 0 < n) : ∃ m : ℤ, Odd m ∧ a n = 2 ^ (4 * n - 1) * m := by
  sorry

end OeisA153303
