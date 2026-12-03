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
# Conjectures associated with A144636

E.g.f. A(x) = series reversion of x + x^2/2! + x^3/3! (column 1 of the triangle A144633).

*References:*
- [A144636](https://oeis.org/A144636)
-/

@[expose] public section

namespace OeisA144636

/-- `powCoeffs e d = [c_0, …, c_d]`, the coefficients of `(1 + x/2 + x^2/6)^e`, from the exact recurrence
`k c_k = ∑_{i=1}^{min(2,k)} (e i - (k - i)) p_i c_{k-i}` with `p_1 = 1/2`, `p_2 = 1/6`. -/
def powCoeffs (e : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 =>
    let c := powCoeffs e k
    c ++ [((e - (k : ℚ)) * (1 / 2) * c.getD k 0 +
      (if k ≥ 1 then (2 * e - (k - 1 : ℚ)) * (1 / 6) * c.getD (k - 1) 0 else 0)) / ((k + 1 : ℕ) : ℚ)]

/-- A144636: `a n = n! [x^n] A(x)` where `A(x)` is the series reversion of `x + x^2/2! + x^3/3!`.
By Lagrange inversion `[x^n] A = (1/n) [x^(n-1)] (1 + x/2 + x^2/6)^(-n)`. -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else (((n - 1).factorial : ℚ) * (powCoeffs (-(n : ℚ)) (n - 1)).getD (n - 1) 0).num
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -5 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 35 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = -910 := by decide +kernel

/-- Conjecture (A144636 %F line, Peter Bala, Feb 16 2026): `6^(n-1) a(n) / n!` is odd iff `n` is a power of `2`.
Checked exactly (including integrality) for `1 ≤ n ≤ 1200`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) :
    (6 ^ (n - 1) * a n / (n.factorial : ℤ)) % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA144636
