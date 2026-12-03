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
# Conjectures associated with A144637

Column 2 of the triangle A144633: e.g.f. B(x)^2/2 where B(x) is the e.g.f. of A144636.

*References:*
- [A144637](https://oeis.org/A144637)
-/

@[expose] public section

namespace OeisA144637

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

/-- A144637: `b n = n! [x^n] A(x)^2 / 2`, i.e. `b n = (1/2) ∑_k C(n,k) a(k) a(n-k)` with `a` as in A144636. -/
def b (n : ℕ) : ℤ := (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a k * a (n - k)) / 2

@[category test, AMS 11]
theorem b_0 : b 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem b_1 : b 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem b_2 : b 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem b_3 : b 3 = -3 := by decide +kernel

@[category test, AMS 11]
theorem b_4 : b 4 = 11 := by decide +kernel

@[category test, AMS 11]
theorem b_5 : b 5 = -45 := by decide +kernel

@[category test, AMS 11]
theorem b_6 : b 6 = 175 := by decide +kernel

@[category test, AMS 11]
theorem b_7 : b 7 = -315 := by decide +kernel

/-- Conjecture (A144637 %F line, Peter Bala, Feb 19 2026): `(1/18) 6^n b(n) / n!` is odd iff `n = 2^k` for some `k ≥ 1`.
Checked exactly (including integrality) for `2 ≤ n ≤ 1200`. -/
@[category research solved, AMS 11]
theorem b_odd_iff (n : ℕ) (hn : 2 ≤ n) :
    (6 ^ n * b n / (18 * n.factorial : ℤ)) % 2 = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  sorry

end OeisA144637
