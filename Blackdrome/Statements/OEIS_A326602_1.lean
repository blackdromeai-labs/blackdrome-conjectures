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
# Conjectures associated with A326602

G.f.: Sum_{n>=0} (x^(2*n-1) + 1)^n * x^n / (1 + x^(2*n+1))^(n+1), an even function.

*References:*
- [A326602](https://oeis.org/A326602)
-/

@[expose] public section

namespace OeisA326602

/-- A326602: `a(n)` is the coefficient of `x^(2n)` in `∑_{m ≥ 0} (x^(2m-1) + 1)^m x^m / (1 + x^(2m+1))^(m+1)`
(an even function). Expanding `(1 + x^(2m-1))^m = ∑_i C(m,i) x^((2m-1)i)` and
`(1 + x^(2m+1))^{-(m+1)} = ∑_j (-1)^j C(m+j, j) x^((2m+1)j)`; only `m ≤ 2n + 1` contribute. -/
def a (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (2 * n + 2), ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (2 * n + 1),
    if (2 * m - 1) * i + (2 * m + 1) * j + m = 2 * n then
      (m.choose i : ℤ) * (-1) ^ j * ((m + j).choose j : ℤ) else 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 9 := by decide +kernel

/-- Conjecture (A326602 %F line): `a(n)` is odd iff `n` is a square. Checked exactly for `n ≤ 250`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, n = k ^ 2 := by
  sorry

end OeisA326602
