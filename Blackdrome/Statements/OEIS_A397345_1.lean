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
# Conjectures associated with A397345

O.g.f. satisfies A(x) = exp( x + Sum_{n>=2} (5*n^2 - 1) * a(n)*x^n / (5*n^2) ).

*References:*
- [A397345](https://oeis.org/A397345)
-/

@[expose] public section

namespace OeisA397345

/-- Given `L = [a(0), …, a(n-1)]` (`n ≥ 2`) append `a(n) = C n a(n-1) + n ∑_{j=2}^{n-1} (C j^2 - 1)/j a(j) a(n-j)`
(from `n a(n) = ∑ k b_k a(n-k)` with `b_1 = 1`, `b_k = (C k^2 - 1) a(k) / (C k^2)`). -/
def step (L : List ℚ) : List ℚ :=
  let n := L.length
  L ++ [5 * n * L.getD (n - 1) 0 +
    n * ∑ j ∈ Finset.Icc 2 (n - 1), (((5 * j ^ 2 - 1 : ℚ)) / j) * L.getD j 0 * L.getD (n - j) 0]

/-- A397345: `A(x) = exp(x + ∑_{n ≥ 2} (5 n^2 - 1) a(n) x^n / (5 n^2))`, `A(0) = 1`, as the sequence of rationals
(they are all integers in the computed range). -/
def a (n : ℕ) : ℚ := ((step^[n - 1]) [1, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 435 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 38020 := by decide +kernel

/-- Conjecture (A397345 %C line): `a(n)` is odd iff `n + 1` is a power of 2. We state it for the numerator of `a(n)`;
all `a(n)` are integers for `n ≤ 150` (this integrality is part of the OEIS data). Checked exactly for `n ≤ 150`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : (a n).num % 2 = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  sorry

end OeisA397345
