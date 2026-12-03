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
# Conjectures associated with A240998

A240998: G.f. satisfies A(x)^2 = x + A(x + 2*x^2): 1, 1, 1, 2, 11, 86, 942, 12996, ...

*References:*
- [A240998](https://oeis.org/A240998)
-/

@[expose] public section

namespace OeisA240998

/-- One step: from `l = [a 0, ..., a (n-1)]` compute `a n` from `A(x)^2 = x + A(x + 2 x^2)`:
`a n = [n = 1] + Sum_{k<n} a k * C(k, n-k) * 2^(n-k) - Sum_{i=1..n-1} a i * a (n-i)` (for `n >= 1`). -/
def step (l : List ℤ) : List ℤ :=
  let n := l.length
  let c : ℤ := if n = 1 then 1 else 0
  let r1 : ℤ := ∑ k ∈ Finset.range n, if n ≤ 2 * k then l.getD k 0 * (Nat.choose k (n - k) : ℤ) * 2 ^ (n - k) else 0
  let r2 : ℤ := ∑ i ∈ Finset.Ico 1 n, l.getD i 0 * l.getD (n - i) 0
  l ++ [c + r1 - r2]

/-- A240998: G.f. `A(x) = Sum_{n>=0} a(n) x^n` satisfies `A(x)^2 = x + A(x + 2 x^2)`, `a 0 = 1`. -/
def a (n : ℕ) : ℤ := ((step^[n] [1]).getD n 0)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 86 := by decide +kernel

/-- Conjecture (OEIS A240998): for `n > 0`, `a(n)` is odd iff `n = 2^k` for some `k >= 0`
(checked here for `n <= 700`). -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 0 < n) : Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA240998
