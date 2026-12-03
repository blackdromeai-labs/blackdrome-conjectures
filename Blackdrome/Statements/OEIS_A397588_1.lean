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
# Conjectures associated with A397588

G.f. A(x) satisfies A(x) = x + (x*A(x)^2)'.

*References:*
- [A397588](https://oeis.org/A397588)
-/

@[expose] public section

namespace OeisA397588

/-- State `[a(0), …, a(n-1)]` (with `a(0) = 0`); `a(n) = [n = 1] + (n+1) [x^n] A(x)²`, from
`A = x + (x A²)'`. -/
def step (L : List ℕ) : List ℕ :=
  let n := L.length
  L ++ [(if n = 1 then 1 else 0) + (n + 1) * ∑ i ∈ Finset.range (n + 1), L.getD i 0 * L.getD (n - i) 0]

/-- A397588: `A(x) = x + (x A(x)²)'`, `a(0) = 0`. (The term `a(n) · a(0)` vanishes, so the recursion only uses
earlier terms.) -/
def a (n : ℕ) : ℕ := ((step^[n]) [0]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 285 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4284 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 75978 := by decide +kernel

/-- Conjecture (A397588 %C line): for `n ≥ 1`, `a(n)` is odd iff `n` is a power of 2. Checked exactly for `n ≤ 1200`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA397588
