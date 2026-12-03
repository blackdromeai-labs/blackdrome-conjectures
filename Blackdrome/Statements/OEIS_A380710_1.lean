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
# Conjectures associated with A380710

G.f. A(x) satisfies A(x) = 1 + x*A(x)*abs( 1/A(x)^2 ).

*References:*
- [A380710](https://oeis.org/A380710)
-/

@[expose] public section

namespace OeisA380710

/-- State: coefficient lists of `A`, `1/A`, `1/A²` and `|1/A²|` (entrywise absolute values), indices `0..n-1`.
One step appends `a(n) = [x^(n-1)] (A · |1/A²|)` and the next coefficients of the other series. -/
def step (s : List ℤ × List ℤ × List ℤ × List ℤ) : List ℤ × List ℤ × List ℤ × List ℤ :=
  let n := s.1.length
  let an : ℤ := ∑ i ∈ Finset.range n, s.1.getD i 0 * s.2.2.2.getD (n - 1 - i) 0
  let A' := s.1 ++ [an]
  let invn : ℤ := -∑ i ∈ Finset.Icc 1 n, A'.getD i 0 * s.2.1.getD (n - i) 0
  let inv' := s.2.1 ++ [invn]
  let qn : ℤ := ∑ i ∈ Finset.range (n + 1), inv'.getD i 0 * inv'.getD (n - i) 0
  (A', inv', s.2.2.1 ++ [qn], s.2.2.2 ++ [|qn|])

/-- A380710: `A(x) = 1 + x * A(x) * |1/A(x)²|` where `|F|` takes the absolute value of every coefficient
(`a(0) = 1`). -/
def a (n : ℕ) : ℤ := ((step^[n]) ([1], [1], [1], [1])).1.getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 52 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 130 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 350 := by decide +kernel

/-- Conjecture (A380710 %C line): for `n > 0`, `a(n)` is odd iff `n` is a power of 2. Checked exactly for
`n ≤ 1500`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 0 < n) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA380710
