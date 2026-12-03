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
# Conjectures associated with A380708

G.f. A(x) satisfies A(x) = 1 + x*abs( 1/A(x) )^2.

*References:*
- [A380708](https://oeis.org/A380708)
-/

@[expose] public section

namespace OeisA380708

/-- Coefficient `n` of the product of two power series given by coefficient lists. -/
def cv (x y : List ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), x.getD i 0 * y.getD (n - i) 0

/-- State `(A, 1/A, |1/A|, |1/A|², |1/A|³)` as coefficient lists. One step appends the next coefficient. -/
def step (s : List ℤ × List ℤ × List ℤ × List ℤ × List ℤ) : List ℤ × List ℤ × List ℤ × List ℤ × List ℤ :=
  let A := s.1
  let inv := s.2.1
  let P := s.2.2.1
  let P2 := s.2.2.2.1
  let P3 := s.2.2.2.2
  let n := A.length
  let A' := A ++ [P2.getD (n - 1) 0]
  let invn : ℤ := -∑ i ∈ Finset.range n, A'.getD (i + 1) 0 * inv.getD (n - 1 - i) 0
  let inv' := inv ++ [invn]
  let P' := P ++ [|invn|]
  let P2' := P2 ++ [cv P' P' n]
  let P3' := P3 ++ [cv P2' P' n]
  (A', inv', P', P2', P3')

/-- A380708: `A(x) = 1 + x * |1/A(x)|^2`, where `|F|` denotes the series of absolute values of the coefficients of `F`. (offset 0). -/
def a (n : ℕ) : ℤ := ((step^[n]) ([1], [1], [1], [1], [1])).1.getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 32 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 26 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 119 := by decide +kernel

/-- Conjecture (A380708 %C line): for `n > 0`, `a(n)` is odd iff `n = 2*f + 1` where `f` is a fibbinary
number (`f` has no two adjacent `1` bits in binary, i.e. `f &&& (f >>> 1) = 0`; A003714).
Checked exactly for `n ≤ 1500`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) :
    a n % 2 = 1 ↔ ∃ f : ℕ, (f &&& (f >>> 1)) = 0 ∧ n = 2 * f + 1 := by
  sorry

end OeisA380708
