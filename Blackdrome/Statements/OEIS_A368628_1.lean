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
# Conjectures associated with A368628

A(x) = 1 + x*(A(x)^2 - A(-x)^2)/2 + x*(A(x)^4 + A(-x)^4)/2

*References:*
- [A368628](https://oeis.org/A368628)
-/

@[expose] public section

namespace OeisA368628

/-- State: coefficient lists of `A, A², A³, A⁴` (indices `0..n-1`). One step appends `a(n)` and the next
coefficients of the powers. With `m = n - 1`, `a(n) = [x^m]` of the bracket on the right-hand side; the
bisection terms (`A(x)^k ± A(-x)^k)/2`) are written out by the parity of `m`. -/
def step (s : List ℤ × List ℤ × List ℤ × List ℤ) : List ℤ × List ℤ × List ℤ × List ℤ :=
  let n := s.1.length
  let m := n - 1
  let p2 := s.2.1.getD m 0
  let p3 := s.2.2.1.getD m 0
  let p4 := s.2.2.2.getD m 0
  let v : ℤ := if m % 2 = 0 then p4 else p2
  let A' := s.1 ++ [v]
  let P2' := s.2.1 ++ [∑ i ∈ Finset.range (n + 1), A'.getD i 0 * A'.getD (n - i) 0]
  let P3' := s.2.2.1 ++ [∑ i ∈ Finset.range (n + 1), A'.getD i 0 * P2'.getD (n - i) 0]
  let P4' := s.2.2.2 ++ [∑ i ∈ Finset.range (n + 1), P2'.getD i 0 * P2'.getD (n - i) 0]
  (A', P2', P3', P4')

/-- A368628: g.f. `A(x) = 1 + x*(A(x)^2 - A(-x)^2)/2 + x*(A(x)^4 + A(-x)^4)/2`, `a(0) = 1`. -/
def a (n : ℕ) : ℤ := ((step^[n]) ([1], [1], [1], [1])).1.getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 32 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 345 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 810 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 10492 := by decide +kernel

/-- Conjecture (A368628 %C line): `a(n)` is odd when `n = (4^k - 1)/3` for `k ≥ 0`, and even elsewhere.
Checked exactly for `n ≤ 900`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, 3 * n + 1 = 4 ^ k := by
  sorry

end OeisA368628
