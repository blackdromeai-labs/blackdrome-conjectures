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
# Conjectures associated with A380711

G.f. A(x) satisfies A(x) = 1 + x*A(x)*abs( 1/A(x)^3 ).

*References:*
- [A380711](https://oeis.org/A380711)
-/

@[expose] public section

namespace OeisA380711

/-- Coefficient `n` of the product of two power series given by coefficient lists. -/
def cv (x y : List ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), x.getD i 0 * y.getD (n - i) 0

/-- State `(A, 1/A, (1/A)², (1/A)³, Q = |1/A³|)` as coefficient lists. -/
def step (s : List ℤ × List ℤ × List ℤ × List ℤ × List ℤ) : List ℤ × List ℤ × List ℤ × List ℤ × List ℤ :=
  let A := s.1
  let inv := s.2.1
  let I2 := s.2.2.1
  let I3 := s.2.2.2.1
  let Q := s.2.2.2.2
  let n := A.length
  let A' := A ++ [cv A Q (n - 1)]
  let invn : ℤ := -∑ i ∈ Finset.range n, A'.getD (i + 1) 0 * inv.getD (n - 1 - i) 0
  let inv' := inv ++ [invn]
  let I2' := I2 ++ [cv inv' inv' n]
  let I3' := I3 ++ [cv I2' inv' n]
  (A', inv', I2', I3', Q ++ [|I3'.getD n 0|])

/-- A380711: `A(x) = 1 + x * A(x) * |1/A(x)^3|` (offset 0), where `|F|` denotes the series of absolute
values of the coefficients of `F`. -/
def a (n : ℕ) : ℤ := ((step^[n]) ([1], [1], [1], [1], [1])).1.getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 32 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 147 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 460 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1436 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 5662 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 17287 := by decide +kernel

/-- Conjecture (A380711 %C line): for `n > 0`, `a(n)` is odd iff `n = 2*f + 1` for a fibbinary number `f`
(`f &&& (f >>> 1) = 0`, A003714); equivalently `a(n) ≡ binomial(3n-1, n)/(3n-1) (mod 2)`.
Checked exactly for `n ≤ 1200` (binomial form). -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) :
    a n % 2 = 1 ↔ ∃ f : ℕ, (f &&& (f >>> 1)) = 0 ∧ n = 2 * f + 1 := by
  sorry

end OeisA380711
