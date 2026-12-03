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
# Conjectures associated with A158119

Unsigned bisection of A157308 and A157310: 1, 1, 3, 38, 947, 37394, ...

*References:*
- [A158119](https://oeis.org/A158119)
-/

@[expose] public section

namespace OeisA158119

/-- Truncated power series over `ℤ` as lists of length `N`. Product, truncated at length `N`. -/
def smul (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range N).map fun n => ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0

/-- Inverse of a truncated series with constant term `1`. -/
def sinv (N : ℕ) (a : List ℤ) : List ℤ :=
  (List.range N).foldl (fun r n =>
    r ++ [if n = 0 then 1 else -∑ k ∈ Finset.range n, a.getD (k + 1) 0 * r.getD (n - 1 - k) 0]) []

/-- `x * s`, truncated at length `N`. -/
def sshift (N : ℕ) (s : List ℤ) : List ℤ := ((0 : ℤ) :: s).take N

/-- One step of the continued fraction `A = 1 + x/(A - 2²x/(A - 3²x/(A - ...)))`, depth `N`. -/
def step (N : ℕ) (A : List ℤ) : List ℤ :=
  let cf := (List.range (N - 1)).foldl (fun cf j =>
    let k := N - j
    let sh := sshift N (sinv N cf)
    (List.range N).map fun i => A.getD i 0 - (k * k : ℤ) * sh.getD i 0) A
  let sh := sshift N (sinv N cf)
  (List.range N).map fun i => (if i = 0 then 1 else sh.getD i 0)

/-- Coefficients (length `N`) of the g.f. `A(x)` with `1 = A(x) - x/(A(x) - 2^2*x/(A(x) - 3^2*x/(...)))`. -/
def series (N : ℕ) : List ℤ := (List.range N).foldl (fun A _ => step N A) ((1 : ℤ) :: List.replicate (N - 1) 0)

/-- A158119: `a(n) = [x^n] A(x)` (g.f. defined by the continued fraction above; `a 0 = 1`). -/
def a (n : ℕ) : ℤ := (series (n + 1)).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 38 := by decide +kernel
@[category test, AMS 11]
theorem a_4 : a 4 = 947 := by decide +kernel

/-- Conjecture (Paul D. Hanna, Mar 16 2009), A158119: `a(m)` is odd iff `m` is a power of 2 or `m = 0`.
(Checked by us for `m < 150`.) -/
@[category research solved, AMS 11]
theorem a158119_odd_iff (m : ℕ) : a m % 2 = 1 ↔ (m = 0 ∨ ∃ k, m = 2 ^ k) := by
  sorry

end OeisA158119
