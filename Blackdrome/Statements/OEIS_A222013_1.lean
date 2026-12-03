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
# Conjectures associated with A222013

G.f. satisfies: A(x) = Sum_{n>=0} n! * x^n * A(x)^(n*(n+1)/2) / Product_{k=1..n} (1 + k*x*A(x)^k): 1, 1, 2, 7, 32, ...

*References:*
- [A222013](https://oeis.org/A222013)
-/

@[expose] public section

namespace OeisA222013

/-- Truncated power series (length `N`) multiplication over `ℤ`. -/
def smul (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range N).map fun k => ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0

/-- Power `a^e` of a truncated series. -/
def spow (N : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => (List.range N).map fun k => if k = 0 then 1 else 0
  | e + 1 => smul N (spow N a e) a

/-- Inverse of a truncated series with constant term `1`. -/
def sinv (N : ℕ) (a : List ℤ) : List ℤ :=
  (List.range N).foldl (fun (r : List ℤ) k =>
    r ++ [if k = 0 then 1 else -(∑ j ∈ Finset.range k, a.getD (j + 1) 0 * r.getD (k - 1 - j) 0)]) []

/-- One step of the fixed-point iteration for the defining equation. -/
def step (N : ℕ) (A : List ℤ) : List ℤ :=
  (List.range N).map fun m => ∑ n ∈ Finset.range (m + 1),
    let den := (List.range n).foldl (fun (d : List ℤ) k0 =>
      let k : ℕ := k0 + 1
      smul N d ((List.range N).map fun i =>
        if i = 0 then 1 else (k : ℤ) * (spow N A k).getD (i - 1) 0)) ((List.range N).map fun i => if i = 0 then 1 else 0)
    let t := smul N (spow N A (n * (n + 1) / 2)) (sinv N den)
    (n.factorial : ℤ) * t.getD (m - n) 0

/-- Coefficients `[a 0, …, a (N-1)]` of the g.f. (the iteration stabilises after `N` steps). -/
def coeffs (N : ℕ) : List ℤ :=
  Nat.iterate (step N) N ((List.range N).map fun k => if k = 0 then 1 else 0)

/-- A222013: the coefficient of `x^n` in the g.f. `A(x)`, with `a(0) = 1`. -/
def a (n : ℕ) : ℤ := (coeffs (n + 1)).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 7 := by decide +kernel
@[category test, AMS 11]
theorem a_4 : a 4 = 32 := by decide +kernel

/-- Conjecture (Paul D. Hanna, Dec 2024), A222013: `a(n)` is odd iff `n = 2^k - 1` for some `k ≥ 0`
(checked mod 2 for `n < 70`). -/
@[category research solved, AMS 11]
theorem odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k, n + 1 = 2 ^ k := by
  sorry

end OeisA222013
