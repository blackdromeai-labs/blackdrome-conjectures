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
# Conjectures associated with A373312

Expansion of g.f. A(x) satisfying A(x)^2 = A( x*A(x)/(1 - A(x))^2 ).

*References:*
- [A373312](https://oeis.org/A373312)
-/

@[expose] public section

namespace OeisA373312

/-- Multiply the truncated series `p` (degrees `0..D`) by `1 / (1 - x^s)` (`s ≥ 1`). -/
def divOne (D s : ℕ) (p : List ℤ) : List ℤ :=
  (List.range (D + 1)).map fun i => ∑ j ∈ Finset.range (i / s + 1), p.getD (i - s * j) 0

/-- `∏_{k ≥ 0} (1 - x^(2^k))^(-2n)`, truncated to degrees `0..D` (factors with `2^k > D` are trivial;
we let `k` run over `0..n-1`, which suffices for `D = n - 1`). -/
def prodInv (D n : ℕ) : List ℤ :=
  (List.range n).foldl
    (fun q k => (List.range (2 * n)).foldl (fun r _ => divOne D (2 ^ k) r) q)
    ((List.range (D + 1)).map fun i => if i = 0 then 1 else 0)

/-- A373312: `A(x) = ∑_{n ≥ 1} a(n) x^n` satisfies `A(x)^2 = A(x A(x) / (1 - A(x))^2)`; equivalently (PARI line in
the entry) `A` is the compositional inverse of `x ∏_{k ≥ 0} (1 - x^(2^k))^2`, so by Lagrange inversion
`a(n) = (1/n) [x^(n-1)] ∏_{k ≥ 0} (1 - x^(2^k))^(-2n)`. (`a(0) = 0`.) -/
def a (n : ℕ) : ℤ := (prodInv (n - 1) n).getD (n - 1) 0 / (n : ℤ)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 46 := by decide +kernel

/-- Conjecture (A373312 %C line): `a(n)` is odd iff `n = 2^k - 1` for some `k ≥ 1`. Checked exactly for `n ≤ 80`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k := by
  sorry

end OeisA373312
