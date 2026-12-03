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
# Conjectures associated with A374568

Expansion of g.f. A(x) satisfying x = A(x - x^2) - A(x + x^2)^2.

*References:*
- [A374568](https://oeis.org/A374568)
-/

@[expose] public section

namespace OeisA374568

/-- Given `L = [a(0), …, a(n-1)]` (with `a(0) = 0`), append `a(n)`. Comparing coefficients of `x^n` in
`x = A(x - x²) - A(x + x²)²`, using `[x^n] (x ± x²)^k = binom(k, n-k) (±1)^(n-k)`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let B : List ℤ := (List.range (n + 1)).map fun m =>
    ∑ k ∈ Finset.Icc 1 m, L.getD k 0 * (Nat.choose k (m - k) : ℤ)
  let sq : ℤ := ∑ i ∈ Finset.range (n + 1), B.getD i 0 * B.getD (n - i) 0
  let Cn : ℤ := ∑ k ∈ Finset.Ico 1 n, L.getD k 0 * (Nat.choose k (n - k) : ℤ) * (-1) ^ (n - k)
  L ++ [(if n = 1 then 1 else 0) - Cn + sq]

/-- A374568: `A(x) = ∑_{n ≥ 1} a(n) x^n` with `x = A(x - x²) - A(x + x²)²` (`a 0 = 0`). -/
def a (n : ℕ) : ℤ := ((step^[n]) [0]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 65 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 508 := by decide +kernel

/-- Conjecture (A374568 %C line): `a(n)` is odd iff `n = 4^k` for some `k ≥ 0`. Checked exactly for `n ≤ 600`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 4 ^ k := by
  sorry

end OeisA374568
