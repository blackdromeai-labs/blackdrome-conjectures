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
# Conjectures associated with A386656

A386656: E.g.f.: Sum_{n>=0} (3^n*x + LambertW(x))^n / n!: 1, 4, 98, 21901, 45203076, ...

*References:*
- [A386656](https://oeis.org/A386656)
-/

@[expose] public section

namespace OeisA386656

/-- Truncated product of power series (coefficient lists), keeping degrees `0..N`. -/
def mulT (N : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range (N + 1)).map (fun k => ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0)

/-- Truncated `m`-th power of a power series. -/
def powT (N : ℕ) (a : List ℚ) : ℕ → List ℚ
  | 0 => 1 :: List.replicate N 0
  | m + 1 => mulT N (powT N a m) a

/-- Coefficients of `LambertW(x) = Sum_(k>=1) (-k)^(k-1) x^k / k!` (degrees `0..N`). -/
def lambertW (N : ℕ) : List ℚ :=
  (List.range (N + 1)).map (fun (k : ℕ) => if k = 0 then 0 else ((-(k : ℤ)) ^ (k - 1) : ℚ) / (k.factorial : ℚ))

/-- A386656: `a n = n! [x^n] Sum_(m>=0) (3^m x + LambertW(x))^m / m!` (offset 0); the sum over `m <= n` suffices since `LambertW(x) = O(x)`. -/
def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * ∑ m ∈ Finset.range (n + 1),
    (powT n ((lambertW n).zipWith (· + ·) ((List.range (n + 1)).map (fun j => if j = 1 then (3 : ℚ) ^ m else 0))) m).getD n 0
      / (m.factorial : ℚ)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 98 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 21901 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 45203076 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A386656 %C line): for `n >= 6`, `a(n) (mod 6)` equals `[4, 3, 2, 1, 0, 1]` repeating, i.e. `a(n) % 6 = [4, 3, 2, 1, 0, 1][(n - 6) % 6]`
(the terms are integers). Checked exactly for `n <= 90`. -/
@[category research solved, AMS 11]
theorem mod_six (n : ℕ) (hn : 6 ≤ n) :
    ∃ z : ℤ, a n = z ∧ z % 6 = ([4, 3, 2, 1, 0, 1] : List ℤ).getD ((n - 6) % 6) 0 := by
  sorry

end OeisA386656
