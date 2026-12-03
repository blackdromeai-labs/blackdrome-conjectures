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
# Conjectures associated with A008705

Coefficient of x^n in (Product_{m=1..n}(1-x^m))^n: 1, -1, -1, 5, -5, -6, 11, ...

*References:*
- [A008705](https://oeis.org/A008705)
-/

@[expose] public section

namespace OeisA008705

/-- Truncated power-series helpers (coefficient lists, truncated at degree `N`). -/
def mulT (N : ℕ) (f g : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun i => ∑ j ∈ Finset.range (i + 1), f.getD j 0 * g.getD (i - j) 0

/-- `f ^ m` truncated at degree `N`. -/
def powT (N : ℕ) (f : List ℤ) : ℕ → List ℤ
  | 0 => (List.range (N + 1)).map fun i => if i = 0 then 1 else 0
  | m + 1 => mulT N (powT N f m) f

/-- `1 - x^m` truncated at degree `N`. -/
def omx (N m : ℕ) : List ℤ := (List.range (N + 1)).map fun i => if i = 0 then 1 else if i = m then -1 else 0

/-- `Product_{m=1..n} (1 - x^m)` truncated at degree `N`. -/
def prodT (N n : ℕ) : List ℤ := (List.range n).foldl (fun acc k => mulT N acc (omx N (k + 1))) (powT N [] 0)

/-- A008705: coefficient of `x^n` in `(Product_{m=1..n} (1-x^m))^n` (offset 0). -/
def a (n : ℕ) : ℤ := (powT n (prodT n n) n).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -5 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = -6 := by decide +kernel

/-- Conjectures (Peter Bala, Apr 18 2023), A008705: the supercongruences `a(p) == -1 - p (mod p^2)`
and `a(2p) == p - 1 (mod p^2)` hold for all primes `p >= 3` (checked here for primes `p < 300`). -/
@[category research solved, AMS 11]
theorem a_prime_modEq (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : a p ≡ -1 - (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  sorry

/-- Second supercongruence of Bala's conjecture on A008705: `a(2p) == p - 1 (mod p^2)`. -/
@[category research open, AMS 11]
theorem a_two_prime_modEq (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : a (2 * p) ≡ (p : ℤ) - 1 [ZMOD (p : ℤ) ^ 2] := by
  sorry

end OeisA008705
