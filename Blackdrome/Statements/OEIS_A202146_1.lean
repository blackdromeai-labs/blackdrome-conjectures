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
# Conjectures associated with A202146

G.f.: 1/(1-x) + Sum_{n>=1} x^n/(1-x) * Product_{k=1..n} (1 - x^k) / (1 - x^(2*k+1)).

*References:*
- [A202146](https://oeis.org/A202146)
-/

@[expose] public section

namespace OeisA202146

/-- Multiply the truncated series `p` (degrees `0..D`) by `(1 - x^k)`. -/
def mulOneSub (D k : ℕ) (p : List ℤ) : List ℤ :=
  (List.range (D + 1)).map fun i => p.getD i 0 - (if k ≤ i then p.getD (i - k) 0 else 0)

/-- Multiply the truncated series `p` (degrees `0..D`) by `1 / (1 - x^k)` (`k ≥ 1`). -/
def divOneSub (D k : ℕ) (p : List ℤ) : List ℤ :=
  (List.range (D + 1)).map fun i => ∑ j ∈ Finset.range (i / k + 1), p.getD (i - k * j) 0

/-- `∏_{k=1}^{m} (1 - x^k) / (1 - x^(2k+1))`, truncated to degrees `0..D`. -/
def prodT (D m : ℕ) : List ℤ :=
  (List.range m).foldl (fun p j => divOneSub D (2 * (j + 1) + 1) (mulOneSub D (j + 1) p))
    ((List.range (D + 1)).map fun i => if i = 0 then 1 else 0)

/-- A202146: coefficient of `x^K` in `1/(1-x) + ∑_{n ≥ 1} x^n/(1-x) ∏_{k=1}^{n} (1 - x^k)/(1 - x^(2k+1))`. -/
def a (K : ℕ) : ℤ :=
  1 + ∑ i ∈ Finset.range (K + 1), ∑ m ∈ Finset.Icc 1 i, (prodT K m).getD (i - m) 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide +kernel

/-- Conjecture (A202146 %F line): `a(k)` is odd iff `k = 3 n (n+1)` for some `n ≥ 0`.
Checked exactly for `k ≤ 400`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (k : ℕ) : a k % 2 = 1 ↔ ∃ n : ℕ, k = 3 * n * (n + 1) := by
  sorry

end OeisA202146
