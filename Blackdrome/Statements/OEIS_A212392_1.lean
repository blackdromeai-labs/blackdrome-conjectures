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
# Conjectures associated with A212392

G.f. satisfies: A(x) = (x + A(A(x)))^2 where g.f. A(x) = Sum_{n>=1} a(n)*x^(3*n-1).

*References:*
- [A212392](https://oeis.org/A212392)
-/

@[expose] public section

namespace OeisA212392

/-- Truncated product of coefficient lists, keeping degrees `0..D`. -/
def mulT (D : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (D + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- Composition `P(Q)` of truncated series (`Q` with zero constant term), degrees `0..D`, by Horner's scheme. -/
def compT (D : ℕ) (P Q : List ℤ) : List ℤ :=
  P.foldr (fun c acc => (mulT D Q acc).modify 0 (· + c)) (List.replicate (D + 1) 0)

/-- One step of the fixed-point iteration `A ↦ (x + A(A(x)))^2`, truncated at degree `D`. -/
def stepT (D : ℕ) (A : List ℤ) : List ℤ :=
  let B := (compT D A A).modify 1 (· + 1)
  (List.range (2 - 1)).foldl (fun P _ => mulT D P B) B

/-- A212392: the power series `A(x) = ∑_{n ≥ 1} a(n) x^(3 n - 1)` with `A(x) = (x + A(A(x)))^2`,
read off as the coefficient of `x^(3 n - 1)`. -/
def a (n : ℕ) : ℤ :=
  (((stepT (3 * n - 1))^[3 * n - 1 + 1]) (List.replicate (3 * n - 1 + 1) 0)).getD (3 * n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 56 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 400 := by decide +kernel

/-- Conjecture (A212392 %C line, Paul D. Hanna): n divides a(n). Checked exactly for `n ≤ 70`. -/
@[category research solved, AMS 11]
theorem a_dvd (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ a n := by
  sorry

end OeisA212392
