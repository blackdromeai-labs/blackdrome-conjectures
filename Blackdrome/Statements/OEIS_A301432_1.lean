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
# Conjectures associated with A301432

A301432: G.f.: Sum_{n>=0} 3^n (1+x)^(n^2)/4^(n+1)

*References:*
- [A301432](https://oeis.org/A301432)
-/

@[expose] public section

namespace OeisA301432

/-- Moments `T m = Sum_(k>=0) k^m r^k` (exact, over `ℚ`, for `0 <= r < 1`), via `T m (1 - r) = [m = 0] + r Sum_(j<m) C(m,j) T j`. -/
def moments (r : ℚ) (M : ℕ) : List ℚ :=
  (List.range (M + 1)).foldl (fun (l : List ℚ) (m : ℕ) =>
    l ++ [((if m = 0 then 1 else 0) + r * ∑ j ∈ Finset.range m, (m.choose j : ℚ) * l.getD j 0) / (1 - r)]) []

/-- Multiply a polynomial in `k` (coefficient list) by `k^2 + s`. -/
def mulStep (c : List ℚ) (s : ℚ) : List ℚ :=
  (List.range (c.length + 2)).map (fun d => (if 2 ≤ d then c.getD (d - 2) 0 else 0) + s * c.getD d 0)

/-- Coefficients (in `k`) of the polynomial `Prod_(i<n) (k^2 + shift - i)`, so that `C(k^2 + shift, n) = poly / n!`. -/
def poly (n : ℕ) (shift : ℚ) : List ℚ :=
  (List.range n).foldl (fun c i => mulStep c (shift - i)) [1]

/-- `Sum_(k>=0) r^k C(k^2 + shift, n)` computed exactly via moments. -/
def S (n : ℕ) (shift : ℚ) (r : ℚ) : ℚ :=
  let c := poly n shift
  let T := moments r c.length
  (∑ d ∈ Finset.range c.length, c.getD d 0 * T.getD d 0) / (n.factorial : ℚ)

/-- A301432: `a n = Sum_(k>=0) 3^k C(k^2, n) / 4^(k+1)` (offset 0), the coefficient of `x^n` in `Sum_{n>=0} 3^n (1+x)^(n^2)/4^(n+1)`;
computed exactly as a rational. -/
def a (n : ℕ) : ℚ := S n (0) (3/4) / 4

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 21 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1512 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 182448 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A301432 %C line): `a(n)` is divisible by 21 for `n > 0` (the terms are integers). Checked exactly for `n <= 120`. -/
@[category research solved, AMS 11]
theorem dvd (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℤ, a n = 21 * (k : ℚ) := by
  sorry

end OeisA301432
