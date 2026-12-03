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
# Conjectures associated with A178319

A178319: E.g.f. (Sum_{n>=0} 3^(n(n+1)/2) x^n/n!)^(1/3): 1, 1, 7, 199, 17713, 4572529, ...

*References:*
- [A178319](https://oeis.org/A178319)
-/

@[expose] public section

namespace OeisA178319

/-- `f k = 3^(k(k+1)/2) / k!`, the coefficients of `E(x) = Sum_(n>=0) 3^(n(n+1)/2) x^n/n!`. -/
def f (k : ℕ) : ℚ := (3 : ℚ) ^ (k * (k + 1) / 2) / (k.factorial : ℚ)

/-- The list `[b 0, ..., b N]` of the coefficients of `E(x)^(1/3)`, from `n b(n) = Sum_(k=1..n) (k/3 - (n-k)) f(k) b(n-k)`. -/
def bList (N : ℕ) : List ℚ :=
  (List.range N).foldl (fun (l : List ℚ) (n : ℕ) =>
    l ++ [(∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℚ) / 3 - ((n - k : ℕ) : ℚ)) * f (k + 1) * l[n - k]!) / ((n + 1 : ℕ) : ℚ)]) [1]

/-- A178319: `a(n) = n! [x^n] (Sum_(m>=0) 3^(m(m+1)/2) x^m/m!)^(1/3)`. -/
def a (n : ℕ) : ℤ := ((n.factorial : ℚ) * (bList n)[n]!).num

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 199 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 17713 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4572529 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A178319 %F line): `a(n) == 1 (mod 6)` for all `n >= 0`. Checked for `n <= 200` (work/q15.py). -/
@[category research solved, AMS 11]
theorem mod_six (n : ℕ) : a n ≡ 1 [ZMOD 6] := by
  sorry

end OeisA178319
