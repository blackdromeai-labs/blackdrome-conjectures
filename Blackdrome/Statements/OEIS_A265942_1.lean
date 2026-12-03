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
# Conjectures associated with A265942

A265942: G.f. A(x) satisfies x = Sum_{n>=1} x^n A(-n x): 1, 1, 1, 2, 10, 118, 3074, 170402, ...

*References:*
- [A265942](https://oeis.org/A265942)
-/

@[expose] public section

namespace OeisA265942

/-- The list `[a 0, ..., a N]` for A265942, from `a(0) = 1` and `a(n) = Sum_(k=0..n-1) (-1)^(n-k+1) (n-k+1)^k a(k)`. -/
def seq (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun (l : List ℤ) (n : ℕ) =>
    l ++ [∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k + 2) * ((n - k + 2 : ℕ) : ℤ) ^ k * l[k]!]) [1]

/-- A265942: the coefficients of `A(x)` with `x = Sum_(n>=1) x^n A(-n x)`, `a(0) = 1`. -/
def a (n : ℕ) : ℤ := (seq n)[n]!

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 118 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 3074 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 170402 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 19685482 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A265942 %F line): `a(n) == 2 (mod 4)` for all `n > 2`. Checked for `n <= 3000` (work/q7.py). -/
@[category research solved, AMS 11]
theorem mod_four (n : ℕ) (hn : 2 < n) : a n ≡ 2 [ZMOD 4] := by
  sorry

end OeisA265942
