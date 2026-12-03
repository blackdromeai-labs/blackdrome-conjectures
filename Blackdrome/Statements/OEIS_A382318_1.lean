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
# Conjectures associated with A382318

A382318: G.f. A(x) = x + (Sum_{n>=1} A(x^n))^3: 1, 0, 1, 3, 9, 25, 72, 213, 635, ...  (companion A382319: 1, 1, 2, 4, 10, 27, 73, ...)

*References:*
- [A382318](https://oeis.org/A382318)
-/

@[expose] public section

namespace OeisA382318

/-- The pair of lists `([0, a 1, ..., a N], [0, b 1, ..., b N])` where `a = A382318` and `b = A382319`, from
`b(n) = Sum_(d|n) a(d)` and `a(1) = 1`, `a(n) = Sum_(i+j+k=n, i,j,k>=1) b(i) b(j) b(k)` for `n > 1` (Manyama's formula in the entry;
equivalent to `A(x) = x + (Sum_(n>=1) A(x^n))^3` since `Sum_(n>=1) A(x^n) = Sum_(n>=1) b(n) x^n`). -/
def state (N : ℕ) : List ℤ × List ℤ :=
  (List.range N).foldl (fun (p : List ℤ × List ℤ) (i : ℕ) =>
    let n := i + 1
    let an : ℤ := if n = 1 then 1 else ∑ x ∈ Finset.Ico 1 (n - 1), ∑ y ∈ Finset.Ico 1 (n - x), p.2[x]! * p.2[y]! * p.2[n - x - y]!
    let bn : ℤ := ∑ d ∈ Nat.divisors n, (if d = n then an else p.1[d]!)
    (p.1 ++ [an], p.2 ++ [bn])) ([0], [0])

/-- A382318 (with `a 0 = 0`). -/
def a (n : ℕ) : ℤ := (state n).1[n]!

/-- A382319 (with `b 0 = 0`). -/
def b (n : ℕ) : ℤ := (state n).2[n]!

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 25 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 72 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 213 := by decide +kernel

@[category test, AMS 11]
theorem b_1 : b 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem b_2 : b 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem b_3 : b 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem b_4 : b 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem b_5 : b 5 = 10 := by decide +kernel

@[category test, AMS 11]
theorem b_6 : b 6 = 27 := by decide +kernel

@[category test, AMS 11]
theorem b_7 : b 7 = 73 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A382318 %C line): `a(3n) == A382319(n) (mod 3)` for `n >= 0`. Checked for `n <= 66` (work/q17.py). -/
@[category research solved, AMS 11]
theorem a_three_mul (n : ℕ) : a (3 * n) ≡ b n [ZMOD 3] := by
  sorry

/-- Conjecture (Paul D. Hanna, A382318 %C line): `a(3n+1) == 0` and `a(3n+2) == 0 (mod 3)` for `n >= 1`. Checked for `n <= 66`. -/
@[category research solved, AMS 11]
theorem a_three_mul_add (n : ℕ) (hn : 1 ≤ n) : a (3 * n + 1) ≡ 0 [ZMOD 3] ∧ a (3 * n + 2) ≡ 0 [ZMOD 3] := by
  sorry

end OeisA382318
