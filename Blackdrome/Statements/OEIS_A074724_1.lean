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
# Conjectures associated with A074724

Highest power of 3 dividing `F(4n)`.

*References:*
- [A074724](https://oeis.org/A074724)
-/

@[expose] public section

namespace OeisA074724

/-- `a n` is the highest power of `3` dividing `F(4n)` (OEIS offset 1). Computed as
`gcd (F(4n)) (3^(4n))`; `3`-adic valuations of `F(4n)` are far below `4n`. -/
def a (n : ℕ) : ℕ := Nat.gcd (Nat.fib (4 * n)) (3 ^ (4 * n))

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 27 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 9 := by decide +kernel

/-- Conjecture (OEIS A074724, Peter Bala): `a(n) = (σ(3n) - σ(n)) / (σ(3n) - 3σ(n))`. Verified `n < 400`. -/
@[category research solved, AMS 11]
theorem a074724_sigma (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = ((ArithmeticFunction.sigma 1 (3 * n) : ℚ) - ArithmeticFunction.sigma 1 n) /
      ((ArithmeticFunction.sigma 1 (3 * n) : ℚ) - 3 * ArithmeticFunction.sigma 1 n) := by
  sorry

end OeisA074724
