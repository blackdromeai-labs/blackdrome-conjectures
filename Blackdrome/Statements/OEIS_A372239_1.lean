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
# Conjectures associated with A372239

Expansion of (1+2x)/((1-2x)sqrt(1-4x)): 1, 6, 22, 76, 262, 916, 3260, ...

*References:*
- [A372239](https://oeis.org/A372239)
-/

@[expose] public section

namespace OeisA372239

/-- `b(n) = ∑_(k ≤ n) 2^(n-k) C(2k, k)`: the coefficients of `1 / ((1 - 2x) √(1 - 4x))`. -/
def b (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * (2 * k).choose k

/-- A372239 (offset 0): the coefficients of `(1 + 2x) / ((1 - 2x) √(1 - 4x))`, i.e.
`a(0) = 1` and `a(n) = b(n) + 2 * b(n - 1)` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else b n + 2 * b (n - 1)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 22 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 76 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 262 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 916 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 3260 := by decide +kernel

/-- Conjecture (A372239 %C line): for every Pythagorean prime `p` (a prime `p ≡ 1 (mod 4)`,
A002144), `a(p) - 6 ≡ 0 (mod p)`. Verified for all such `p < 1500`. -/
@[category research solved, AMS 11]
theorem dvd_a_sub (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : (p : ℤ) ∣ (a p : ℤ) - 6 := by
  sorry

end OeisA372239
