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
# Conjectures associated with A395839

A395839: G.f. 10*C(x)^2 - C(x), C(x) = 1 + x*C(x)^2 the Catalan g.f.: 9, 19, 48, 135, 406, 1278, ...

*References:*
- [A395839](https://oeis.org/A395839)
-/

@[expose] public section

namespace OeisA395839

/-- Catalan number `A000108(n) = binomial(2n, n) / (n + 1)`. -/
def cat (n : ℕ) : ℤ := (((2 * n).choose n / (n + 1) : ℕ) : ℤ)

/-- A395839: coefficients of `10 C(x)^2 - C(x)` where `C` is the Catalan g.f.; `C^2 = (C - 1)/x`, so `a(n) = 10 Cat(n+1) - Cat(n)`. -/
def a (n : ℕ) : ℤ := 10 * cat (n + 1) - cat n

@[category test, AMS 11]
theorem a_0 : a 0 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 48 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 135 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 406 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1278 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 4158 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 13871 := by decide +kernel

/-- Conjecture (A395839 %C lines): `a(n)` is odd iff `n = 2^k - 1` for some `k >= 0` (checked `n < 3000`). -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  sorry

/-- Conjecture (A395839 %C lines): `a(3n+1) == A000108(n) (mod 3)` and `a(3n) == a(3n+2) == 0 (mod 3)` for `n >= 0` (checked `n < 1000`). -/
@[category research solved, AMS 11]
theorem a_mod_three (n : ℕ) :
    a (3 * n + 1) ≡ cat n [ZMOD 3] ∧ (3 : ℤ) ∣ a (3 * n) ∧ (3 : ℤ) ∣ a (3 * n + 2) := by
  sorry

end OeisA395839
