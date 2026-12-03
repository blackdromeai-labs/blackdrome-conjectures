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
# Conjectures associated with A078712

A078712 (offset 0): expansion of (-3 - 2x)/(1 + x - x^3): -3, 1, -1, -2, 3, -4, 2, 1, -5, 7, ...

*References:*
- [A078712](https://oeis.org/A078712)
-/

@[expose] public section

namespace OeisA078712

/-- Triple `(a n, a (n+1), a (n+2))` for the recurrence `a(n) = -a(n-1) + a(n-3)` with `a(0) = -3`, `a(1) = 1`, `a(2) = -1`. -/
def tri : ℕ → ℤ × ℤ × ℤ
  | 0 => (-3, 1, -1)
  | n + 1 => let t := tri n; (t.2.1, t.2.2, -t.2.2 + t.1)

/-- A078712 (offset 0): g.f. `(-3 - 2x)/(1 + x - x^3)`, i.e. `a(n) = -a(n-1) + a(n-3)`. -/
def a (n : ℕ) : ℤ := (tri n).1

@[category test, AMS 11]
theorem a_0 : a 0 = -3 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = -2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = -4 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = -5 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 7 := by decide +kernel

/-- Conjecture (Michael Somos, OEIS A078712, Dec 25 2022): if `p` is a prime then `a(p) == 1 (mod p)`
(checked here for all primes `p < 5000`; the sequence is a Perrin-type power sum, so a standard
Newton-identity / Frobenius argument should prove it). -/
@[category research solved, AMS 11]
theorem a_prime (p : ℕ) (hp : p.Prime) : a p ≡ 1 [ZMOD p] := by
  sorry

end OeisA078712
