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
# Conjectures associated with A056789

a(n) = Sum_{k=1..n} lcm(k,n)/gcd(k,n): 1, 3, 10, 19, 51, 48, 148, 147, ...

*References:*
- [A056789](https://oeis.org/A056789)
-/

@[expose] public section

namespace OeisA056789

/-- A056789: `a(n) = Sum_{k=1..n} lcm(k,n)/gcd(k,n)` (offset 1). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.lcm k n / Nat.gcd k n

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 51 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 48 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 148 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 147 := by decide +kernel

/-- Conjecture (A056789 %C line): for a prime `p` and `n ≥ 1`,
`a(p^n) = 1 + (1/2) (p-1) p^2 (p^(3n) - 1) / (p^3 - 1)`. Checked for all prime powers `p^n ≤ 3000`. -/
@[category research solved, AMS 11]
theorem a_prime_pow (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    (a (p ^ n) : ℚ) = 1 + (1 / 2) * ((p : ℚ) - 1) * (p : ℚ) ^ 2 * ((p : ℚ) ^ (3 * n) - 1) / ((p : ℚ) ^ 3 - 1) := by
  sorry

end OeisA056789
