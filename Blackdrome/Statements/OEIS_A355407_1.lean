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
# Conjectures associated with A355407

Expansion of the e.g.f. log((1 - x)/(1 - 2*x))/(1 - x)^4: 0, 1, 11, 110, 1154, 13144, ...

*References:*
- [A355407](https://oeis.org/A355407)
-/

@[expose] public section

namespace OeisA355407

/-- A355407: `a(n) = n! [x^n] log((1-x)/(1-2x)) / (1-x)^4`, i.e.
`a(n) = ∑_{k=1}^n (2^k - 1) * (n!/k) * C(n-k+3, 3)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (2 ^ k - 1) * (n.factorial / k) * Nat.choose (n - k + 3) 3

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 110 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1154 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 13144 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 164136 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2251920 := by decide +kernel

/-- Conjecture (A355407 comment): for every prime `p`, `a(p) ≡ -1 (mod p)`
(checked for all primes `p < 400`). -/
@[category research solved, AMS 11]
theorem a355407_prime (p : ℕ) (hp : p.Prime) : (a p + 1) % p = 0 := by
  sorry

end OeisA355407
