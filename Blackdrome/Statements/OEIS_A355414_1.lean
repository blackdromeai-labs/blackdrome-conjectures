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
# Conjectures associated with A355414

Expansion of the e.g.f. log((1 - x) / (1 - 2*x)) / (1 - x)^5.

*References:*
- [A355414](https://oeis.org/A355414)
-/

@[expose] public section

namespace OeisA355414

/-- A355414: `a(n) = n! ∑_{k=1}^{n} C(n-k+4, 4) (2^k - 1) / k` (and `a(0) = 0`); this is the e.g.f. coefficient
of `log((1-x)/(1-2x)) / (1-x)^5`. Each `n!/k` is an integer for `1 ≤ k ≤ n`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, (n.factorial / k) * (n - k + 4).choose 4 * (2 ^ k - 1)

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 149 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1750 := by decide +kernel

/-- Conjecture (A355414 %C line): for every prime `p`, `a(p) ≡ -1 (mod p)`. Checked for all primes `p < 300`. -/
@[category research solved, AMS 11]
theorem a_prime (p : ℕ) (hp : p.Prime) : (a p : ℤ) ≡ -1 [ZMOD p] := by
  sorry

end OeisA355414
