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
# Conjectures associated with A390815

Denominators > 1 of the ratio n!/sigma(n) (sigma = sum of divisors).

*References:*
- [A390815](https://oeis.org/A390815)
-/

@[expose] public section

namespace OeisA390815

/-- `sigma1 n` is the sum of the divisors of `n` (A000203). -/
def sigma1 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

@[category test, AMS 11]
theorem sigma1_9 : sigma1 9 = 13 := by decide +kernel
@[category test, AMS 11]
theorem not_dvd_9 : ¬ sigma1 9 ∣ Nat.factorial 9 := by decide +kernel
@[category test, AMS 11]
theorem dvd_12 : sigma1 12 ∣ Nat.factorial 12 := by decide +kernel

/-- Conjecture (A390815 %C line): for `n ≥ 4`, if `σ(n)` does not divide `n!` then `n` is a square.
Verified for `n ≤ 10^5` in the entry and for `n ≤ 3·10^7` by a sieve for the "large prime" obstruction. -/
@[category research solved, AMS 11]
theorem sigma_not_dvd_factorial_isSquare (n : ℕ) (hn : 4 ≤ n)
    (h : ¬ sigma1 n ∣ Nat.factorial n) : IsSquare n := by
  sorry

end OeisA390815
