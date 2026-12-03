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
# Conjectures associated with A071011

Numbers n such that n is a sum of 2 squares and sigma(n) == 0 (mod 4).

*References:*
- [A071011](https://oeis.org/A071011)
-/

@[expose] public section

namespace OeisA071011

/-- `σ(m)`, the sum of the divisors of `m`. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ Nat.divisors m, d

@[category test, AMS 11]
theorem sigma_3 : sigma 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem sigma_6 : sigma 6 = 12 := by decide +kernel

@[category test, AMS 11]
theorem sigma_21 : sigma 21 = 32 := by decide +kernel

/-- Conjecture (A071011 %C line): if `m` is not a sum of two squares (`m ∈ A022544`), then `σ(m) ≡ 0 (mod 4)`.
Checked for `m < 300000`. A standard argument applies: a prime `q ≡ 3 (mod 4)` occurs to an odd power `e`, and
`σ(q^e) = (1 + q)(1 + q^2 + ⋯ + q^(e-1))` is divisible by 4, while `σ` is multiplicative. -/
@[category research solved, AMS 11]
theorem four_dvd_sigma_of_not_sum_two_squares (m : ℕ) (hm : 0 < m) (h : ¬ ∃ x y : ℕ, m = x ^ 2 + y ^ 2) :
    4 ∣ sigma m := by
  sorry

end OeisA071011
