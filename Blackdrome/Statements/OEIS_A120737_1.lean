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
# Conjectures associated with A120737

Numbers k whose number of divisors d(k) is divisible by every prime factor of k.

*References:*
- [A120737](https://oeis.org/A120737)
-/

@[expose] public section

namespace OeisA120737

/-- The radical `A007947(k)`: the product of the distinct primes dividing `k`. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- `A000005(k)`: the number of divisors of `k`. -/
def d (k : ℕ) : ℕ := k.divisors.card

@[category test, AMS 11]
theorem rad_12 : rad 12 = 6 := by decide +kernel

@[category test, AMS 11]
theorem d_12 : d 12 = 6 := by decide +kernel

@[category test, AMS 11]
theorem d_rad_2 : d 2 = 2 ∧ rad 2 = 2 := by decide +kernel

/-- Conjecture (A120737 %C line, Ctibor O. Zizka, Feb 05 2009): if `d(k)` divides `rad(k)` for some `k ≥ 1`,
then `rad(k) / d(k) = 1`, i.e. `d(k) = rad(k)`. Checked for all `k ≤ 2·10^8`. -/
@[category research solved, AMS 11]
theorem d_dvd_rad_imp_eq (k : ℕ) (hk : 1 ≤ k) (h : d k ∣ rad k) : d k = rad k := by
  sorry

end OeisA120737
