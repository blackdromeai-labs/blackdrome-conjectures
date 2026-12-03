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
# Conjectures associated with A091817

(2*numerator(H(p-3)) - 3*denominator(H(p-3)))/p, H(m) harmonic number, p prime >= 5: -1, 0, 2, 62, 554, ...

*References:*
- [A091817](https://oeis.org/A091817)
-/

@[expose] public section

namespace OeisA091817

/-- A091817 (indexed by the prime `p`): `(2 * numerator(H(p-3)) - 3 * denominator(H(p-3))) / p`
with `H(m) = 1 + 1/2 + ... + 1/m` the harmonic number (listed for primes `p = 3, 5, 7, ...`). -/
def a (p : ℕ) : ℤ := (2 * (harmonic (p - 3)).num - 3 * ((harmonic (p - 3)).den : ℤ)) / p

@[category test, AMS 11]
theorem a_3 : a 3 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 62 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 554 := by decide +kernel

/-- Conjecture (A091817 %C line, Leroy Quet): for every prime `p ≥ 5`, `p` divides
`2 * numerator(H(p-3)) - 3 * denominator(H(p-3))`, i.e. the terms are integers
(the entry says this is verified for `p < 3·10^4`). -/
@[category research solved, AMS 11]
theorem p_dvd (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ 2 * (harmonic (p - 3)).num - 3 * ((harmonic (p - 3)).den : ℤ) := by
  sorry

end OeisA091817
