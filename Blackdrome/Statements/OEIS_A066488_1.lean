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
# Conjectures associated with A066488

A066488: composite numbers k which divide A001045(k-1): 341, 1105, 1387, 1729, 2047, ...

*References:*
- [A066488](https://oeis.org/A066488)
-/

@[expose] public section

namespace OeisA066488

/-- A001045 (Jacobsthal numbers): `jac m = (2^m - (-1)^m)/3`. -/
def jac (m : ℕ) : ℤ := (2 ^ m - (-1) ^ m) / 3

@[category test, AMS 11]
theorem jac_0 : jac 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem jac_1 : jac 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem jac_2 : jac 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem jac_3 : jac 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem jac_4 : jac 4 = 5 := by decide +kernel

@[category test, AMS 11]
theorem jac_5 : jac 5 = 11 := by decide +kernel

@[category test, AMS 11]
theorem jac_6 : jac 6 = 21 := by decide +kernel

@[category test, AMS 11]
theorem jac_7 : jac 7 = 43 := by decide +kernel

@[category test, AMS 11]
theorem jac_8 : jac 8 = 85 := by decide +kernel

/-- Conjecture (Amiram Eldar and Thomas Ordowski, A066488 %C line, Dec 19 2019): a composite `k` divides `A001045(k-1)` if and only if
`2^M(k-1) == -1 (mod M(k)^2 + M(k) + 1)`, where `M(k) = 2^k - 1`. Checked for `k < 1200`. -/
@[category research solved, AMS 11]
theorem iff_mersenne (k : ℕ) (hk : 1 < k) (hc : ¬ k.Prime) :
    (k : ℤ) ∣ jac (k - 1) ↔
      (2 : ℤ) ^ (2 ^ (k - 1) - 1) ≡ -1 [ZMOD ((2 ^ k - 1) ^ 2 + (2 ^ k - 1) + 1)] := by
  sorry

end OeisA066488
