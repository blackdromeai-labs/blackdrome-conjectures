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
# Conjectures associated with A001008

Numerator of harmonic number H(n).

*References:*
- [A001008](https://oeis.org/A001008)
-/

@[expose] public section

namespace OeisA001008

/-- A001008: numerator of the harmonic number `H(n) = ∑_{i=1..n} 1/i` (offset 1). -/
def H (n : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i

def a (n : ℕ) : ℕ := (H n).num.toNat

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 25 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 137 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 49 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 363 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 761 := by decide +kernel

/-- Conjecture (Peter Bala, Mar 04 2022, OEIS A001008): for nonzero `m`,
`H(n) = (1/m) ∑_{k=1..n} ((-1)^(k+1)/k) * C(m k, k) * C(n+(m-1)k, n-k)`.
Checked for `1 ≤ m ≤ 8`, `0 ≤ n < 60`. -/
@[category research solved, AMS 11]
theorem H_bala (m : ℕ) (hm : 0 < m) (n : ℕ) :
    H n = (1 / m : ℚ) * ∑ k ∈ Finset.Icc 1 n,
      ((-1 : ℚ) ^ (k + 1) / k) * (Nat.choose (m * k) k) * (Nat.choose (n + (m - 1) * k) (n - k)) := by
  sorry

end OeisA001008
