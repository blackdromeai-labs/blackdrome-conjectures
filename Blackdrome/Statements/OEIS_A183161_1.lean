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
# Conjectures associated with A183161

Self-convolution equals A183160 (a(n) = [x^n] of the square root of A183160).

*References:*
- [A183161](https://oeis.org/A183161)
-/

@[expose] public section

namespace OeisA183161

/-- Central trinomial coefficients `T(k) = ∑_{i} C(k, 2i) C(2i, i)` (A002426). -/
def tri (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k / 2 + 1), k.choose (2 * i) * (2 * i).choose i

/-- A183161 (via Paul D. Hanna's formula): `a(0) = 1` and for `n ≥ 1`,
`a(n) = ∑_{k=0}^{n} A002426(k) C(3n-k, n-k) 2k / (3n-k)` (each summand is an integer). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    ∑ k ∈ Finset.range (n + 1), tri k * (3 * n - k).choose (n - k) * (2 * k) / (3 * n - k)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 26 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 145 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 841 := by decide +kernel

/-- Conjecture (A183161 %C line, P. D. Hanna, Nov 3 2012; same as A218622): `a(n)` is never congruent to `3`
modulo `4`. Checked exactly for `n ≤ 400`. -/
@[category research solved, AMS 11]
theorem a_mod_four_ne_three (n : ℕ) : a n % 4 ≠ 3 := by
  sorry

end OeisA183161
