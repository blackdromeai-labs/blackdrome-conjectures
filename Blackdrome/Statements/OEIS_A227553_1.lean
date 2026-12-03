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
# Conjectures associated with A227553

Number of solutions to x^2 - y^2 - z^2 == 1 (mod n): 1, 4, 6, 8, 30, 24, 42, 32, ...

*References:*
- [A227553](https://oeis.org/A227553)
-/

@[expose] public section

namespace OeisA227553

/-- A227553: number of solutions `(x, y, z)` of `x^2 - y^2 - z^2 ≡ 1 (mod n)`, with `x, y, z`
ranging over residues `0 ≤ x, y, z < n` (offset 1). -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
    (fun t => (n : ℤ) ∣ (t.1 : ℤ) ^ 2 - (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 - 1)).card

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 30 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 42 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 32 := by decide +kernel

/-- Conjecture (A227553 %C line), case `p = 2`: `a(2) = 4` and `a(2^s) = 2^(2s-1)` for `s > 1`. -/
@[category research solved, AMS 11]
theorem a_two_pow (s : ℕ) (hs : 2 ≤ s) : a (2 ^ s) = 2 ^ (2 * s - 1) := by
  sorry

/-- Conjecture (A227553 %C line), case `p ≡ 1 (mod 4)`: `a(p^s) = (p+1) * p^(2s-1)`.
Checked for all `n < 400`. -/
@[category research solved, AMS 11]
theorem a_prime_pow_one_mod_four (p s : ℕ) (hp : p.Prime) (h : p % 4 = 1) (hs : 1 ≤ s) :
    a (p ^ s) = (p + 1) * p ^ (2 * s - 1) := by
  sorry

/-- Conjecture (A227553 %C line), case `p ≡ 3 (mod 4)`: `a(p^s) = (p-1) * p^(2s-1)`. -/
@[category research solved, AMS 11]
theorem a_prime_pow_three_mod_four (p s : ℕ) (hp : p.Prime) (h : p % 4 = 3) (hs : 1 ≤ s) :
    a (p ^ s) = (p - 1) * p ^ (2 * s - 1) := by
  sorry

end OeisA227553
