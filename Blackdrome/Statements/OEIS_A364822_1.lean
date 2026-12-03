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
# Conjectures associated with A364822

Expansion of e.g.f. cosh(x) / (1 - 2*sinh(x)).

*References:*
- [A364822](https://oeis.org/A364822)
-/

@[expose] public section

namespace OeisA364822

/-- `bList n = [b_0, …, b_n]` with `b_0 = 1` and `b_m = 2 + 2 ∑_{j < m, m - j odd} C(m, j) b_j`
(the recurrence `b(n) = 2 + 2 ∑_{k ≥ 1} C(n, 2k-1) b(n-2k+1)` from the OEIS entry). -/
def bList : ℕ → List ℕ
  | 0 => [1]
  | m + 1 =>
    let L := bList m
    L ++ [2 + 2 * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => (m + 1 - j) % 2 = 1),
      (m + 1).choose j * L.getD j 0]

/-- A364822: expansion of the e.g.f. `cosh(x) / (1 - 2 sinh(x))`: `a(0) = 1`, `a(n) = b(n)/2` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else (bList n).getD n 0 / 2

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 56 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 465 := by decide +kernel

/-- Conjecture (A364822 %C lines): for every odd prime `p`, `a(p) ≡ 2 (mod p)`. Checked for all primes `p < 600`. -/
@[category research solved, AMS 11]
theorem a_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : a p ≡ 2 [MOD p] := by
  sorry

/-- Conjecture (A364822 %C lines): for `n = 2^m`, `a(n) ≡ 1 (mod n)`. Checked for `m ≤ 9`. -/
@[category research solved, AMS 11]
theorem a_two_pow (m : ℕ) : a (2 ^ m) ≡ 1 [MOD 2 ^ m] := by
  sorry

end OeisA364822
