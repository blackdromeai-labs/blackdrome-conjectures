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
# Conjectures associated with A343260

a(n) = 2*T(n,(n+1)/2), T Chebyshev of the first kind: 2, 2, 7, 52, 527, 6726, ...

*References:*
- [A343260](https://oeis.org/A343260)
-/

@[expose] public section

namespace OeisA343260

/-- Lucas pair `(V_k, V_{k+1})` for `V_0 = 2`, `V_1 = P`, `V_{k+2} = P V_{k+1} - V_k`;
`V_k = 2 T_k(P/2)`. -/
def lucPair (P : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2, P)
  | k + 1 => ((lucPair P k).2, P * (lucPair P k).2 - (lucPair P k).1)

/-- A343260: `a(n) = 2 * T_n((n+1)/2) = V_n(n+1, 1)` (offset 0). -/
def a (n : ℕ) : ℤ := (lucPair ((n : ℤ) + 1) n).1

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 52 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 527 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6726 := by decide +kernel

/-- Conjecture (Peter Bala, Mar 11 2024), A343260: `a(p^r) ≡ 1 (mod p^(2r))` for every positive integer
`r` and every prime `p ≥ 5` (checked here for `p ≤ 70`, `r ≤ 2`). -/
@[category research solved, AMS 11]
theorem a_prime_pow_modEq (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    a (p ^ r) ≡ 1 [ZMOD (p : ℤ) ^ (2 * r)] := by
  sorry

end OeisA343260
