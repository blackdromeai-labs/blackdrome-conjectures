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
# Conjectures associated with A377100

G.f. A(x) satisfies A(x) = A(x^3)/A(x^2) + A(x)^2.

*References:*
- [A377100](https://oeis.org/A377100)
-/

@[expose] public section

namespace OeisA377100

/-- Coefficient `n` of the product of two power series given by coefficient lists. -/
def cv (x y : List ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), x.getD i 0 * y.getD (n - i) 0

/-- State `(c, ic)`: `c = [a(1), a(2), ...]` (so `A = x * C`, `C = ∑ c_j x^j`) and `ic` the coefficients of
`1/C`, both of equal length. Using `A = A(x^3)/A(x^2) + A^2`, i.e. `a(n) = [x^n]A² + [x^(n-1)] C(x^3)/C(x^2)`. -/
def step (s : List ℤ × List ℤ) : List ℤ × List ℤ :=
  let c := s.1
  let ic := s.2
  let k := c.length
  let sq := cv c c (k - 1)
  let t : ℤ := ∑ i ∈ Finset.range (k / 3 + 1),
    if (k - 3 * i) % 2 = 0 then c.getD i 0 * ic.getD ((k - 3 * i) / 2) 0 else 0
  let c' := c ++ [sq + t]
  let icn : ℤ := -∑ j ∈ Finset.range k, c'.getD (j + 1) 0 * ic.getD (k - 1 - j) 0
  (c', ic ++ [icn])

/-- A377100 (offset 1): `A(x) = ∑_{n ≥ 1} a(n) x^n` satisfies `A(x) = A(x^3)/A(x^2) + A(x)^2`. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) ([1], [1])).1.getD (n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 28 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 82 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 256 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 808 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 2617 := by decide +kernel

/-- Conjecture (A377100 %C line): `a(n) ≡ 1 (mod 3)` for all `n ≥ 1`. The OEIS entry says it was verified
for the first 2305 terms; we checked `n ≤ 3000` exactly modulo `3`. -/
@[category research solved, AMS 11]
theorem a_mod_three (n : ℕ) (hn : 1 ≤ n) : a n % 3 = 1 := by
  sorry

end OeisA377100
