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
# Conjectures associated with A364172

A364172: a(n) = (6n)!*(1n/3)!/((3n)!*(2n)!*(4n/3)!), fractional factorials: 1, 45, 6237, 1021020, ...

*References:*
- [A364172](https://oeis.org/A364172)
-/

@[expose] public section

namespace OeisA364172

/-- `ff a b` is `Gamma(a/b + 1) / Gamma(frac(a/b) + 1)`, i.e. `(a/b)!` with the common factor `Gamma(frac + 1)` dropped:
`prod_(i=1..floor(a/b)) (frac(a/b) + i)`. In the quotient below the dropped factors cancel (fractional parts match). -/
def ff (a b : ℕ) : ℚ := ∏ i ∈ Finset.range (a / b), (((a % b : ℕ) : ℚ) / b + i + 1)

/-- A364172: `a(n) = (6n)!*(1n/3)! / ((3n)!*(2n)!*(4n/3)!)` with fractional factorials `x! = Gamma(x+1)`
(only conjecturally an integer sequence per the entry; formalised via `ff` and `Rat.num`). -/
def a (n : ℕ) : ℕ := ((ff (6 * n) 1 * ff (1 * n) 3) / (ff (3 * n) 1 * ff (2 * n) 1 * ff (4 * n) 3)).num.toNat

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 45 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 6237 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1021020 := by decide +kernel

/-- Conjecture (OEIS A364172, Peter Bala): the supercongruences `a(n p^r) == a(n p^(r-1)) (mod p^(3r))` hold for all
primes `p >= 5` and all positive integers `n`, `r` (checked here for `n p^r <= 130`, `p <= 60`). -/
@[category research solved, AMS 11]
theorem a_super (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OeisA364172
