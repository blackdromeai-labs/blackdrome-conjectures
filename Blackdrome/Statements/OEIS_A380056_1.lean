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
# Conjectures associated with A380056

Expansion of e.g.f. (exp(x) - 1)/cos(2*x).

*References:*
- [A380056](https://oeis.org/A380056)
-/

@[expose] public section

namespace OeisA380056

/-- State `[u(0), …, u(n-1)]`, `u(n) = n! [x^n] sec(2x)`; from `cos(2x) · sec(2x) = 1`:
`∑_{j even} binom(n, j) (-1)^(j/2) 2^j u(n-j) = 0` for `n ≥ 1`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  L ++ [if n % 2 = 1 then 0 else
    -∑ i ∈ Finset.range (n / 2), (Nat.choose n (2 * (i + 1)) : ℤ) * (-1) ^ (i + 1) * 2 ^ (2 * (i + 1)) * L.getD (n - 2 * (i + 1)) 0]

/-- `u(n) = n! [x^n] sec(2x)`: `1, 0, 4, 0, 80, …`. -/
def u (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

/-- A380056: `a(n) = n! [x^n] (exp(x) - 1)/cos(2x) = ∑_{k=1}^n binom(n,k) u(n-k)`, `a(0) = 0`. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℤ) * u (n - k)

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 25 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 441 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1261 := by decide +kernel

/-- Conjecture (A380056 %C line 1): `a(n) ≡ 1 (mod 4)` for `n ≥ 1`. Checked exactly for `n ≤ 1200`. -/
@[category research solved, AMS 11]
theorem a_mod_four (n : ℕ) (hn : 1 ≤ n) : a n % 4 = 1 := by
  sorry

/-- Conjecture (A380056 %C line 2): `a(4n)` is divisible by `5` for `n ≥ 1`. Checked exactly for `4n ≤ 1200`. -/
@[category research solved, AMS 11]
theorem a_four_mul_dvd_five (n : ℕ) (hn : 1 ≤ n) : 5 ∣ a (4 * n) := by
  sorry

end OeisA380056
