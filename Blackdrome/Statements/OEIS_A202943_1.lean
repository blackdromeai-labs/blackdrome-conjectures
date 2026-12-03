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
# Conjectures associated with A202943

G.f.: [ Sum_{n>=0} (n+1)*(n+2)/2 * 2^(n*(n-1)) * x^n ]^(1/3).

*References:*
- [A202943](https://oeis.org/A202943)
-/

@[expose] public section

namespace OeisA202943

/-- State `[a(0), …, a(n-1)]`; one step appends `a(n)` (for `n ≥ 1`), solving
`[x^n] A(x)^3 = (n+1)(n+2)/2 * 2^(n(n-1))` for `a(n)`: the cube's coefficient is `3 a(n) + R(n)` where `R(n)`
collects the triples `(i, j, k)` with `i + j + k = n` and all indices `< n`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let R : ℤ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i + j ≤ n ∧ 0 < i + j then L.getD i 0 * L.getD j 0 * L.getD (n - i - j) 0 else 0
  let c : ℤ := (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) * 2 ^ (n * (n - 1))
  L ++ [(c - R) / 3]

/-- A202943: `A(x) = (∑_{n ≥ 0} (n+1)(n+2)/2 · 2^(n(n-1)) x^n)^(1/3)` with `a(0) = 1`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 199 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 20026 := by decide +kernel

/-- Conjecture (A202943 %C line): the characteristic function of `a(n) (mod 2)` equals
`(1+x)(1+x²)(1+x⁸) ∑_{m ≥ 0} x^(32·A000695(m))`, where `A000695` lists the sums of distinct powers of 4
(numbers whose base-4 digits are all `0` or `1`, including `0`). Checked exactly for `n ≤ 130`. -/
@[category research solved, AMS 11]
theorem a_mod_two (n : ℕ) :
    a n % 2 = 1 ↔ ∃ e ∈ ({0, 1, 2, 3, 8, 9, 10, 11} : Finset ℕ), ∃ m : ℕ,
      n = e + 32 * m ∧ ∀ d ∈ Nat.digits 4 m, d ≤ 1 := by
  sorry

end OeisA202943
