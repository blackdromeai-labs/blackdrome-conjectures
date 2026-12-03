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
# Conjectures associated with A055203

Number of different relations between n intervals on a line.

*References:*
- [A055203](https://oeis.org/A055203)
-/

@[expose] public section

namespace OeisA055203

/-- One step: given `L = [f(0), …, f(n-1)]` append `f(n) = ∑_{j=1}^{n} C(n,j) f(n-j)` (Fubini / ordered Bell numbers). -/
def fubStep (L : List ℕ) : List ℕ :=
  L ++ [∑ j ∈ Finset.range L.length, L.getD (L.length - 1 - j) 0 * L.length.choose (j + 1)]

/-- Fubini numbers `1, 1, 3, 13, 75, …` (A000670). -/
def fub (n : ℕ) : ℕ := ((fubStep^[n]) [1]).getD n 0

/-- A055203: number of different relations between `n` intervals on a line,
`a(n) = ⌈ (∑_{k=0}^{n} C(n,k) fub(n+k)) / 2^(n+1) ⌉` (Alois P. Heinz's formula). -/
def a (n : ℕ) : ℕ := (∑ k ∈ Finset.range (n + 1), n.choose k * fub (n + k) + 2 ^ (n + 1) - 1) / 2 ^ (n + 1)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 409 := by decide +kernel

/-- Conjecture (A055203 %C line): `a(n) ≡ 1 (mod 12)`. Checked exactly for `n < 300`. -/
@[category research solved, AMS 11]
theorem a_mod_twelve (n : ℕ) : a n % 12 = 1 := by
  sorry

end OeisA055203
