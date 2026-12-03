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
# Conjectures associated with A393172

G.f. A(x) satisfies A(x-x^2) = x + A(x)^2.

*References:*
- [A393172](https://oeis.org/A393172)
-/

@[expose] public section

namespace OeisA393172

/-- State: list `[a(1), …, a(n-1)]`; one step appends `a(n)` using Manyama's recurrence
`a(n) = ∑_{k=1}^{n-1} a(k) a(n-k) + ∑_{r=1}^{⌊n/2⌋} (-1)^(r+1) binom(n-r, r) a(n-r)`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length + 1
  L ++ [∑ k ∈ Finset.range (n - 1), L.getD k 0 * L.getD (n - 2 - k) 0
    + ∑ r ∈ Finset.Icc 1 (n / 2), (-1) ^ (r + 1) * (Nat.choose (n - r) r : ℤ) * L.getD (n - r - 1) 0]

/-- A393172: `a(1) = 1`, `a(n) = ∑_{k=1}^{n-1} a(k) a(n-k) + ∑_{r=1}^{⌊n/2⌋} (-1)^(r+1) binom(n-r, r) a(n-r)`;
equivalently the g.f. satisfies `A(x - x²) = x + A(x)²`. We set `a 0 = 0`. -/
def a (n : ℕ) : ℤ := if n = 0 then 0 else ((step^[n - 1]) [1]).getD (n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 42 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 260 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1808 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 13744 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 112290 := by decide +kernel

/-- Conjecture (A393172 %C line): for `n > 1`, `a(n) ≡ 2 (mod 4)` iff `n` is a power of 2, otherwise
`a(n)` is divisible by 4. Checked exactly for `n ≤ 1500`. -/
@[category research solved, AMS 11]
theorem a_mod_four (n : ℕ) (hn : 1 < n) :
    (a n % 4 = 2 ↔ ∃ k : ℕ, n = 2 ^ k) ∧ (¬ (∃ k : ℕ, n = 2 ^ k) → a n % 4 = 0) := by
  sorry

end OeisA393172
