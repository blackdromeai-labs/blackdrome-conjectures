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
# Conjectures associated with A396846

L.g.f. Sum a(n)*x^n/n = log(1+x+Sum_(n>=2) 4n/(4n^2-1) a(n) x^n).

*References:*
- [A396846](https://oeis.org/A396846)
-/

@[expose] public section

namespace OeisA396846

/-- State: list of pairs `[(a(1), b(1)), …, (a(n-1), b(n-1))]` where `b = A397245` is the coefficient
sequence of `exp(L(x))`. One step appends `(a(n), b(n))` with `S = ∑_{k=1}^{n-1} a(k) b(n-k)`,
`a(n) = (4n² - 1) S`, `b(n) = 4 n S` (this is the defining equation `n b(n) = ∑_{k=1}^n a(k) b(n-k)` combined
with `a(n) = (4n²-1)/(4n) · b(n)` for `n > 1`). -/
def step (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let n := L.length + 1
  let S := ∑ k ∈ Finset.Icc 1 (n - 1), (L.getD (k - 1) (0, 0)).1 * (L.getD (n - k - 1) (0, 0)).2
  L ++ [((4 * n ^ 2 - 1) * S, 4 * n * S)]

/-- A396846: `∑_{n ≥ 1} a(n) x^n / n = log(1 + x + ∑_{n ≥ 2} 4n/(4n² - 1) · a(n) x^n)`, `a(1) = 1`. We set `a 0 = 0`. -/
def a (n : ℕ) : ℕ := ((step^[n]) [(1, 1)]).getD (n - 1) (0, 0) |>.1

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 805 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 75663 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 10440441 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1954144335 := by decide +kernel

/-- Conjecture (A396846 %C line 1): `a(n) ≡ 1 (mod 3)` iff `n` is a power of 3, otherwise `3 ∣ a(n)`.
Checked exactly for `n ≤ 1200`. -/
@[category research open, AMS 11]
theorem a_mod_three (n : ℕ) (hn : 1 ≤ n) :
    (a n % 3 = 1 ↔ ∃ k : ℕ, n = 3 ^ k) ∧ (¬ (∃ k : ℕ, n = 3 ^ k) → 3 ∣ a n) := by
  sorry

/-- Conjecture (A396846 %C line 2): `a(n) ≡ [1,7,5,7] (mod 8)` (period 4) for `n ≥ 1`. -/
@[category research solved, AMS 11]
theorem a_mod_eight (n : ℕ) (hn : 1 ≤ n) :
    a n % 8 = if n % 4 = 1 then 1 else if n % 4 = 3 then 5 else 7 := by
  sorry

end OeisA396846
