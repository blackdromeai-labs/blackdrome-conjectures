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
# Conjectures associated with A389536

G.f. A(x) satisfies A(x) = A(x^2 + 2*x^3) / x.

*References:*
- [A389536](https://oeis.org/A389536)
-/

@[expose] public section

namespace OeisA389536

/-- State: list `[a(1), …, a(m-1)]`; one step appends
`a(m) = ∑_k a(k) * binom(k, m+1-2k) * 2^(m+1-2k)` (coefficient of `x^(m+1)` in `A(x²+2x³)`). -/
def step (L : List ℕ) : List ℕ :=
  let m := L.length + 1
  L ++ [∑ k ∈ Finset.Icc 1 ((m + 1) / 2), L.getD (k - 1) 0 * Nat.choose k (m + 1 - 2 * k) * 2 ^ (m + 1 - 2 * k)]

/-- A389536: `A(x) = A(x² + 2x³) / x`, `a(1) = 1` (so `a(m) = [x^(m+1)] A(x²+2x³)`). We set `a 0 = 0`. -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else ((step^[n - 1]) [1]).getD (n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 32 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 80 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 202 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 356 := by decide +kernel

/-- Conjecture (A389536 %C line): for `n > 1`, `a(n) ≡ 2 (mod 4)` when `n = 2^k + 1` for some `k ≥ 0`,
otherwise `a(n)` is divisible by `4`. Checked exactly for `n ≤ 1500`. -/
@[category research solved, AMS 11]
theorem a_mod_four (n : ℕ) (hn : 1 < n) :
    (a n % 4 = 2 ↔ ∃ k : ℕ, n = 2 ^ k + 1) ∧ (¬ (∃ k : ℕ, n = 2 ^ k + 1) → a n % 4 = 0) := by
  sorry

end OeisA389536
