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
# Conjectures associated with A396093

G.f. A(x) = B(B(B(x))), the third iteration of B(x) = x/(1-x)^2.

*References:*
- [A396093](https://oeis.org/A396093)
-/

@[expose] public section

namespace OeisA396093

/-- A396093 (Manyama): `a(n) = ∑_{i=1}^n ∑_{j=1}^i j * binom(n+i-1, 2i-1) * binom(i+j-1, 2j-1)`; this is the
coefficient of `x^n` in `B(B(B(x)))` with `B(x) = x/(1-x)^2`. We set `a 0 = 0`. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, j * Nat.choose (n + i - 1) (2 * i - 1) * Nat.choose (i + j - 1) (2 * j - 1)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 33 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 174 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 892 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 4480 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 22149 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 108144 := by decide +kernel

/-- Conjecture (A396093 %C line), first part: `a(2n)` is even for `n ≥ 1`. Checked for `n ≤ 30000`
(via the order-8 linear recurrence listed in the entry). -/
@[category research solved, AMS 11]
theorem a_even_index (n : ℕ) (hn : 1 ≤ n) : 2 ∣ a (2 * n) := by
  sorry

/-- Conjecture (A396093 %C line), second part: for `n ≥ 1`, `a(2n-1)` is even iff `n = 5k - 2` for some `k ≥ 1`. -/
@[category research solved, AMS 11]
theorem a_odd_index (n : ℕ) (hn : 1 ≤ n) : 2 ∣ a (2 * n - 1) ↔ ∃ k : ℕ, 1 ≤ k ∧ n + 2 = 5 * k := by
  sorry

end OeisA396093
