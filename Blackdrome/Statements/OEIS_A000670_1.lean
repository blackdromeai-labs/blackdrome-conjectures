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
# Conjectures associated with A000670

Fubini numbers: a(n) = Sum_{k=0..n} k! * StirlingS2(n,k).

*References:*
- [A000670](https://oeis.org/A000670)
-/

@[expose] public section

namespace OeisA000670

/-- Stirling numbers of the second kind `S(n, k)`. -/
def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

@[category test, AMS 11]
theorem S2_5_3 : S2 5 3 = 25 := by decide +kernel

/-- Fubini numbers: `a(n) = Σ_{k=0}^n k! S(n,k)` (A000670). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k.factorial * S2 n k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 75 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 541 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS A000670): for every positive integer `k`, the sequence `a(n) mod k` is
eventually periodic with period dividing `φ(k)`, i.e. there is `N` with
`a(n + φ(k)) ≡ a(n) (mod k)` for all `n ≥ N`. Verified for all `k ≤ 60` (with `N ≤ 5`) and `n ≤ 300`. -/
@[category research solved, AMS 11]
theorem a_eventually_periodic (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, a (n + Nat.totient k) ≡ a n [MOD k] := by
  sorry

end OeisA000670
