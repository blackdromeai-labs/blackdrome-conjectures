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
# Conjectures associated with A004123

Number of generalized weak orders on n points: e.g.f. 1/(3-2*exp(x)), i.e. a(n) = Sum_k 2^k k! S(n,k).

*References:*
- [A004123](https://oeis.org/A004123)
-/

@[expose] public section

namespace OeisA004123

/-- Stirling numbers of the second kind `S(n, k)`. -/
def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

@[category test, AMS 11]
theorem S2_5_3 : S2 5 3 = 25 := by decide +kernel

/-- A004123: `a(n) = Σ_{k=0}^n 2^k k! S(n,k)` (e.g.f. `1/(3 - 2 e^x)`). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), 2 ^ k * k.factorial * S2 n k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 74 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 730 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 9002 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS A004123): for every positive integer `k`, the sequence `a(n) mod k` is
eventually periodic with period dividing `φ(k)`, i.e. there is `N` with
`a(n + φ(k)) ≡ a(n) (mod k)` for all `n ≥ N`. Verified for all `k ≤ 60` and `n ≤ 300`. -/
@[category research solved, AMS 11]
theorem a_eventually_periodic (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, a (n + Nat.totient k) ≡ a n [MOD k] := by
  sorry

end OeisA004123
