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
# Conjectures associated with A394757

Numbers k in A014574 (averages of twin prime pairs) such that gcd(k, sigma(k)) is prime.

*References:*
- [A394757](https://oeis.org/A394757)
-/

@[expose] public section

namespace OeisA394757

/-- `sigma1 n` is the sum of the divisors of `n` (A000203). -/
def sigma1 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- `IsTerm k`: `k` is the average of a twin prime pair (`k - 1` and `k + 1` both prime, A014574) and
`gcd(k, σ(k))` is prime. These `k` are the terms of A394757: `18, 72, 1152, 4050, 5652, ...`. -/
def IsTerm (k : ℕ) : Prop := (k - 1).Prime ∧ (k + 1).Prime ∧ (Nat.gcd k (sigma1 k)).Prime

@[category test, AMS 11]
theorem isTerm_18 : IsTerm 18 := by unfold IsTerm sigma1; decide +kernel
@[category test, AMS 11]
theorem isTerm_72 : IsTerm 72 := by unfold IsTerm sigma1; decide +kernel
@[category test, AMS 11]
theorem not_isTerm_12 : ¬ IsTerm 12 := by unfold IsTerm sigma1; decide +kernel

/-- Conjecture (A394757 %C lines): every term is divisible by `18`, and `gcd(k, σ(k)) ∈ {2, 3}`.
Verified for all twin-prime averages `k ≤ 2·10^9` (20492 terms). -/
@[category research solved, AMS 11]
theorem isTerm_dvd (k : ℕ) (hk : IsTerm k) :
    18 ∣ k ∧ (Nat.gcd k (sigma1 k) = 2 ∨ Nat.gcd k (sigma1 k) = 3) := by
  sorry

end OeisA394757
