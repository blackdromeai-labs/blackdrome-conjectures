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
# Conjectures associated with A357558

A357558 (offset 0): a(n) = Sum_{k=0..n} (-1)^(n+k) k binomial(n,k) binomial(n+k,k)^2: 0, 4, 54, 648, 7500, ...

*References:*
- [A357558](https://oeis.org/A357558)
-/

@[expose] public section

namespace OeisA357558

/-- A357558 (offset 0): `a(n) = Sum_(k=0..n) (-1)^(n+k) * k * binomial(n,k) * binomial(n+k,k)^2`. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ (n + k) * (k : ℤ) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 54 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 648 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 7500 := by decide +kernel

/-- Conjecture (OEIS A357558): `a(p-1) == 0 (mod (p-1) p^4)` for all primes `p >= 5` (entry: checked up to 499; here up to 400). -/
@[category research solved, AMS 11]
theorem a_pred_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : ((p : ℤ) - 1) * (p : ℤ) ^ 4 ∣ a (p - 1) := by
  sorry

end OeisA357558
