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
# Conjectures associated with A260667

a(n) = (1/n^2) * Sum_{k=0..n-1} (2k+1)*S(k,n)^2, S(k,x) = Sum_j C(k,j) C(x,j) C(x+j,j).

*References:*
- [A260667](https://oeis.org/A260667)
-/

@[expose] public section

namespace OeisA260667

/-- `S k x = Σ_{j=0}^k C(k,j) C(x,j) C(x+j,j)`. -/
def S (k x : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), k.choose j * x.choose j * (x + j).choose j

/-- `A260667`: `a(n) = (1/n²) Σ_{k=0}^{n-1} (2k+1) S(k,n)²` (offset 1). -/
def a (n : ℕ) : ℕ := (∑ k ∈ Finset.range n, (2 * k + 1) * S k n ^ 2) / n ^ 2

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 37 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1737 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 102501 := by decide +kernel

/-- Conjecture (Peter Bala, Aug 15 2022, OEIS A260667 comments): `a(p-1) ≡ 1 (mod p^3)` for all primes
`p ≥ 5`. Checked for all primes `5 ≤ p < 260`. -/
@[category research solved, AMS 11]
theorem a_pred_prime (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : a (p - 1) ≡ 1 [MOD p ^ 3] := by
  sorry

end OeisA260667
