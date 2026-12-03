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
# Conjectures associated with A261594

G.f.: sqrt( Sum_{n>=0} x^n * Sum_{k=0..n} C(n,k) * 2^(k*(k-1)) ): 1, 1, 3, 37, 2149, 532611, ...

*References:*
- [A261594](https://oeis.org/A261594)
-/

@[expose] public section

namespace OeisA261594

/-- `b n = Σ_{k=0}^n C(n,k) 2^(k(k-1))` (A135756), the coefficients of the square of the g.f. -/
def b (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * 2 ^ (k * (k - 1))

/-- `aux n = [a n, ..., a 0]` where `A(x)^2 = Σ b n x^n`, `a 0 = 1`:
`a (n+1) = (b (n+1) - Σ_{i=1..n} a i * a (n+1-i)) / 2`. -/
def aux : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => ((b (n + 1) - ∑ i ∈ Finset.range n, (aux n).getD (n - (i + 1)) 0 * (aux n).getD (n - (n - i)) 0) / 2) :: aux n

/-- `a n = [x^n] sqrt(Σ_{m≥0} x^m Σ_{k≤m} C(m,k) 2^(k(k-1)))` (A261594). -/
def a (n : ℕ) : ℤ := (aux n).headD 0

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 37 := by decide +kernel
@[category test, AMS 11]
theorem a_4 : a 4 = 2149 := by decide +kernel
@[category test, AMS 11]
theorem a_5 : a 5 = 532611 := by decide +kernel

/-- Comment of A261594: `a(k) ≡ 1 (mod 3)` iff `k = 9 m' + d` with `d ∈ {0,1,3,4}` and `m'` having no digit `2`
in base 3 (i.e. `m'` in A005836), and `a(k) ≡ 0 (mod 3)` otherwise (conjecture; checked `k ≤ 60`). -/
@[category research solved, AMS 11]
theorem a261594_mod_three (k : ℕ) :
    a k % 3 = if (Nat.digits 3 (k / 9)).all (· ≠ 2) ∧ k % 9 ∈ [0, 1, 3, 4] then 1 else 0 := by
  sorry

end OeisA261594
