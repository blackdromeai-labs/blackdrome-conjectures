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
# Conjectures associated with A193438

Expansion of e.g.f. exp( Sum_{n>=0} x^(4*n+1)/(4*n+1) ): 1, 1, 1, 1, 1, 25, 145, 505, 1345, 43345, ...

*References:*
- [A193438](https://oeis.org/A193438)
-/

@[expose] public section

namespace OeisA193438

/-- A193438 via `A' = A / (1 - x^4)`, i.e. `a(n+1) = Sum_{k} C(n,4k) (4k)! a(n-4k)`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n / 4 + 1),
      if h : 4 * k.1 ≤ n then
        have : n - 4 * k.1 < n + 1 := by omega
        n.choose (4 * k.1) * (4 * k.1).factorial * a (n - 4 * k.1)
      else 0

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 25 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 145 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 505 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1345 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 43345 := by decide +kernel

/-- Conjecture (A193438 %C): `a(n)` is divisible by `p^floor(n/p)` for every prime `p ≡ 1 (mod 4)`
(checked `n ≤ 600`, all such `p < 600`; the entry states `p = 5`). -/
@[category research solved, AMS 11]
theorem a193438_dvd (p n : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : p ^ (n / p) ∣ a n := by
  sorry

end OeisA193438
