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
# Conjectures associated with A262005

L.g.f.: log( Sum_{n>=0} x^n/n! * Product_{k=1..n} (k^5 + 1) ): 2, 62, 7862, 2727962, ...

*References:*
- [A262005](https://oeis.org/A262005)
-/

@[expose] public section

namespace OeisA262005

/-- `f n = Π_{k=1..n} (k^5+1)`. -/
def f (n : ℕ) : ℤ := ∏ k ∈ Finset.range n, (((k + 1 : ℕ) : ℤ) ^ 5 + 1)

/-- `l_aux n = [l n, l (n-1), ..., l 1]` where `l n = n! [x^n] log(Σ f(m) x^m/m!)` satisfies
`l n = f n - Σ_{1 ≤ k < n} C(n-1,k-1) l k f(n-k)`. -/
def lAux : ℕ → List ℤ
  | 0 => []
  | n + 1 => (f (n + 1) - ∑ k ∈ Finset.range n, (n.choose k : ℤ) * (lAux n).getD (n - 1 - k) 0 * f (n - k)) :: lAux n

/-- `a n = n [x^n] log(Σ_{m≥0} x^m/m! Π_{k≤m}(k^5+1))` (A262005, offset 1), `= l n / (n-1)!`. -/
def a (n : ℕ) : ℤ := ((lAux n).headD 0) / ((n - 1).factorial : ℤ)

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 62 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 7862 := by decide +kernel
@[category test, AMS 11]
theorem a_4 : a 4 = 2727962 := by decide +kernel

/-- Formula line of A262005: `a(n) == 2 (mod 60)` for `n ≥ 1` (conjecture; checked for `n ≤ 300`). -/
@[category research solved, AMS 11]
theorem a262005_mod_sixty (n : ℕ) (hn : 1 ≤ n) : a n % 60 = 2 := by
  sorry

end OeisA262005
