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
# Conjectures associated with A396806

A396806: E.g.f. A(x) = x exp(A^6(x)), where A^6 is the 6-th compositional iterate of A: 1, 2, 39, 1804, 139625, 15563526, ...

*References:*
- [A396806](https://oeis.org/A396806)
-/

@[expose] public section

namespace OeisA396806

/-- The iterate index `l` in `A(x) = x exp(A^l(x))`. -/
def ell : ℕ := 6

/-- Manyama's recurrence (A396803/A396806 %F): `a(n,k) = n! [x^n] A^k(x)` (`A^k` the `k`-th iterate of `A`) satisfies `a(1,k) = 1` and
`a(n,k) = (1/(n-1)) Sum_(i=1..n-1) i C(n,i) a(n-i,k) Sum_(j=1..k) a(i, j+l-1)`. The table `T[n][k]` for `1 <= n <= N`, `0 <= k <= K`
(entries beyond `K` are read as `0`, harmless for the range that is needed). -/
def tab (K N : ℕ) : List (List ℕ) :=
  (List.range (N - 1)).foldl (fun (T : List (List ℕ)) (i : ℕ) =>
    T ++ [(List.range (K + 1)).map (fun k =>
      (∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * ((T[i + 2 - s]!).getD k 0) *
        (∑ j ∈ Finset.Icc 1 k, (T[s]!).getD (j + ell - 1) 0)) / (i + 1))]) [[], List.replicate (K + 1) 1]

/-- A396806: `a(n) = n! [x^n] A(x)` where `A(x) = x exp(A^6(x))` with `l = 6`. -/
def a (n : ℕ) : ℕ := ((tab (ell + (n - 1) * (ell - 1) + 2) n)[n]!).getD 1 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 39 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1804 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 139625 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A396806 %C line): `a(n)` is odd if and only if `n` is odd (`n >= 1`). Checked for `n <= 50` (work/q20.py). -/
@[category research open, AMS 11]
theorem odd_iff (n : ℕ) (hn : 1 ≤ n) : Odd (a n) ↔ Odd n := by
  sorry

/-- Conjecture (Paul D. Hanna, A396806 %C line): `a(n) == [1,2,0] (repeating) (mod 3)` for `n >= 1`, i.e. `a(n) == n (mod 3)`.
Checked for `n <= 50`. -/
@[category research open, AMS 11]
theorem mod_three (n : ℕ) (hn : 1 ≤ n) : a n ≡ n [MOD 3] := by
  sorry

/-- Conjecture (Paul D. Hanna, A396806 %C line): `a(n) == [1,2,3,4,5,0] (repeating) (mod 6)` for `n >= 1`, i.e. `a(n) == n (mod 6)`
(this implies the previous two). Checked for `n <= 50` (work/q20.py). -/
@[category research solved, AMS 11]
theorem mod_six (n : ℕ) (hn : 1 ≤ n) : a n ≡ n [MOD 6] := by
  sorry

end OeisA396806
