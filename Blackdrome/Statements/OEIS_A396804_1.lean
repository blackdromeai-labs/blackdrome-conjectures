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
# Conjectures associated with A396804

A396804: E.g.f. A(x) = x exp(A^4(x)), where A^4 is the 4-th compositional iterate of A: 1, 2, 27, 820, 41005, 2933046, ...

*References:*
- [A396804](https://oeis.org/A396804)
-/

@[expose] public section

namespace OeisA396804

/-- The iterate index `l` in `A(x) = x exp(A^l(x))`. -/
def ell : ℕ := 4

/-- Manyama's recurrence (A396803/A396806 %F): `a(n,k) = n! [x^n] A^k(x)` (`A^k` the `k`-th iterate of `A`) satisfies `a(1,k) = 1` and
`a(n,k) = (1/(n-1)) Sum_(i=1..n-1) i C(n,i) a(n-i,k) Sum_(j=1..k) a(i, j+l-1)`. The table `T[n][k]` for `1 <= n <= N`, `0 <= k <= K`
(entries beyond `K` are read as `0`, harmless for the range that is needed). -/
def tab (K N : ℕ) : List (List ℕ) :=
  (List.range (N - 1)).foldl (fun (T : List (List ℕ)) (i : ℕ) =>
    T ++ [(List.range (K + 1)).map (fun k =>
      (∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * ((T[i + 2 - s]!).getD k 0) *
        (∑ j ∈ Finset.Icc 1 k, (T[s]!).getD (j + ell - 1) 0)) / (i + 1))]) [[], List.replicate (K + 1) 1]

/-- A396804: `a(n) = n! [x^n] A(x)` where `A(x) = x exp(A^4(x))` with `l = 4`. -/
def a (n : ℕ) : ℕ := ((tab (ell + (n - 1) * (ell - 1) + 2) n)[n]!).getD 1 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 27 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 820 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 41005 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A396804 %C line): `a(n)` is odd if and only if `n` is odd (`n >= 1`). Checked for `n <= 45` (work/q21.py). -/
@[category research open, AMS 11]
theorem odd_iff (n : ℕ) (hn : 1 ≤ n) : Odd (a n) ↔ Odd n := by
  sorry

/-- Conjecture (Paul D. Hanna, A396804 %C line): `a(n) == [1,2,3,0] (repeating) (mod 4)`, i.e. `a(n) == n (mod 4)` for `n >= 1`
(this implies the parity statement). Checked for `n <= 45` (work/q21.py). -/
@[category research open, AMS 11]
theorem mod_four (n : ℕ) (hn : 1 ≤ n) : a n ≡ n [MOD 4] := by
  sorry

/-- Conjecture (Paul D. Hanna, A396804 %C line): `a(n)` is never congruent to `3` modulo `5`. Checked for `n <= 45`. -/
@[category research open, AMS 11]
theorem not_three_mod_five (n : ℕ) (hn : 1 ≤ n) : ¬ a n ≡ 3 [MOD 5] := by
  sorry

/-- Conjecture (Danial Asaria, A396804 %C line, Jul 26 2026; corrected form of Hanna's mod 3 conjecture, which fails at `n = 5`):
`a(n) == [1,2,0,1,1,0] (repeating) (mod 3)` for `n >= 1`. Verified through `n = 201` by Asaria; checked here for `n <= 45`. -/
@[category research solved, AMS 11]
theorem mod_three (n : ℕ) (hn : 1 ≤ n) :
    a n % 3 = [1, 2, 0, 1, 1, 0][(n - 1) % 6]! := by
  sorry

end OeisA396804
