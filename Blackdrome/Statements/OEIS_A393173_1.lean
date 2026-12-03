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
# Conjectures associated with A393173

G.f. A(x) satisfies [x^n] 1/(A(x) - n^2*x) = 0 for n >= 1.

*References:*
- [A393173](https://oeis.org/A393173)
-/

@[expose] public section

namespace OeisA393173

/-- One step of the coefficients of `1/C` for a series `C` given by its coefficient list:
`inv(m) = -∑_{k=1}^m C(k) inv(m-k)`, with `inv(0) = 1` (valid as `C(0) = 1`). -/
def invStep (C : List ℤ) (L : List ℤ) : List ℤ :=
  let m := L.length
  L ++ [-∑ k ∈ Finset.Icc 1 m, C.getD k 0 * L.getD (m - k) 0]

/-- State `[a(0), …, a(n-1)]`; one step appends `a(n)`. Writing `C = A - n^2·x` with the unknown `a(n)`
replaced by `0`, the condition `[x^n] 1/C = 0` is linear in `a(n)` with coefficient `-1`, so
`a(n) = [x^n] 1/C` computed with `a(n) := 0`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let C : List ℤ := (L ++ [0]).mapIdx (fun i c => if i = 1 then c - ((n : ℤ) ^ 2) else c)
  L ++ [(((invStep C)^[n]) [1]).getD n 0]

/-- A393173: `[x^n] 1/(A(x) - n^2·x) = 0` for `n ≥ 1`, `a(0) = 1`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 368 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 33591 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5229144 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1220168698 := by decide +kernel

/-- Conjecture (A393173 %C lines): for `n > 0`, `a(n)` is odd iff `n` is a power of 2, and
`a(n) ≡ 2 (mod 4)` iff `n/2` is a sum of two distinct powers of 2 (`n` even with `n/2` having exactly two
binary `1`s). Checked exactly for `n ≤ 80`. -/
@[category research solved, AMS 11]
theorem a_mod (n : ℕ) (hn : 0 < n) :
    (a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k) ∧
    (a n % 4 = 2 ↔ Even n ∧ (Nat.digits 2 (n / 2)).sum = 2) := by
  sorry

end OeisA393173
