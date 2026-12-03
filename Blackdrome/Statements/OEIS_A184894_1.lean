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
# Conjectures associated with A184894

a(n) = coefficient of x^(2n-1) in the n-th iteration of x+x^3: 1, 2, 9, 78, 1045, 19320, ...

*References:*
- [A184894](https://oeis.org/A184894)
-/

@[expose] public section

namespace OeisA184894

/-- Product of two power series (coefficient lists), truncated to the first `d` coefficients. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range d).map fun k => ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0).sum

/-- One application of `f(x) = x + x^3` to a power series, truncated to `d` coefficients. -/
def stepT (d : ℕ) (p : List ℤ) : List ℤ :=
  let c := mulT d (mulT d p p) p
  (List.range d).map fun k => p.getD k 0 + c.getD k 0

/-- A184894 (offset 1): the coefficient of `x^(2n-1)` in the `n`-th iterate of `x + x^3`
(computed with series truncated at degree `2n - 1`, which does not affect that coefficient).
`a 0` is a junk value. -/
def a (n : ℕ) : ℤ :=
  ((stepT (2 * n))^[n] ((List.range (2 * n)).map fun k => if k = 1 then 1 else 0)).getD (2 * n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 78 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1045 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 19320 := by decide +kernel

/-- Conjecture (A184894 %F line): `a(m) ≡ 0 (mod 3)` for every `m ≥ 1` except at `m = (3^n + 1)/2`,
`n ≥ 0`. Numerically the exceptional values `m = 1, 2, 5, 14, 41, 122` are the only `m ≤ 1500`
with `3 ∤ a(m)` except that `a(365)` and `a(1094)` (the cases `n = 6, 7`) are divisible by 3,
so the "exactly at `(3^n+1)/2`" part fails at `m = 365`. -/
@[category research solved, AMS 11]
theorem a_mod_three (m : ℕ) (hm : 1 ≤ m) :
    (3 : ℤ) ∣ a m ↔ ¬ ∃ n : ℕ, m = (3 ^ n + 1) / 2 := by
  sorry

end OeisA184894
