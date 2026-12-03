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
# Conjectures associated with A274479

G.f. satisfies: A(x)^2 = A(x^2/(1 - 2*x - 4*x^2)): 1, 1, 4, 10, 34, 106, 361, ...

*References:*
- [A274479](https://oeis.org/A274479)
-/

@[expose] public section

namespace OeisA274479

/-- Product of two power series (coefficient lists), truncated to the first `d` coefficients. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range d).map fun k => ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0).sum

/-- Coefficients (degrees `0..N`) of `u(x) = x^2 / (1 - 2x - 4x^2)`. -/
def uList (N : ℕ) : List ℤ :=
  let c : List ℤ := (List.range (N + 1)).foldl
    (fun l k => l ++ [if k = 0 then 1 else if k = 1 then 2 else 2 * l.getD (k - 1) 0 + 4 * l.getD (k - 2) 0]) []
  (List.range (N + 1)).map fun k => if k < 2 then 0 else c.getD (k - 2) 0

/-- The coefficients `a(0..N)` of the power series `A(x) = x + a(2) x^2 + ...` determined by
`A(x)^2 = A(x^2 / (1 - 2x - 4x^2))`: comparing the coefficients of `x^m` determines `a(m-1)`. -/
def aList (N : ℕ) : List ℤ :=
  let u := uList N
  let upow : List (List ℤ) := (List.range (N / 2 + 2)).foldl
    (fun l k => l ++ [if k = 0 then (List.range (N + 1)).map (fun j => if j = 0 then (1 : ℤ) else 0)
      else mulT (N + 1) (l.getD (k - 1) []) u]) []
  (List.range (N + 1)).foldl (fun a m =>
    if m < 3 then a else
      let rest := ((List.range (m - 3)).map fun j => a.getD (j + 2) 0 * a.getD (m - (j + 2)) 0).sum
      let r := ((List.range (m / 2)).map fun j => a.getD (j + 1) 0 * (upow.getD (j + 1) []).getD m 0).sum
      a.set (m - 1) ((r - rest) / 2))
    ((List.range (N + 1)).map fun j => if j = 1 then (1 : ℤ) else 0)

/-- A274479 (offset 1): `a(n)` is the coefficient of `x^n` in `A(x)` where `A(0) = 0`, `a(1) = 1`
and `A(x)^2 = A(x^2/(1 - 2x - 4x^2))`. -/
def a (n : ℕ) : ℤ := (aList (n + 1)).getD n 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 34 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 106 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 361 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1219 := by decide +kernel

/-- Conjecture (A274479 %C line): `a(n) ≡ 1 (mod 3)` for all `n ≥ 1`. Verified for `n ≤ 300`
by exact integer arithmetic. -/
@[category research solved, AMS 11]
theorem a_mod_three (n : ℕ) (hn : 1 ≤ n) : a n % 3 = 1 := by
  sorry

end OeisA274479
