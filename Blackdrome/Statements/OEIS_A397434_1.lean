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
# Conjectures associated with A397434

Number of monomials in the ANF (Zhegalkin polynomial over GF(2)) of the Boolean function that is 1 iff at least ceiling(n/2) of its n variables are 1.

*References:*
- [A397434](https://oeis.org/A397434)
-/

@[expose] public section

namespace OeisA397434

/-- A397434 (offset 1): the number of monomials in the algebraic normal form (over `GF(2)`) of the Boolean
function on `n` variables that is `1` iff at least `⌈n/2⌉` of the variables are `1`. As in the entry's
Python program: `a(n) = ∑_{d=1..n, (∑_{k<t} C(d,k)) odd} C(n,d)` with `t = ⌊(n+1)/2⌋`. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 n,
    if (∑ k ∈ Finset.range ((n + 1) / 2), d.choose k) % 2 = 1 then n.choose d else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 35 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 35 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 71 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 255 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 627 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 627 := by decide +kernel

/-- Conjecture (A397434 %F line): `a(n) = a(n+1)` if and only if `n ≡ 2 (mod 4)`.
Verified for `1 ≤ n < 5000` (the entry says `n ≤ 998`). -/
@[category research solved, AMS 5 11]
theorem a_eq_succ_iff (n : ℕ) (hn : 1 ≤ n) : a n = a (n + 1) ↔ n % 4 = 2 := by
  sorry

end OeisA397434
