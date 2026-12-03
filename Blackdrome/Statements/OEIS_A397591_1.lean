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
# Conjectures associated with A397591

G.f. A(x) satisfies [x^(n-1)] (1 - A(x))^n / (1 - n*x) = 0 for n > 1.

*References:*
- [A397591](https://oeis.org/A397591)
-/

@[expose] public section

namespace OeisA397591

/-- The list `[[x^0] B^e, …, [x^d] B^e]` for the coefficient list `B` with `B[0] = 1` (Miller recurrence, exact in `ℤ`). -/
def powList (B : List ℤ) (e : ℕ) (d : ℕ) : List ℤ :=
  (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]

/-- Given `L = [a(0), …, a(k-1)]` (`a(0) = 0`, `k ≥ 2`) append `a(k)`. With `m = k + 1` and `E = (m : ℤ)`, the condition is
`[x^k] (1 - A)^m / (1 - E x) = 0`. Here `a(k)` enters only through `-m a(k)` (from `(1-A)^m`; the factor `1/(1-Ex)`
only mixes it with higher powers), so with `a(k) = 0` and `c = [x^k] (1 - A)^m / (1 - E x) = ∑_j E^(k-j) [x^j] (1-A)^m`,
`a(k) = c / m`; for the `m^2` variant `E = m^2` while the linear coefficient is `E` again, giving `a(k) = c / E`. -/
def step (L : List ℤ) : List ℤ :=
  let k := L.length
  let m := k + 1
  let E : ℤ := (m : ℤ)
  let B : List ℤ := 1 :: ((L.drop 1).map (fun x => -x) ++ [0])
  let P := powList B (m) k
  L ++ [(∑ j ∈ Finset.range (k + 1), E ^ (k - j) * P.getD j 0) / E]

/-- A397591: `A(x) = ∑_{n ≥ 1} a(n) x^n` (`a(0) = 0`, `a(1) = 1`) with the stated coefficient condition. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [0, 1]).getD n 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 28 := by decide +kernel

/-- Conjecture (A397591 %C line, Paul D. Hanna): for `n > 3`, `a(n)` is odd iff `n = 2^k - 1` or `n = 2^k + 1` for some `k > 1`. Checked exactly for `n ≤ 100`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 3 < n) : a n % 2 = 1 ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  sorry

end OeisA397591
