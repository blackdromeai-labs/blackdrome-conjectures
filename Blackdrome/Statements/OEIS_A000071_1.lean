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
# Conjectures associated with A000071

a(n) = Fibonacci(n) - 1.

*References:*
- [A000071](https://oeis.org/A000071)
-/

@[expose] public section

namespace OeisA000071

/-- `A000071`: `a(n) = Fibonacci(n) - 1`. -/
def a (n : ℕ) : ℕ := Nat.fib n - 1

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 54 := by decide +kernel

/-- Conjecture (Peter Bala, Dec 05 2022, OEIS A000071 comments): for every odd `k`, the sequence
`n ↦ a(k^n)` (`n ≥ 1`) is a strong divisibility sequence:
`gcd(a(k^n), a(k^m)) = a(k^gcd(n,m))`. Checked for `k ∈ {3,5,7,9,11,13,15,21}` and `k^n, k^m ≤ 40000`.
(It fails for even `k`, e.g. `k = 2`, `n = 1`, `m = 2`.) -/
@[category research solved, AMS 11]
theorem a_strong_divisibility (k : ℕ) (hk : Odd k) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.gcd (a (k ^ n)) (a (k ^ m)) = a (k ^ Nat.gcd n m) := by
  sorry

end OeisA000071
