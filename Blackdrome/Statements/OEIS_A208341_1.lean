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
# Conjectures associated with A208341

Triangle read by rows, T(n,k) = hypergeometric_2F1([n-k+1, -k], [1], -1).

*References:*
- [A208341](https://oeis.org/A208341)
-/

@[expose] public section

namespace OeisA208341

/-- The triangle `T(n,k) = Σ_{i=0}^k 2^(k-i) * C(n-k,i) * C(k,i)` of A208341
(`T(n,k) = 2F1([n-k+1, -k]; [1]; -1)`), rows `n ≥ 0`, `0 ≤ k ≤ n`. -/
def T (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) * (n - k).choose i * k.choose i

@[category test, AMS 11]
theorem T_row3 : (List.range 4).map (T 3) = [1, 4, 8, 8] := by decide +kernel

@[category test, AMS 11]
theorem T_row4 : (List.range 5).map (T 4) = [1, 5, 13, 20, 16] := by decide +kernel

@[category test, AMS 11]
theorem T_row5 : (List.range 6).map (T 5) = [1, 6, 19, 38, 48, 32] := by decide +kernel

/-- Conjecture (Werner Schulte, Mar 20 2026, OEIS A208341 comments): `T(n,k) * 2^(n-2k) = T(n,n-k)`.
Stated for `2k ≤ n` (for `2k > n` it is the same identity with the roles of `k` and `n-k` swapped).
Checked for all `n < 200`. -/
@[category research solved, AMS 11]
theorem T_symm (n k : ℕ) (h : 2 * k ≤ n) : T n k * 2 ^ (n - 2 * k) = T n (n - k) := by
  sorry

end OeisA208341
