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
# Conjectures associated with A352408

A352408: a(n) = [x^(n+1)] (1 + x - x^2 C(x^3))^(n(2n+1)) / (n(2n+1)), C = Catalan g.f.: 0, 3, 105, 4521, 247509, 16743276, ...

*References:*
- [A352408](https://oeis.org/A352408)
-/

@[expose] public section

namespace OeisA352408

/-- Catalan numbers `1, 1, 2, 5, ...`. -/
def cat (k : ℕ) : ℕ := (2 * k).choose k / (k + 1)

/-- Product of truncated integer series (length `L`). -/
def mulZ (L : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range L).map (fun i => ∑ j ∈ Finset.range (i + 1), p.getD j 0 * q.getD (i - j) 0)

/-- The series `u(x) = x - x^2 C(x^3) = x - Sum_(k>=0) Cat(k) x^(3k+2)`, truncated to length `L`. -/
def uSer (L : ℕ) : List ℤ :=
  (List.range L).map (fun i => if i = 1 then 1 else if 2 ≤ i ∧ (i - 2) % 3 = 0 then -((cat ((i - 2) / 3) : ℕ) : ℤ) else 0)

/-- `[x^(n+1)] (1 + u(x))^(n(2n+1)) = Sum_(j=0..n+1) C(n(2n+1), j) [x^(n+1)] u(x)^j`. -/
def coefN (n : ℕ) : ℤ :=
  ((List.range (n + 2)).foldl (fun (st : List ℤ × ℤ) (j : ℕ) =>
    (mulZ (n + 2) st.1 (uSer (n + 2)), st.2 + ((n * (2 * n + 1)).choose j : ℤ) * st.1.getD (n + 1) 0))
    ((1 : ℤ) :: List.replicate (n + 1) 0, 0)).2

/-- A352408: `a(n) = [x^(n+1)] (1 + x - x^2 C(x^3))^(n(2n+1)) / (n(2n+1))` for `n >= 1`, where `C(x) = 1 + x C(x)^2` (offset 1). -/
def a (n : ℕ) : ℤ := coefN n / ((n * (2 * n + 1) : ℕ) : ℤ)

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 105 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4521 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 247509 := by decide +kernel

/-- Conjecture (A352408 %C line): all terms are divisible by 3 (this would prove the conjectures `G(x) = C(x^3) (mod 3)` for the g.f.
of A352409 mentioned there). Checked for `n <= 60` (work/q25.py). -/
@[category research solved, AMS 11]
theorem three_dvd (n : ℕ) (hn : 1 ≤ n) : 3 ∣ a n := by
  sorry

end OeisA352408
