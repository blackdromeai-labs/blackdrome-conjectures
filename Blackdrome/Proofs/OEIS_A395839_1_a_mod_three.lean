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
import Blackdrome.Statements.OEIS_A395839_1

namespace BdrA395839Sol

open OeisA395839

lemma luc (N K r s q t c : ℕ) (h1 : N % 3 = r) (h2 : K % 3 = s) (h3 : N / 3 = q)
    (h4 : K / 3 = t) (hc : r.choose s = c) :
    ((N.choose K : ℕ) : ℤ) % 3 = ((c : ℕ) : ℤ) * ((q.choose t : ℕ) : ℤ) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := N) (k := K)
  rw [h1, h2, h3, h4, hc] at h
  unfold Nat.ModEq at h
  generalize N.choose K = u at *
  generalize q.choose t = v at *
  have : ((c * v : ℕ) : ℤ) = (c : ℤ) * (v : ℤ) := by push_cast; ring
  rw [← this]
  omega

lemma cat_eq (m : ℕ) :
    cat m = (((2 * m).choose m : ℕ) : ℤ) - (((2 * m).choose (m + 1) : ℕ) : ℤ) := by
  have h1 := Nat.choose_succ_right_eq (2 * m) m
  have h2 : 2 * m - m = m := by omega
  rw [h2] at h1
  have h1' : (((2 * m).choose (m + 1) : ℕ) : ℤ) * ((m : ℤ) + 1)
      = (((2 * m).choose m : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast h1
  unfold cat
  rw [Int.natCast_div]
  apply Int.ediv_eq_of_eq_mul_left
  · positivity
  · push_cast
    linear_combination h1'

theorem main (n : ℕ) :
    a (3 * n + 1) ≡ cat n [ZMOD 3] ∧ (3 : ℤ) ∣ a (3 * n) ∧ (3 : ℤ) ∣ a (3 * n + 2) := by
  have e1 : a (3 * n + 1) = 10 * cat (3 * n + 2) - cat (3 * n + 1) := rfl
  have e0 : a (3 * n) = 10 * cat (3 * n + 1) - cat (3 * n) := rfl
  have e2 : a (3 * n + 2) = 10 * cat (3 * n + 3) - cat (3 * n + 2) := rfl
  have c0 := cat_eq (3 * n)
  have c1 := cat_eq (3 * n + 1)
  have c2 := cat_eq (3 * n + 2)
  have c3 := cat_eq (3 * n + 3)
  have cn := cat_eq n
  have P1 : (((2 * n + 1).choose (n + 1) : ℕ) : ℤ)
      = (((2 * n).choose n : ℕ) : ℤ) + (((2 * n).choose (n + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (2 * n) n
  have S : (((2 * n + 1).choose (n + 1) : ℕ) : ℤ) = (((2 * n + 1).choose n : ℕ) : ℤ) := by
    exact_mod_cast Nat.choose_symm_half n
  have P2 : (((2 * n + 1 + 1).choose (n + 1) : ℕ) : ℤ)
      = (((2 * n + 1).choose n : ℕ) : ℤ) + (((2 * n + 1).choose (n + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' (2 * n + 1) n

  have L00 := luc (2 * (3 * n)) (3 * n) 0 0 (2 * n) n 1
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have L01 := luc (2 * (3 * n)) (3 * n + 1) 0 1 (2 * n) n 0
    (by omega) (by omega) (by omega) (by omega) (by decide)

  have L10 := luc (2 * (3 * n + 1)) (3 * n + 1) 2 1 (2 * n) n 2
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have L11 := luc (2 * (3 * n + 1)) (3 * n + 1 + 1) 2 2 (2 * n) n 1
    (by omega) (by omega) (by omega) (by omega) (by decide)

  have L20 := luc (2 * (3 * n + 2)) (3 * n + 2) 1 2 (2 * n + 1) n 0
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have L21 := luc (2 * (3 * n + 2)) (3 * n + 2 + 1) 1 0 (2 * n + 1) (n + 1) 1
    (by omega) (by omega) (by omega) (by omega) (by decide)

  have L30 := luc (2 * (3 * n + 3)) (3 * n + 3) 0 0 (2 * n + 1 + 1) (n + 1) 1
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have L31 := luc (2 * (3 * n + 3)) (3 * n + 3 + 1) 0 1 (2 * n + 1 + 1) (n + 1) 0
    (by omega) (by omega) (by omega) (by omega) (by decide)
  push_cast at L00 L01 L10 L11 L20 L21 L30 L31
  rw [e1, e0, e2, c0, c1, c2, c3, cn]
  unfold Int.ModEq
  refine ⟨?_, ?_, ?_⟩ <;> omega

end BdrA395839Sol

theorem solution : type_of% @_root_.OeisA395839.a_mod_three := by
  intro n
  exact BdrA395839Sol.main n
