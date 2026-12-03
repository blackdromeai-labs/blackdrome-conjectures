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
import Blackdrome.Statements.OEIS_A104863_2

open OeisA104863

theorem bd_step (n x y r : ℕ) (hx : a (n + 2) = x) (hy : a (n + 1) = y)
    (h : r * r ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < (r + 1) * (r + 1)) : a (n + 3) = r := by
  have e : a (n + 3) = Nat.sqrt (a (n + 2) ^ 2 + a (n + 1) ^ 2) := by
    rw [a]
  rw [e, hx, hy]
  exact (Nat.eq_sqrt.mpr h).symm

theorem bd_a33 : a 33 = 43873 := by
  have step := bd_step
  have h1 : a 1 = 10 := by rw [a]
  have h2 : a 2 = 30 := by rw [a]
  have h3 : a 3 = 31 := step 0 _ _ _ h2 h1 (by norm_num)
  have h4 : a 4 = 43 := step 1 _ _ _ h3 h2 (by norm_num)
  have h5 : a 5 = 53 := step 2 _ _ _ h4 h3 (by norm_num)
  have h6 : a 6 = 68 := step 3 _ _ _ h5 h4 (by norm_num)
  have h7 : a 7 = 86 := step 4 _ _ _ h6 h5 (by norm_num)
  have h8 : a 8 = 109 := step 5 _ _ _ h7 h6 (by norm_num)
  have h9 : a 9 = 138 := step 6 _ _ _ h8 h7 (by norm_num)
  have h10 : a 10 = 175 := step 7 _ _ _ h9 h8 (by norm_num)
  have h11 : a 11 = 222 := step 8 _ _ _ h10 h9 (by norm_num)
  have h12 : a 12 = 282 := step 9 _ _ _ h11 h10 (by norm_num)
  have h13 : a 13 = 358 := step 10 _ _ _ h12 h11 (by norm_num)
  have h14 : a 14 = 455 := step 11 _ _ _ h13 h12 (by norm_num)
  have h15 : a 15 = 578 := step 12 _ _ _ h14 h13 (by norm_num)
  have h16 : a 16 = 735 := step 13 _ _ _ h15 h14 (by norm_num)
  have h17 : a 17 = 935 := step 14 _ _ _ h16 h15 (by norm_num)
  have h18 : a 18 = 1189 := step 15 _ _ _ h17 h16 (by norm_num)
  have h19 : a 19 = 1512 := step 16 _ _ _ h18 h17 (by norm_num)
  have h20 : a 20 = 1923 := step 17 _ _ _ h19 h18 (by norm_num)
  have h21 : a 21 = 2446 := step 18 _ _ _ h20 h19 (by norm_num)
  have h22 : a 22 = 3111 := step 19 _ _ _ h21 h20 (by norm_num)
  have h23 : a 23 = 3957 := step 20 _ _ _ h22 h21 (by norm_num)
  have h24 : a 24 = 5033 := step 21 _ _ _ h23 h22 (by norm_num)
  have h25 : a 25 = 6402 := step 22 _ _ _ h24 h23 (by norm_num)
  have h26 : a 26 = 8143 := step 23 _ _ _ h25 h24 (by norm_num)
  have h27 : a 27 = 10358 := step 24 _ _ _ h26 h25 (by norm_num)
  have h28 : a 28 = 13175 := step 25 _ _ _ h27 h26 (by norm_num)
  have h29 : a 29 = 16759 := step 26 _ _ _ h28 h27 (by norm_num)
  have h30 : a 30 = 21317 := step 27 _ _ _ h29 h28 (by norm_num)
  have h31 : a 31 = 27116 := step 28 _ _ _ h30 h29 (by norm_num)
  have h32 : a 32 = 34491 := step 29 _ _ _ h31 h30 (by norm_num)
  have h33 : a 33 = 43873 := step 30 _ _ _ h32 h31 (by norm_num)
  exact h33

theorem solution : ¬ (type_of% @_root_.OeisA104863.a_closed) := by
  intro H
  have h := (H 16 (by norm_num)).1
  rw [bd_a33] at h
  have f16 : Nat.fib 16 = 987 := by decide
  have f17 : Nat.fib 17 = 1597 := by decide
  rw [show 16 + 1 = 17 from rfl, f16, f17] at h
  norm_num at h
