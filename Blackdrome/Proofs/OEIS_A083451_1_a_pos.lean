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
import Blackdrome.Statements.OEIS_A083451_1

namespace OeisA083451Sol

open OeisA083451

theorem cat_ge (n k : ℕ) :
    n * 10 ^ ((Nat.digits 10 n).length * k) ≤ cat n (k + 1) := by
  induction k with
  | zero => simp [cat]
  | succ k ih =>
    rw [show cat n (k + 1 + 1) = cat n (k + 1) * 10 ^ (Nat.digits 10 n).length + n from rfl]
    rw [Nat.mul_succ, pow_add, ← mul_assoc]
    have := Nat.mul_le_mul_right (10 ^ (Nat.digits 10 n).length) ih
    omega

end OeisA083451Sol

theorem solution : type_of% @_root_.OeisA083451.a_pos := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  set d := (Nat.digits 10 (m + 1)).length with hd
  have hlt : m + 1 < 10 ^ d := Nat.lt_base_pow_length_digits (by norm_num)
  have h1 := OeisA083451Sol.cat_ge (m + 1) m
  have h2 : (m + 1) ^ m < (10 ^ d) ^ m := Nat.pow_lt_pow_left hlt hm
  have h3 : (m + 1) ^ (m + 1) < OeisA083451.cat (m + 1) (m + 1) := by
    rw [pow_succ, mul_comm]
    calc (m + 1) * (m + 1) ^ m < (m + 1) * (10 ^ d) ^ m :=
          Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = (m + 1) * 10 ^ (d * m) := by rw [← pow_mul]
      _ ≤ _ := h1
  unfold OeisA083451.a
  have : ((m + 1 : ℕ) : ℤ) ^ (m + 1) < (OeisA083451.cat (m + 1) (m + 1) : ℤ) := by
    exact_mod_cast h3
  linarith
