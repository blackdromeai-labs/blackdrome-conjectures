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
import Blackdrome.Statements.OEIS_A090049_1

namespace OeisA090049

lemma zeroRun_le (l : List ℕ) : ∀ c m, zeroRun l c m ≤ max (c + l.length) m := by
  induction l with
  | nil => intro c m; simp [zeroRun]
  | cons d l ih =>
    intro c m
    by_cases hd : d = 0
    · simp only [zeroRun, hd, if_true]
      have := ih (c + 1) m
      simp only [List.length_cons]
      omega
    · simp only [zeroRun, hd, if_false]
      have := ih 0 (max c m)
      simp only [List.length_cons]
      omega

lemma zeroRun_lt (l : List ℕ) (h : ∃ d ∈ l, d ≠ 0) :
    ∀ c m, zeroRun l c m ≤ max (c + l.length - 1) m := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    intro c m
    by_cases hd : d = 0
    · simp only [zeroRun, hd, if_true]
      have h' : ∃ d ∈ l, d ≠ 0 := by
        obtain ⟨e, he, hne⟩ := h
        rcases List.mem_cons.1 he with rfl | he
        · exact absurd hd hne
        · exact ⟨e, he, hne⟩
      have := ih h' (c + 1) m
      have hl : l.length ≠ 0 := by
        obtain ⟨e, he, _⟩ := h'
        exact List.length_pos_of_mem he |>.ne'
      simp only [List.length_cons]
      omega
    · simp only [zeroRun, hd, if_false]
      have := zeroRun_le l 0 (max c m)
      simp only [List.length_cons]
      omega

end OeisA090049

open OeisA090049 in
theorem solution : type_of% @_root_.OeisA090049.a_lt := by
  intro n k hn hk
  have hn3 : n ^ 3 ≠ 0 := by positivity
  simp only [a, hn.ne', if_false]
  have hlen : (Nat.digits 2 (n ^ 3)).length ≤ 3 * k := by
    rw [Nat.digits_length_le_iff (by norm_num)]
    calc n ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left hk (by norm_num)
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  have hne : Nat.digits 2 (n ^ 3) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hn3
  have hex : ∃ d ∈ Nat.digits 2 (n ^ 3), d ≠ 0 :=
    ⟨_, List.getLast_mem hne, Nat.getLast_digit_ne_zero 2 hn3⟩
  have := zeroRun_lt _ hex 0 0
  have hpos : 0 < (Nat.digits 2 (n ^ 3)).length := List.length_pos_of_ne_nil hne
  omega
