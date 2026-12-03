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
import Blackdrome.Statements.OEIS_A214074_1

theorem a_ne_three_of_dvd (n p : ℕ) (hp : p ≠ 1) (h2 : 3 ≡ 2 ^ n [MOD p]) (h3 : 3 ≡ 3 ^ n [MOD p]) :
    OeisA214074.a n ≠ 3 := by
  intro h
  unfold OeisA214074.a at h
  generalize hf : (List.range' 1 (2 ^ n)).find? _ = f at h
  cases f with
  | none => simp at h
  | some m =>
    simp only [Option.getD_some] at h
    subst h
    have hq := List.find?_some hf
    simp only [beq_iff_eq, Nat.cast_ofNat] at hq
    have d2 := (Nat.modEq_iff_dvd.mp h2)
    have d3 := (Nat.modEq_iff_dvd.mp h3)
    push_cast at d2 d3
    have := Int.dvd_gcd d2 d3
    rw [hq] at this
    exact hp (Nat.dvd_one.mp this)

theorem h2mod : 3 ≡ 2 ^ 3438721 [MOD 487891] := by decide +kernel
theorem h3mod : 3 ≡ 3 ^ 3438721 [MOD 487891] := by decide +kernel

theorem solution : ¬ (type_of% @_root_.OeisA214074.a_eq_three_iff) := by
  intro h
  have hn : (3438721 : ℕ) = 330 * 10421 - 209 := by norm_num
  exact a_ne_three_of_dvd 3438721 487891 (by norm_num) h2mod h3mod
    ((h 3438721 (by norm_num)).mpr ⟨10421, by norm_num, hn⟩)
