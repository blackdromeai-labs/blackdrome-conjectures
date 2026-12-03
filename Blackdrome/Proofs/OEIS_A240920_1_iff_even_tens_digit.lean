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
import Blackdrome.Statements.OEIS_A240920_1

theorem bd_exists_iff_isSquare (p : ℕ) [NeZero p] :
    (∃ m : ℕ, p ∣ m ^ 2 + 5) ↔ IsSquare (-5 : ZMod p) := by
  constructor
  · rintro ⟨m, hm⟩
    have h : ((m ^ 2 + 5 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hm
    push_cast at h
    refine ⟨(m : ZMod p), ?_⟩
    linear_combination -h
  · rintro ⟨r, hr⟩
    refine ⟨r.val, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hr

theorem bd_arith (p : ℕ) (hodd : p % 2 = 1) (hmod5 : p % 5 ≠ 0) :
    (p / 10 % 10 % 2 = 0 ↔
      (p % 4 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4)) ∨ (p % 4 = 3 ∧ (p % 5 = 2 ∨ p % 5 = 3))) ∧
    (p % 4 = 1 ∨ p % 4 = 3) ∧ (p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) := by
  have e1 : p % 4 = p % 20 % 4 := by omega
  have e2 : p % 5 = p % 20 % 5 := by omega
  have e3 : p / 10 % 10 % 2 = p % 20 / 10 := by omega
  have e4 : p % 20 % 2 = 1 := by omega
  have e5 : p % 20 % 5 ≠ 0 := by omega
  have e6 : p % 20 < 20 := by omega
  rw [e1, e2, e3]
  generalize p % 20 = r at e4 e5 e6 ⊢
  interval_cases r <;> omega

theorem solution : type_of% @_root_.OeisA240920.iff_even_tens_digit := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    exact ⟨fun _ => by decide, fun _ => ⟨1, by norm_num⟩⟩
  by_cases h5 : p = 5
  · subst h5
    exact ⟨fun _ => by decide, fun _ => ⟨0, by norm_num⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hmod5 : p % 5 ≠ 0 := by
    intro h
    have : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this).symm
  have hne : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    push_cast at h
    rw [neg_eq_zero] at h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h')
  have key : (∃ m : ℕ, p ∣ m ^ 2 + 5) ↔ legendreSym p (-5) = 1 := by
    rw [bd_exists_iff_isSquare, legendreSym.eq_one_iff p hne]
    push_cast
    rfl
  have hmul : legendreSym p (-5) = ZMod.χ₄ p * legendreSym 5 (p % 5 : ℕ) := by
    have e : (-5 : ℤ) = (-1) * (5 : ℕ) := by norm_num
    rw [e, legendreSym.mul, legendreSym.at_neg_one h2,
      legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) h2]
    congr 1
    rw [legendreSym.mod 5 p]
    norm_num
  obtain ⟨harith, h4, h5'⟩ := bd_arith p hodd hmod5
  rw [key, hmul, Nat.even_iff, harith]
  have l1 : legendreSym 5 1 = 1 := by norm_num
  have l2 : legendreSym 5 2 = -1 := by norm_num
  have l3 : legendreSym 5 3 = -1 := by norm_num
  have l4 : legendreSym 5 4 = 1 := by norm_num
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    rcases h5' with h | h | h | h <;> simp [h4, h, l1, l2, l3, l4]
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    rcases h5' with h | h | h | h <;> simp [h4, h, l1, l2, l3, l4]
