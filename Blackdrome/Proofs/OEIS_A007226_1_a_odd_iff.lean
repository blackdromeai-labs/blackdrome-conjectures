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
import Blackdrome.Statements.OEIS_A007226_1

namespace BdrA007226

theorem land_decomp (m n : ℕ) : m &&& n = 2 * ((m / 2) &&& (n / 2)) + (m % 2) * (n % 2) := by
  have h1 : (m &&& n) / 2 = m / 2 &&& n / 2 := Nat.and_div_two
  have h2 : (m &&& n) % 2 = m % 2 * (n % 2) := by
    have := Nat.testBit_land m n 0
    simp only [Nat.testBit_zero] at this
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;>
    rcases Nat.mod_two_eq_zero_or_one (m &&& n) with h'' | h'' <;>
    simp [h, h', h''] at this ⊢
  omega

theorem land_zero_iff (m n : ℕ) : m &&& n = 0 ↔ (m % 2) * (n % 2) = 0 ∧ (m / 2) &&& (n / 2) = 0 := by
  rw [land_decomp]; omega

theorem odd_choose_iff : ∀ s a b : ℕ, a + b = s → (Odd (Nat.choose (a + b) a) ↔ a &&& b = 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a b hs
  have hL := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (a + b) a 2 ⟨Nat.prime_two⟩
  unfold Nat.ModEq at hL
  rw [Nat.odd_iff, hL, land_zero_iff]
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp
  have hlt : a / 2 + b / 2 < s := by omega
  have hq : (a + b) / 2 = a / 2 + b / 2 + (a % 2) * (b % 2) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h'] <;> omega
  have IH := ih _ hlt (a / 2) (b / 2) rfl
  rw [Nat.odd_iff] at IH
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one b with h' | h'
  · have hr : (a + b) % 2 = 0 := by omega
    rw [hr, h, hq, h, h']; simp [IH]
  · have hr : (a + b) % 2 = 1 := by omega
    rw [hr, h, hq, h, h']; simp [IH]
  · have hr : (a + b) % 2 = 1 := by omega
    rw [hr, h, hq, h, h']; simp [IH]
  · have hr : (a + b) % 2 = 0 := by omega
    rw [hr, h, h']; simp

theorem land_ne (x : ℕ) (hx : 1 ≤ x) : x &&& (2 * x - 1) ≠ 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  rw [Ne, land_zero_iff]
  rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
  · have hy : 1 ≤ y := by omega
    have h3 : (2 * (2 * y) - 1) / 2 = 2 * y - 1 := by omega
    have h4 : 2 * y / 2 = y := by omega
    rw [h3, h4]
    have := ih y (by omega) hy
    tauto
  · have h5 : (2 * y + 1) % 2 = 1 := by omega
    have h6 : (2 * (2 * y + 1) - 1) % 2 = 1 := by omega
    rw [h5, h6]; simp

theorem bit_cond (n : ℕ) (hn : 1 ≤ n) :
    (n + 1) &&& (2 * n - 1) = 0 ↔ n % 4 = 1 ∧ ((n / 4) &&& (n / 2)) = 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [land_zero_iff]
    have h5 : (2 * m + 1) % 2 = 1 := by omega
    have h6 : (2 * (2 * m) - 1) % 2 = 1 := by omega
    rw [h5, h6]; simp; omega
  · rw [land_zero_iff]
    have h5 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h6 : (2 * (2 * m + 1) - 1) / 2 = 2 * m := by omega
    have h7 : (2 * (2 * m + 1) - 1) % 2 = 1 := by omega
    rw [h5, h6, h7, land_zero_iff]
    have h8 : 2 * m % 2 = 0 := by omega
    have h9 : 2 * m / 2 = m := by omega
    rw [h8, h9]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : (2 * (2 * k) + 1) / 4 = k := by omega
      have e3 : (2 * (2 * k) + 1) / 2 = 2 * k := by omega
      rw [e1, e2, e3]
      constructor
      · rintro ⟨-, -, h⟩; exact ⟨by omega, h⟩
      · rintro ⟨-, h⟩; exact ⟨by omega, by omega, h⟩
    · have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have e2 : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
      rw [e1, e2]
      have := land_ne (k + 1) (by omega)
      constructor
      · rintro ⟨-, -, h⟩; exact absurd h this
      · rintro ⟨h, -⟩; omega

end BdrA007226

theorem solution : type_of% @_root_.OeisA007226.a_odd_iff := by
  intro n
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; decide +kernel
  set C := Nat.choose (3 * n) n with hC
  set D := Nat.choose (3 * n) (n + 1) with hDdef
  have key : D * (n + 1) = C * (3 * n - n) := Nat.choose_succ_right_eq (3 * n) n
  have key' : D * (n + 1) = C * (2 * n) := by rw [key]; congr 1; omega
  have hD : D ≤ 2 * C := by
    by_contra hc
    replace hc := Nat.lt_of_not_le hc
    have : 2 * C * (n + 1) < D * (n + 1) := Nat.mul_lt_mul_of_pos_right hc (by omega)
    nlinarith
  have ha : OeisA007226.a n = 2 * C - D := by
    unfold OeisA007226.a
    apply Nat.div_eq_of_eq_mul_left (by omega)
    zify [hD] at key' ⊢
    linear_combination key'
  rw [ha, ← BdrA007226.bit_cond n hn]
  have hsplit : 3 * n = (n + 1) + (2 * n - 1) := by omega
  have hodd := BdrA007226.odd_choose_iff _ (n + 1) (2 * n - 1) rfl
  rw [← hsplit] at hodd
  rw [← hodd, Nat.odd_iff, Nat.odd_iff]
  omega
