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
import Blackdrome.Statements.OEIS_A000139_1

namespace BdrA000139

def S (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma S_zero : S 0 = 0 := by simp [S]

lemma S_eq (n : ℕ) : S n = n % 2 + S (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  · unfold S
    rw [Nat.digits_def' (by norm_num) hn]
    simp

lemma S_two (m : ℕ) : S (2 * m) = S m := by
  rw [S_eq, show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega, zero_add]

lemma S_two_one (m : ℕ) : S (2 * m + 1) = S m + 1 := by
  rw [S_eq, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega]; ring

lemma land_zero_iff (x y : ℕ) :
    x &&& y = 0 ↔ (x % 2 = 0 ∨ y % 2 = 0) ∧ (x / 2 &&& y / 2) = 0 := by
  have h := Nat.div_add_mod (x &&& y) 2
  rw [Nat.and_div_two] at h
  have hm := @Nat.and_mod_two_eq_one x y
  have h2 : (x &&& y) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hc : x % 2 = 1 ∧ y % 2 = 1
  · have := hm.2 hc
    constructor
    · intro h0; omega
    · rintro ⟨h1 | h1, _⟩ <;> omega
  · have : (x &&& y) % 2 = 0 := by
      by_contra hne; exact hc (hm.1 (by omega))
    constructor
    · intro h0; refine ⟨by omega, by omega⟩
    · rintro ⟨_, h1⟩; omega

lemma key (n : ℕ) : ∀ a b, a + b ≤ n →
    S (a + b) ≤ S a + S b ∧ S (a + b + 1) ≤ S a + S b + 1 ∧
      (S (a + b) = S a + S b ↔ a &&& b = 0) := by
  induction n with
  | zero =>
    intro a b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have : S 1 = 1 := by simp [S]
    simp [S_zero, this]
  | succ n ih =>
    intro a b hab
    rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩
    ·
      by_cases h0 : a' = 0 ∧ b' = 0
      · obtain ⟨rfl, rfl⟩ := h0
        have : S 1 = 1 := by simp [S]
        simp [S_zero, this]
      obtain ⟨h1, h2, h3⟩ := ih a' b' (by omega)
      rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring, S_two, S_two, S_two,
        S_two_one, land_zero_iff]
      simp only [show 2 * a' / 2 = a' by omega, show 2 * b' / 2 = b' by omega,
        show 2 * a' % 2 = 0 by omega, true_or, true_and]
      exact ⟨h1, by omega, h3⟩
    ·
      obtain ⟨h1, h2, h3⟩ := ih a' b' (by omega)
      rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring,
        show 2 * (a' + b') + 1 + 1 = 2 * (a' + b' + 1) by ring,
        S_two, S_two, S_two_one, S_two_one, land_zero_iff]
      simp only [show 2 * a' / 2 = a' by omega, show (2 * b' + 1) / 2 = b' by omega,
        show 2 * a' % 2 = 0 by omega, true_or, true_and]
      refine ⟨by omega, by omega, ?_⟩
      rw [← h3]; omega
    ·
      obtain ⟨h1, h2, h3⟩ := ih a' b' (by omega)
      rw [show 2 * a' + 1 + 2 * b' = 2 * (a' + b') + 1 by ring,
        show 2 * (a' + b') + 1 + 1 = 2 * (a' + b' + 1) by ring,
        S_two, S_two, S_two_one, S_two_one, land_zero_iff]
      simp only [show 2 * b' / 2 = b' by omega, show (2 * a' + 1) / 2 = a' by omega,
        show 2 * b' % 2 = 0 by omega, or_true, true_and]
      refine ⟨by omega, by omega, ?_⟩
      rw [← h3]; omega
    ·
      obtain ⟨h1, h2, h3⟩ := ih a' b' (by omega)
      rw [show 2 * a' + 1 + (2 * b' + 1) = 2 * (a' + b' + 1) by ring,
        show 2 * (a' + b' + 1) + 1 = 2 * (a' + b' + 1) + 1 by ring,
        S_two, S_two_one, S_two_one, S_two_one, land_zero_iff]
      simp only [show (2 * b' + 1) % 2 = 1 by omega, show (2 * a' + 1) % 2 = 1 by omega]
      refine ⟨by omega, by omega, ?_⟩
      simp; omega

lemma L3 (m : ℕ) : S (3 * m) ≤ 2 * S m := by
  have h := (key _ m (2 * m) le_rfl).1
  rw [show m + 2 * m = 3 * m by ring, S_two] at h
  omega

lemma digit_iff (n : ℕ) :
    S (3 * n) = S n + S (n + 1) ↔ n % 4 = 1 ∧ ((n / 4) &&& (n / 2)) = 0 := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
    ⟨n / 4, by omega⟩
  · have e1 : S (3 * (4 * k)) = S (3 * (2 * k)) := by
      rw [show 3 * (4 * k) = 2 * (3 * (2 * k)) by ring, S_two]
    have e2 : S (4 * k) = S (2 * k) := by rw [show 4 * k = 2 * (2 * k) by ring, S_two]
    have e3 : S (4 * k + 1) = S (2 * k) + 1 := by
      rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, S_two_one]
    have := L3 (2 * k)
    constructor
    · intro h; omega
    · intro h; exact absurd h.1 (by omega)
  · have e1 : S (3 * (4 * k + 1)) = S (3 * k) + 2 := by
      rw [show 3 * (4 * k + 1) = 2 * (2 * (3 * k) + 1) + 1 by ring, S_two_one, S_two_one]
    have e2 : S (4 * k + 1) = S k + 1 := by
      rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, S_two_one, S_two]
    have e3 : S (4 * k + 1 + 1) = S k + 1 := by
      rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by ring, S_two, S_two_one]
    have h := (key _ k (2 * k) le_rfl).2.2
    rw [show k + 2 * k = 3 * k by ring, S_two] at h
    rw [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) / 2 = 2 * k by omega, e1, e2, e3,
      ← h]
    constructor
    · intro h'; exact ⟨by omega, by omega⟩
    · intro h'; omega
  · have e1 : S (3 * (4 * k + 2)) = S (3 * (2 * k + 1)) := by
      rw [show 3 * (4 * k + 2) = 2 * (3 * (2 * k + 1)) by ring, S_two]
    have e2 : S (4 * k + 2) = S (2 * k + 1) := by
      rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, S_two]
    have e3 : S (4 * k + 2 + 1) = S (2 * k + 1) + 1 := by
      rw [show 4 * k + 2 + 1 = 2 * (2 * k + 1) + 1 by ring, S_two_one]
    have := L3 (2 * k + 1)
    constructor
    · intro h; omega
    · intro h; exact absurd h.1 (by omega)
  · have e1 : S (3 * (4 * k + 3)) = S (2 * (k + 1) + k) + 1 := by
      rw [show 3 * (4 * k + 3) = 2 * (2 * (2 * (k + 1) + k)) + 1 by ring, S_two_one, S_two]
    have e2 : S (4 * k + 3) = S k + 2 := by
      rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, S_two_one, S_two_one]
    have e3 : S (4 * k + 3 + 1) = S (k + 1) := by
      rw [show 4 * k + 3 + 1 = 2 * (2 * (k + 1)) by ring, S_two, S_two]
    have h := (key _ (2 * (k + 1)) k le_rfl).1
    rw [S_two] at h
    constructor
    · intro h'; omega
    · intro h'; exact absurd h'.1 (by omega)

lemma exact_div (n : ℕ) :
    (2 * n + 1).factorial * (n + 1).factorial ∣ 2 * (3 * n).factorial := by
  rcases n with _ | m
  · simp [Nat.factorial]
  have e0 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * (m + 1) by omega)
  have e1 := Nat.choose_mul_factorial_mul_factorial (show m + 2 ≤ 3 * (m + 1) by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * (m + 1) by omega)
  rw [show 3 * (m + 1) - (m + 1) = 2 * m + 1 + 1 by omega] at e0
  rw [show 3 * (m + 1) - (m + 2) = 2 * m + 1 by omega] at e1
  rw [show 3 * (m + 1) - m = 2 * m + 1 + 1 + 1 by omega] at e2
  rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring]
  simp only [Nat.factorial_succ] at e0 e1 e2 ⊢
  set F := (3 * (m + 1)).factorial
  set u := m.factorial
  set v := (2 * m + 1).factorial
  set c0 := (3 * (m + 1)).choose (m + 1)
  set c1 := (3 * (m + 1)).choose (m + 2)
  set c2 := (3 * (m + 1)).choose m
  have key : ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v) * ((m + 1 + 1) * ((m + 1) * u))) *
      (2 * c0 + c1) = 2 * F + ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v) *
      ((m + 1 + 1) * ((m + 1) * u))) * (8 * c2) := by
    have : ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v) * ((m + 1 + 1) * ((m + 1) * u)) : ℤ) *
      (2 * c0 + c1) = 2 * F + ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v) *
      ((m + 1 + 1) * ((m + 1) * u))) * (8 * c2) := by
      have e0' : ((c0 : ℤ) * ((m + 1) * u) * ((2 * m + 1 + 1) * v)) = F := by exact_mod_cast e0
      have e1' : ((c1 : ℤ) * ((m + 1 + 1) * ((m + 1) * u)) * v) = F := by exact_mod_cast e1
      have e2' : ((c2 : ℤ) * u * ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v))) = F := by
        exact_mod_cast e2
      linear_combination 2 * (2 * (m : ℤ) + 3) * (m + 2) * e0' + (2 * (m : ℤ) + 3) * (2 * m + 2) * e1'
        - 8 * ((m : ℤ) + 2) * (m + 1) * e2'
    exact_mod_cast this
  have : 2 * F = ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v) * ((m + 1 + 1) * ((m + 1) * u))) *
      (2 * c0 + c1) - ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * v) *
      ((m + 1 + 1) * ((m + 1) * u))) * (8 * c2) := by omega
  rw [this]
  exact Nat.dvd_sub (Dvd.intro _ rfl) (Dvd.intro _ rfl)

lemma v2_fact (x : ℕ) : padicValNat 2 x.factorial + S x = x := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ x
  have h2 := Nat.digit_sum_le 2 x
  simp only [show (2:ℕ) - 1 = 1 by rfl, one_mul] at h
  unfold S; omega

end BdrA000139

open BdrA000139 in
theorem solution : type_of% @_root_.OeisA000139.a_odd_iff := by
  intro n
  rw [← digit_iff]
  have hD := exact_div n
  have hA : OeisA000139.a n * ((2 * n + 1).factorial * (n + 1).factorial) =
      2 * (3 * n).factorial := by
    unfold OeisA000139.a
    exact Nat.div_mul_cancel hD
  have hA0 : OeisA000139.a n ≠ 0 := by
    intro h; rw [h, zero_mul] at hA; have := Nat.factorial_pos (3 * n); omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := congrArg (padicValNat 2) hA
  rw [padicValNat.mul hA0 (Nat.mul_ne_zero (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne'),
    padicValNat.mul (Nat.factorial_pos (2 * n + 1)).ne' (Nat.factorial_pos (n + 1)).ne',
    padicValNat.mul (show (2:ℕ) ≠ 0 by norm_num) (Nat.factorial_pos (3 * n)).ne'] at hv
  have h1 := v2_fact (3 * n)
  have h2 := v2_fact (2 * n + 1)
  have h3 := v2_fact (n + 1)
  have h4 := S_two_one n
  simp only [padicValNat_self] at hv
  have hodd : Odd (OeisA000139.a n) ↔ padicValNat 2 (OeisA000139.a n) = 0 := by
    rw [padicValNat.eq_zero_iff, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    constructor
    · intro h; exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · norm_num at h
      · exact absurd h hA0
      · exact h
  rw [hodd]
  omega
