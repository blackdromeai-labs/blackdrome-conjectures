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
import Blackdrome.Statements.OEIS_A295431_1

open Nat Finset

lemma floor_ineq (n q : ℕ) (hq : 0 < q) :
    6 * n / q + 4 * n / q + 3 * n / q ≤ 12 * n / q + n / q := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < q ∧ n = r + q * t :=
    ⟨n / q, n % q, Nat.mod_lt _ hq, (Nat.mod_add_div n q).symm⟩
  have h : ∀ c, c * (r + q * t) / q = c * r / q + c * t := by
    intro c
    rw [show c * (r + q * t) = c * r + q * (c * t) by ring, Nat.add_mul_div_left _ _ hq]
  have h1 : (r + q * t) / q = t := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, zero_add]
  rw [h, h, h, h, h1]
  have key : 6 * r / q + 4 * r / q + 3 * r / q ≤ 12 * r / q := by
    have g : ∀ c d, 0 < d → c * d = 12 → c * r / q = 12 * r / q / d := by
      intro c d hd h
      rw [Nat.div_div_eq_div_mul, ← h, show c * d * r = c * r * d by ring,
        Nat.mul_div_mul_right _ _ hd]
    rw [g 6 2 (by omega) rfl, g 4 3 (by omega) rfl, g 3 4 (by omega) rfl]
    have hk : 12 * r / q < 12 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    generalize 12 * r / q = m at hk ⊢
    interval_cases m <;> omega
  omega

lemma strong_ineq (n q : ℕ) (hq : 4 ≤ q) (hd : q ∣ 3 * n + 1) :
    6 * n / q + 4 * n / q + 3 * n / q + 1 ≤ 12 * n / q + n / q := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < q ∧ n = r + q * t :=
    ⟨n / q, n % q, Nat.mod_lt _ (by omega), (Nat.mod_add_div n q).symm⟩
  have hq0 : 0 < q := by omega
  have h : ∀ c, c * (r + q * t) / q = c * r / q + c * t := by
    intro c
    rw [show c * (r + q * t) = c * r + q * (c * t) by ring, Nat.add_mul_div_left _ _ hq0]
  have h1 : (r + q * t) / q = t := by
    rw [Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hr, zero_add]
  rw [h, h, h, h, h1]
  have hd' : q ∣ 3 * r + 1 := by
    rw [show 3 * (r + q * t) + 1 = (3 * r + 1) + q * (3 * t) by ring] at hd
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 hd
  obtain ⟨j, hj⟩ := hd'
  have hj3 : j < 3 := by
    by_contra hc
    have : q * 3 ≤ q * j := Nat.mul_le_mul_left _ (by omega)
    omega
  have ev : ∀ c k, k * q ≤ c * r → c * r < (k + 1) * q → c * r / q = k := fun c k h1 h2 =>
    Nat.div_eq_of_lt_le h1 h2
  have key : 6 * r / q + 4 * r / q + 3 * r / q + 1 ≤ 12 * r / q := by
    interval_cases j
    · omega
    · rw [ev 12 3 (by omega) (by omega), ev 6 1 (by omega) (by omega),
        ev 4 1 (by omega) (by omega), ev 3 0 (by omega) (by omega)]
    · rw [ev 12 7 (by omega) (by omega), ev 6 3 (by omega) (by omega),
        ev 4 2 (by omega) (by omega), ev 3 1 (by omega) (by omega)]
  omega

theorem solution : type_of% @_root_.OeisA295431.a295431_div_3n1 := by
  intro n
  unfold OeisA295431.a
  apply Nat.dvd_div_of_mul_dvd
  have hf : ∀ m : ℕ, m ! ≠ 0 := fun m => Nat.factorial_ne_zero m
  rw [← Nat.factorization_prime_le_iff_dvd (by simp [hf]) (by simp [hf])]
  intro p hp
  rw [Nat.factorization_mul (by simp [hf]) (by omega),
    Nat.factorization_mul (by simp [hf]) (hf _),
    Nat.factorization_mul (hf _) (hf _),
    Nat.factorization_mul (hf _) (hf _)]
  simp only [Finsupp.add_apply]
  by_cases h2 : p = 2
  · subst h2
    have e1 : ((12 * n)!).factorization 2 = ((6 * n)!).factorization 2 + 6 * n := by
      rw [show 12 * n = 2 * (6 * n) by ring, Nat.factorization_factorial_mul Nat.prime_two]
    have e2 : ((4 * n)!).factorization 2 = (n !).factorization 2 + 3 * n := by
      rw [show 4 * n = 2 * (2 * n) by ring, Nat.factorization_factorial_mul Nat.prime_two,
        Nat.factorization_factorial_mul Nat.prime_two]
      omega
    have e3 : ((3 * n + 1)!).factorization 2
        = (3 * n + 1).factorization 2 + ((3 * n)!).factorization 2 := by
      rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (hf _), Finsupp.add_apply]
    have e4 : ((3 * n + 1)!).factorization 2 < 3 * n + 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.factorization_def _ Nat.prime_two]
      have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 2 (n := 3 * n + 1) (by omega)
      omega
    omega
  · set b := 12 * n + 2 with hb
    have L : ∀ m, m ≤ 12 * n → (m !).factorization p = ∑ i ∈ Ico 1 b, m / p ^ i := by
      intro m hm
      apply Nat.factorization_factorial hp
      exact lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
    have V : (3 * n + 1).factorization p = ∑ i ∈ Ico 1 b, if p ^ i ∣ 3 * n + 1 then 1 else 0 := by
      rw [← Finset.card_filter]
      apply Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega)
      have : b < p ^ b := Nat.lt_pow_self hp.one_lt
      omega
    rw [L _ (by omega), L _ (by omega), L _ (by omega), L _ (by omega), L _ (by omega), V]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    split_ifs with hd
    · apply strong_ineq n _ _ hd
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      have : p ≤ p ^ i := Nat.le_self_pow (by omega) p
      by_contra hc
      have : p ^ i = 3 := by omega
      rw [this] at hd
      omega
    · exact floor_ineq n _ (pow_pos hp.pos _)
