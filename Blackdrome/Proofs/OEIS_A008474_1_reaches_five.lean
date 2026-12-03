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

public import Blackdrome.Statements.OEIS_A008474_1
import Blackdrome.Statements.OEIS_A008474_1

open OeisA008474

lemma a_primePow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : a (p ^ k) = p + k := by
  unfold a
  rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

lemma a_mul (m n : ℕ) (h : Nat.Coprime m n) : a (m * n) = a m + a n := by
  unfold a
  rw [h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul_apply_of_coprime h]
    have : n.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors hp) hd)
    omega
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul_apply_of_coprime h]
    have : m.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hd (Nat.dvd_of_mem_primeFactors hp))
    omega

lemma pow_bound (p k : ℕ) (hp : 2 ≤ p) (hk : 0 < k) : p + k ≤ p ^ k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
    rw [pow_succ]
    omega

lemma a_le (n : ℕ) : 2 ≤ n → a n ≤ n + 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    rw [a_primePow p k hp hk]
    exact pow_bound p k hp.two_le hk
  | zero => omega
  | one => omega
  | coprime x y hx hy h ihx ihy =>
    intro _
    rw [a_mul x y h]
    have h1 := ihx (by omega)
    have h2 := ihy (by omega)
    have hne : x ≠ y := by
      rintro rfl
      rw [Nat.coprime_self] at h
      omega
    have : x + y + 1 ≤ x * y := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have : 2 * y ≤ x * y := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : x * 2 ≤ x * y := Nat.mul_le_mul_left _ (by omega)
        omega
    omega

lemma a_ge (n : ℕ) : 5 ≤ n → 5 ≤ a n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h
    rw [a_primePow p k hp hk]
    by_contra hc
    have hp2 := hp.two_le
    have : p ≤ 3 := by omega
    interval_cases p
    · have : k ≤ 2 := by omega
      interval_cases k <;> omega
    · have : k ≤ 1 := by omega
      interval_cases k
      omega
  | zero => omega
  | one => omega
  | coprime x y hx hy h ihx ihy =>
    intro _
    rw [a_mul x y h]
    have key : ∀ z, 1 < z → 2 ≤ a z := by
      intro z hz
      have hne : z.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hz
      obtain ⟨p, hp⟩ := hne
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      unfold a
      exact le_trans (by omega) (Finset.single_le_sum (fun q _ => Nat.zero_le _) hp)
    by_cases hx5 : 5 ≤ x
    · have := ihx hx5
      omega
    by_cases hy5 : 5 ≤ y
    · have := ihy hy5
      omega
    have hx' : x < 5 := by omega
    have hy' : y < 5 := by omega
    interval_cases x <;> interval_cases y <;>
      first
        | omega
        | (exact absurd h (by decide))
        | (rw [show a 2 = 3 from a_2, show a 3 = 4 from a_3]; omega)
        | (rw [show a 3 = 4 from a_3, show a 4 = 4 from a_4]; omega)

lemma a_comp (n : ℕ) (h8 : 8 ≤ n) (hnp : ¬ n.Prime) (h10 : n ≠ 10) : a n + 2 ≤ n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [a_primePow p k hp hk]
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : k = 1 := by omega
      subst this
      simp at hnp
      exact hnp hp
    have hp2 := hp.two_le
    by_cases hp3 : 3 ≤ p
    · have h1 := pow_bound p (k - 1) hp2 (by omega)
      have h2 : p ^ (k - 1) * 3 ≤ p ^ (k - 1) * p := Nat.mul_le_mul_left _ hp3
      have h3 : p ^ k = p ^ (k - 1) * p := by
        rw [← pow_succ]; congr 1; omega
      have h4 : p ≤ p ^ (k - 1) := Nat.le_self_pow (by omega) p
      omega
    · have : p = 2 := by omega
      subst this
      have hk3 : 3 ≤ k := by
        by_contra hc
        have : k = 2 := by omega
        subst this
        omega
      have h1 := pow_bound 2 (k - 1) le_rfl (by omega)
      have h3 : 2 ^ k = 2 ^ (k - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      have h4 : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  | zero => omega
  | one => omega
  | coprime x y hx hy h _ _ =>
    rw [a_mul x y h]
    have h1 := a_le x (by omega)
    have h2 := a_le y (by omega)
    have hne : x ≠ y := by
      rintro rfl
      rw [Nat.coprime_self] at h
      omega
    have : x + y + 4 ≤ x * y := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · by_cases hx3 : 3 ≤ x
        · have : 3 * y ≤ x * y := Nat.mul_le_mul_right _ hx3
          omega
        · have : x = 2 := by omega
          subst this
          have : y ≠ 4 := by
            rintro rfl
            exact absurd h (by decide)
          have : y ≠ 5 := by omega
          have : y ≠ 6 := by
            rintro rfl
            exact absurd h (by decide)
          omega
      · by_cases hy3 : 3 ≤ y
        · have : x * 3 ≤ x * y := Nat.mul_le_mul_left _ hy3
          omega
        · have : y = 2 := by omega
          subst this
          have : x ≠ 4 := by
            rintro rfl
            exact absurd h (by decide)
          have : x ≠ 5 := by omega
          have : x ≠ 6 := by
            rintro rfl
            exact absurd h (by decide)
          omega
    omega

lemma main (m : ℕ) : 4 < m → ∃ k, a^[k] m = 5 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have step : ∀ j, a^[j] m < m → 5 ≤ a^[j] m → ∃ k, a^[k] m = 5 := by
      intro j h1 h2
      obtain ⟨k, hk⟩ := ih _ h1 (by omega)
      exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩
    by_cases h9 : m < 9
    · have e6 : a 6 = 7 := a_6
      have e7 : a 7 = 8 := a_7
      have e8 : a 8 = 5 := a_8
      interval_cases m
      · exact ⟨0, rfl⟩
      · exact ⟨3, by simp [Function.iterate_succ_apply, e6, e7, e8]⟩
      · exact ⟨2, by simp [Function.iterate_succ_apply, e7, e8]⟩
      · exact ⟨1, by simp [e8]⟩
    by_cases hp : m.Prime
    · have e1 : a m = m + 1 := by
        have := a_primePow m 1 hp one_pos
        simpa using this
      have hodd : m % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · exact h
      have hnp : ¬ (m + 1).Prime := by
        intro hq
        rcases hq.eq_two_or_odd with h | h <;> omega
      have h2 := a_comp (m + 1) (by omega) hnp (by
        intro h
        have : m = 9 := by omega
        subst this
        exact absurd hp (by decide))
      have e2 : a^[2] m = a (m + 1) := by
        simp [Function.iterate_succ_apply, e1]
      refine step 2 ?_ ?_
      · omega
      · rw [e2]; exact a_ge _ (by omega)
    · have h1 : a m < m := by
        by_cases h10 : m = 10
        · subst h10
          rw [show a 10 = 9 from a_10]; omega
        · have := a_comp m (by omega) hp h10
          omega
      exact step 1 (by simpa using h1) (by simpa using a_ge m (by omega))

public theorem solution : type_of% @_root_.OeisA008474.reaches_five := by
  intro m hm
  exact main m hm
