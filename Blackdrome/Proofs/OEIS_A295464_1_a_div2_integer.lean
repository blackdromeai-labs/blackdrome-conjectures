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

public import Blackdrome.Statements.OEIS_A295464_1
import Blackdrome.Statements.OEIS_A295464_1

open Nat

lemma div_div_k (k j r q : ℕ) (hk : 0 < k) : (k * j) * r / q / k = j * r / q := by
  rw [Nat.div_div_eq_div_mul, mul_comm q k, mul_assoc, Nat.mul_div_mul_left _ _ hk]

lemma upper (k l r q : ℕ) (hk : 0 < k) (hq : 0 < q) : l * (k * r / q) < k * (l * r / q + 1) := by
  have h1 : k * r / q * q ≤ k * r := Nat.div_mul_le_self _ _
  have h2 : l * r < (l * r / q + 1) * q := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hq
  have : (l * (k * r / q)) * q < (k * (l * r / q + 1)) * q := by
    calc (l * (k * r / q)) * q = l * (k * r / q * q) := by ring
      _ ≤ l * (k * r) := Nat.mul_le_mul_left _ h1
      _ = k * (l * r) := by ring
      _ < k * ((l * r / q + 1) * q) := Nat.mul_lt_mul_of_pos_left h2 hk
      _ = (k * (l * r / q + 1)) * q := by ring
  exact Nat.lt_of_mul_lt_mul_right this

lemma even_floor_r (r q : ℕ) (hq : 0 < q) (hr : r < q) :
    15 * r / q + 10 * r / q + 7 * r / q + 6 * r / q ≤ 30 * r / q + 5 * r / q + 3 * r / q := by
  have h15 : 30 * r / q / 2 = 15 * r / q := div_div_k 2 15 r q (by norm_num)
  have h10 : 30 * r / q / 3 = 10 * r / q := div_div_k 3 10 r q (by norm_num)
  have h6 : 30 * r / q / 5 = 6 * r / q := div_div_k 5 6 r q (by norm_num)
  have h5 : 30 * r / q / 6 = 5 * r / q := div_div_k 6 5 r q (by norm_num)
  have h3 : 30 * r / q / 10 = 3 * r / q := div_div_k 10 3 r q (by norm_num)
  have h7 := upper 7 30 r q (by norm_num) hq
  have he : 30 * r / q < 30 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  rw [← h15, ← h10, ← h6, ← h5, ← h3]
  generalize 30 * r / q = e at *
  generalize 7 * r / q = s at *
  interval_cases e <;> omega

lemma even_floor (m q : ℕ) (hq : 0 < q) :
    15 * m / q + 10 * m / q + 7 * m / q + 6 * m / q ≤ 30 * m / q + 5 * m / q + 3 * m / q := by
  have key : ∀ k, k * m / q = k * (m % q) / q + k * (m / q) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div m q]
    rw [mul_add, show k * (q * (m / q)) = k * (m / q) * q by ring, Nat.add_mul_div_right _ _ hq]
  have := even_floor_r (m % q) q hq (Nat.mod_lt _ hq)
  simp only [key]
  omega

lemma odd_floor_r (r Q : ℕ) (hq : 0 < Q) (hr : r < Q) :
    5 * r / Q + 3 * r / Q + 14 * r / Q ≤ 15 * r / Q + 7 * r / Q := by
  have h7 : 14 * r / Q / 2 = 7 * r / Q := div_div_k 2 7 r Q (by norm_num)
  have h5 := upper 5 14 r Q (by norm_num) hq
  have h3 := upper 3 14 r Q (by norm_num) hq
  have a1 : 14 * r / Q ≤ 15 * r / Q := Nat.div_le_div_right (by omega)
  have a2 : 3 * (5 * r / Q) ≤ 15 * r / Q := by
    have : 15 * r / Q / 3 = 5 * r / Q := div_div_k 3 5 r Q (by norm_num)
    omega
  have a3 : 5 * (3 * r / Q) ≤ 15 * r / Q := by
    have : 15 * r / Q / 5 = 3 * r / Q := div_div_k 5 3 r Q (by norm_num)
    omega
  have he : 14 * r / Q < 14 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  rw [← h7]
  generalize 14 * r / Q = e at *
  generalize 15 * r / Q = a at *
  generalize 5 * r / Q = c at *
  generalize 3 * r / Q = d at *
  have hc : c < 5 := by omega
  have hd : d < 3 := by omega
  interval_cases e <;> interval_cases c <;> omega

lemma odd_floor (n Q : ℕ) (hq : 0 < Q) :
    5 * n / Q + 3 * n / Q + 14 * n / Q ≤ 15 * n / Q + 7 * n / Q := by
  have key : ∀ k, k * n / Q = k * (n % Q) / Q + k * (n / Q) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div n Q]
    rw [mul_add, show k * (Q * (n / Q)) = k * (n / Q) * Q by ring, Nat.add_mul_div_right _ _ hq]
  have := odd_floor_r (n % Q) Q hq (Nat.mod_lt _ hq)
  simp only [key]
  omega

lemma half_div (k n q : ℕ) (hk : Odd k) (hn : Odd n) (hq : Odd q) (A : ℕ) (hA : 2 * A + 1 = k * n) :
    A / q = k * n / (2 * q) := by
  have : k * n / 2 = A := by omega
  rw [← Nat.div_div_eq_div_mul, this]

lemma fac_eq (p k b : ℕ) (hp : p.Prime) (h : k < b) :
    (k !).factorization p = ∑ i ∈ Finset.Ico 1 b, k / p ^ i := by
  apply Nat.factorization_factorial hp
  exact lt_of_le_of_lt (Nat.log_le_self _ _) h

lemma even_dvd (m : ℕ) :
    (15*m)! * (10*m)! * (7*m)! * (6*m)! ∣ (30*m)! * (5*m)! * (3*m)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  set b := 30 * m + 1 with hb
  rw [fac_eq p (15*m) b hp (by omega), fac_eq p (10*m) b hp (by omega),
    fac_eq p (7*m) b hp (by omega), fac_eq p (6*m) b hp (by omega),
    fac_eq p (30*m) b hp (by omega), fac_eq p (5*m) b hp (by omega),
    fac_eq p (3*m) b hp (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact even_floor m (p ^ i) (pow_pos hp.pos _)

lemma odd_dvd (m : ℕ) :
    (5*m+2)! * (3*m+1)! * (7*(2*m+1))! ∣ 2^(14*(2*m+1)) * (15*m+7)! * (7*m+3)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  by_cases h2 : p = 2
  · subst h2
    have bound : ∀ k, (k !).factorization 2 ≤ k := by
      intro k
      have := sub_one_mul_padicValNat_factorial (p := 2) k
      rw [Nat.factorization_def _ Nat.prime_two]
      omega
    have h1 := bound (5*m+2)
    have h3 := bound (3*m+1)
    have h4 := bound (7*(2*m+1))
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    omega
  · have hodd : Odd p := hp.odd_of_ne_two h2
    set b := 30 * m + 30 with hb
    rw [fac_eq p (5*m+2) b hp (by omega), fac_eq p (3*m+1) b hp (by omega),
      fac_eq p (7*(2*m+1)) b hp (by omega), fac_eq p (15*m+7) b hp (by omega),
      fac_eq p (7*m+3) b hp (by omega)]
    suffices h : ∑ i ∈ Finset.Ico 1 b, (5 * m + 2) / p ^ i + ∑ i ∈ Finset.Ico 1 b, (3 * m + 1) / p ^ i +
        ∑ i ∈ Finset.Ico 1 b, 7 * (2 * m + 1) / p ^ i ≤
        ∑ i ∈ Finset.Ico 1 b, (15 * m + 7) / p ^ i + ∑ i ∈ Finset.Ico 1 b, (7 * m + 3) / p ^ i by omega
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : Odd (p ^ i) := hodd.pow
    have hn : Odd (2*m+1) := ⟨m, rfl⟩
    rw [half_div 5 (2*m+1) (p^i) (by decide) hn hq (5*m+2) (by ring),
      half_div 3 (2*m+1) (p^i) (by decide) hn hq (3*m+1) (by ring),
      half_div 15 (2*m+1) (p^i) (by decide) hn hq (15*m+7) (by ring),
      half_div 7 (2*m+1) (p^i) (by decide) hn hq (7*m+3) (by ring)]
    have e : 7 * (2*m+1) / p^i = 14 * (2*m+1) / (2 * p^i) := by
      rw [show 14 * (2*m+1) = 2 * (7 * (2*m+1)) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    rw [e]
    exact odd_floor (2*m+1) (2 * p^i) (by have := pow_pos hp.pos i; omega)

lemma gamma_half (k : ℕ) :
    Real.Gamma ((k:ℝ) + 1/2 + 1) = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*k+1) * (k ! : ℝ)) := by
  induction k with
  | zero =>
    rw [Real.Gamma_add_one (by norm_num)]
    simp only [CharP.cast_eq_zero, zero_add]
    rw [Real.Gamma_one_half_eq]
    norm_num [Nat.factorial]
    ring
  | succ k ih =>
    rw [Real.Gamma_add_one (by positivity),
      show ((k+1 : ℕ) : ℝ) + 1/2 = (k:ℝ) + 1/2 + 1 by push_cast; ring, ih]
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by ring, Nat.factorial_succ (2*k+1+1), Nat.factorial_succ (2*k+1),
      Nat.factorial_succ k]
    have : (k ! : ℝ) ≠ 0 := by positivity
    simp only [pow_succ]
    push_cast
    field_simp
    ring

public theorem solution : type_of% @_root_.OeisA295464.a_div2_integer := by
  intro n
  have nat : ∀ (x : ℝ) (k : ℕ), x = (k:ℝ) → OeisA295464.fact x = (k ! : ℝ) := by
    intro x k h
    rw [h]; exact Real.Gamma_nat_eq_factorial k
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [nat (15 * ((2*m : ℕ) : ℝ)) (30*m) (by push_cast; ring),
      nat (5 * ((2*m : ℕ) : ℝ)/2) (5*m) (by push_cast; ring),
      nat (3 * ((2*m : ℕ) : ℝ)/2) (3*m) (by push_cast; ring),
      nat (15 * ((2*m : ℕ) : ℝ)/2) (15*m) (by push_cast; ring),
      nat (5 * ((2*m : ℕ) : ℝ)) (10*m) (by push_cast; ring),
      nat (7 * ((2*m : ℕ) : ℝ)/2) (7*m) (by push_cast; ring),
      nat (3 * ((2*m : ℕ) : ℝ)) (6*m) (by push_cast; ring)]
    obtain ⟨c, hc⟩ := even_dvd m
    refine ⟨(c : ℤ), ?_⟩
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun t : ℕ => (t : ℝ)) hc
    push_cast at this ⊢
    linear_combination this
  · have half : ∀ (x : ℝ) (k : ℕ), x = (k:ℝ) + 1/2 →
        OeisA295464.fact x = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*k+1) * (k ! : ℝ)) := by
      intro x k h
      rw [h]; exact gamma_half k
    rw [nat (15 * ((2*m+1 : ℕ) : ℝ)) (2*(15*m+7)+1) (by push_cast; ring),
      half (5 * ((2*m+1 : ℕ) : ℝ)/2) (5*m+2) (by push_cast; ring),
      half (3 * ((2*m+1 : ℕ) : ℝ)/2) (3*m+1) (by push_cast; ring),
      half (15 * ((2*m+1 : ℕ) : ℝ)/2) (15*m+7) (by push_cast; ring),
      nat (5 * ((2*m+1 : ℕ) : ℝ)) (2*(5*m+2)+1) (by push_cast; ring),
      half (7 * ((2*m+1 : ℕ) : ℝ)/2) (7*m+3) (by push_cast; ring),
      nat (3 * ((2*m+1 : ℕ) : ℝ)) (2*(3*m+1)+1) (by push_cast; ring)]
    obtain ⟨c, hc⟩ := odd_dvd m
    refine ⟨(c : ℤ), ?_⟩
    have h7 : 7*(2*m+1) = 2*(7*m+3)+1 := by ring
    have hp : 14*(2*m+1) + (2*(5*m+2)+1) + (2*(3*m+1)+1) = (2*(15*m+7)+1) + (2*(7*m+3)+1) := by ring
    rw [h7] at hc
    have hc' := congrArg (fun t : ℕ => (t : ℝ)) hc
    push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc'
    have hpow : (2:ℝ)^(14*(2*m+1)) * 2^(2*(5*m+2)+1) * 2^(2*(3*m+1)+1)
        = 2^(2*(15*m+7)+1) * 2^(2*(7*m+3)+1) := by
      rw [← pow_add, ← pow_add, ← pow_add, hp]
    rw [div_eq_iff (by positivity)]
    push_cast only [Int.cast_natCast]
    generalize (2:ℝ)^(14*(2*m+1)) = P at *
    generalize e1 : (2:ℝ)^(2*(5*m+2)+1) = PA at *
    generalize e2 : (2:ℝ)^(2*(3*m+1)+1) = PB at *
    generalize e3 : (2:ℝ)^(2*(15*m+7)+1) = PC at *
    generalize e4 : (2:ℝ)^(2*(7*m+3)+1) = PD at *
    have n1 : PA ≠ 0 := by rw [← e1]; positivity
    have n2 : PB ≠ 0 := by rw [← e2]; positivity
    have n3 : PC ≠ 0 := by rw [← e3]; positivity
    have n4 : PD ≠ 0 := by rw [← e4]; positivity
    field_simp
    linear_combination (PA*PB) * hc' - (((15*m+7)! : ℝ) * ((7*m+3)! : ℝ)) * hpow
