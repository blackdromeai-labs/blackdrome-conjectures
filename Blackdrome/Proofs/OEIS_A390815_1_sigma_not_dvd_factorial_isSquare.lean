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
import Blackdrome.Statements.OEIS_A390815_1

open OeisA390815 Finset ArithmeticFunction

namespace BdrA390815

lemma pow_mul_fact_dvd (q : ℕ) (hq : 0 < q) (m : ℕ) : q ^ m ∣ Nat.factorial (q * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : q * (m + 1) = (q * (m+1) - 1) + 1 := by
      have : 0 < q * (m+1) := Nat.mul_pos hq (Nat.succ_pos m)
      omega
    have h2 : q * m ≤ q * (m+1) - 1 := by
      rw [Nat.mul_succ]; omega
    rw [h1, Nat.factorial_succ, ← h1, pow_succ']
    exact mul_dvd_mul (Dvd.intro _ rfl) (ih.trans (Nat.factorial_dvd_factorial h2))

lemma sigma_le (n : ℕ) : sigma1 n ≤ 2 * n * Nat.sqrt n := by
  set s := Nat.sqrt n with hs
  have hsub : n.divisors ⊆ (Icc 1 s) ∪ (Icc 1 s).image (fun d => n / d) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2)
    rw [mem_union]
    by_cases h : d ≤ s
    · left; exact mem_Icc.2 ⟨hd0, h⟩
    · right
      rw [mem_image]
      refine ⟨n / d, mem_Icc.2 ⟨?_, ?_⟩, Nat.div_div_self hd.1 hd.2⟩
      · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hd0
      · by_contra hc
        have h1 : s + 1 ≤ n / d := by omega
        have h2 : s + 1 ≤ d := by omega
        have h3 : (s+1) * (s+1) ≤ n / d * d := Nat.mul_le_mul h1 h2
        rw [Nat.div_mul_cancel hd.1] at h3
        have := Nat.lt_succ_sqrt n
        rw [← hs] at this
        simp only [Nat.succ_eq_add_one] at this
        omega
  unfold sigma1
  calc ∑ d ∈ n.divisors, d ≤ ∑ d ∈ (Icc 1 s) ∪ (Icc 1 s).image (fun d => n / d), d :=
        sum_le_sum_of_subset hsub
    _ ≤ ∑ d ∈ Icc 1 s, d + ∑ d ∈ (Icc 1 s).image (fun d => n / d), d := by
        rw [← sum_union_inter]; exact Nat.le_add_right _ _
    _ ≤ ∑ d ∈ Icc 1 s, d + ∑ d ∈ Icc 1 s, n / d := by
        apply Nat.add_le_add_left
        exact sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = ∑ d ∈ Icc 1 s, (d + n / d) := by rw [sum_add_distrib]
    _ ≤ ∑ d ∈ Icc 1 s, (2 * n) := by
        apply sum_le_sum
        intro d hd
        have hd' := mem_Icc.1 hd
        have : d ≤ n := hd'.2.trans (Nat.sqrt_le_self n)
        have := Nat.div_le_self n d
        omega
    _ = 2 * n * s := by simp [mul_comm]

lemma exp_bound (s : ℕ) (hs : 16 ≤ s) : (s+1)^2 * s ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h : (s+1+1)^2 * (s+1) ≤ 2 * ((s+1)^2 * s) := by
      have h1 : 16 * s ≤ s * s := Nat.mul_le_mul_right s hs
      have h2 : 16 * (s*s) ≤ s * (s*s) := Nat.mul_le_mul_right (s*s) hs
      have e1 : (s+1+1)^2 * (s+1) = s*(s*s) + 5*(s*s) + 8*s + 4 := by ring
      have e2 : 2 * ((s+1)^2 * s) = 2*(s*(s*s)) + 4*(s*s) + 2*s := by ring
      omega
    rw [pow_succ' 2 s]
    omega

lemma big (n q : ℕ) (hn : 256 ≤ n) (hq : 2 ≤ q) (hqn : q ≤ n) :
    2 * n * Nat.sqrt n < q ^ (n / q + 1) := by
  set s := Nat.sqrt n with hs
  have hs16 : 16 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n < (s+1) * (s+1) := Nat.lt_succ_sqrt n
  by_cases hqs : q ≤ s
  · have hm : s ≤ n / q := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact (Nat.mul_le_mul_left s hqs).trans h1
    have h3 : 2^(s+1) ≤ q^(n/q+1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hq _)
    have h4 := exp_bound s hs16
    have h5 : n * s < (s+1)^2 * s := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      rw [sq]; exact h2
    calc 2 * n * s = 2 * (n * s) := by ring
      _ < 2 * ((s+1)^2 * s) := by omega
      _ ≤ 2 * 2^s := Nat.mul_le_mul_left 2 h4
      _ = 2^(s+1) := by rw [pow_succ']
      _ ≤ _ := h3
  · have hq1 : s + 1 ≤ q := by omega
    have hqq : n < q * q := lt_of_lt_of_le h2 (Nat.mul_le_mul hq1 hq1)
    have hm1 : 1 ≤ n / q := (Nat.one_le_div_iff (by omega)).2 hqn
    have hlt : n < (n / q + 1) * q := by
      have := Nat.lt_div_mul_add (a := n) (b := q) (by omega)
      rw [add_mul, one_mul]; exact this
    have h16 : 16 * s ≤ n := (Nat.mul_le_mul_right s hs16).trans h1
    rcases (show n / q = 1 ∨ n / q = 2 ∨ 3 ≤ n / q by omega) with h | h | h
    · rw [h] at hlt ⊢
      have a : n * n < (2*q) * (2*q) := Nat.mul_self_lt_mul_self (by omega)
      have b : n * (8 * s) ≤ n * n := Nat.mul_le_mul_left n (by omega)
      have e1 : n * (8 * s) = 4 * (2 * n * s) := by ring
      have e2 : (2*q) * (2*q) = 4 * q^(1+1) := by ring
      omega
    · rw [h] at hlt ⊢
      have a : n^3 < (3*q)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have c : 54 * s ≤ n * n := by
        have : 256 * n ≤ n * n := Nat.mul_le_mul_right n hn
        omega
      have b : n * (54 * s) ≤ n * (n * n) := Nat.mul_le_mul_left n c
      have e1 : n * (54 * s) = 27 * (2 * n * s) := by ring
      have e2 : (3*q)^3 = 27 * q^(2+1) := by ring
      have e3 : n * (n * n) = n^3 := by ring
      omega
    · have a : q^4 ≤ q^(n/q+1) := Nat.pow_le_pow_right (by omega) (by omega)
      have b : n * n < (q*q) * (q*q) := Nat.mul_self_lt_mul_self hqq
      have c : n * (2 * s) ≤ n * n := Nat.mul_le_mul_left n (by omega)
      have d : q^4 = (q*q)*(q*q) := by ring
      have e1 : n * (2 * s) = 2 * n * s := by ring
      omega

lemma sig_pp (p k : ℕ) (hp : p.Prime) : sigma1 (p^k) = ∑ i ∈ range (k+1), p^i := by
  unfold sigma1
  rw [Nat.sum_divisors_prime_pow hp]

lemma geom_lt (p k : ℕ) (hp : 2 ≤ p) : ∑ i ∈ range (k+1), p^i < 2 * p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have : 2 * p^k ≤ p^(k+1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hp
    omega

lemma geom_odd (p j : ℕ) :
    ∑ i ∈ range (2*j), p^i = (p+1) * ∑ i ∈ range j, p^(2*i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => p^(2*i))]
    ring

lemma large_prime (n q : ℕ) (hn : 4 ≤ n) (hq : q.Prime) (hqn : n < q)
    (h : q ∣ sigma1 n) : IsSquare n := by
  have hn0 : n ≠ 0 := by omega
  have hsig : sigma1 n = ∏ p ∈ n.primeFactors, sigma1 (p ^ n.factorization p) := by
    have e : ∀ m, sigma1 m = ArithmeticFunction.sigma 1 m := fun m => by
      rw [sigma_one_apply]; rfl
    simp only [e]
    exact isMultiplicative_sigma.multiplicative_factorization _ hn0
  rw [hsig] at h
  obtain ⟨p, hp, hd⟩ := (Nat.Prime.prime hq).exists_mem_finset_dvd h
  have hpp := Nat.prime_of_mem_primeFactors hp
  set k := n.factorization p with hk
  have hpk : p^k ∣ n := Nat.ordProj_dvd n p
  have hle : p^k ≤ n := Nat.le_of_dvd (by omega) hpk
  rw [sig_pp p k hpp] at hd
  have hlt := geom_lt p k hpp.two_le
  have hpos : 0 < ∑ i ∈ range (k+1), p^i := by
    rw [sum_range_succ']; simp
  have heq : ∑ i ∈ range (k+1), p^i = q := by
    obtain ⟨c, hc⟩ := hd
    have : c < 2 := by
      by_contra hcon
      have : q * 2 ≤ q * c := Nat.mul_le_mul_left q (by omega)
      omega
    interval_cases c <;> omega
  have hnk : p^k = n := by
    obtain ⟨c, hc⟩ := hpk
    have : c < 2 := by
      by_contra hcon
      have : p^k * 2 ≤ p^k * c := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases c
    · omega
    · omega
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨p^j, by rw [← hnk, hj, pow_add]⟩
  · exfalso
    have hq' : (p+1) * ∑ i ∈ range (j+1), p^(2*i) = q := by
      rw [← geom_odd, ← heq]; congr 2; omega
    have : p + 1 ∣ q := ⟨_, hq'.symm⟩
    rcases (Nat.dvd_prime hq).1 this with h1 | h1
    · have := hpp.two_le; omega
    · rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        have : k = 1 := by omega
        rw [this, pow_one] at hnk
        have h4 : 4 ≤ p := by omega
        have hqodd := hq.eq_one_or_self_of_dvd 2
        have hpodd := hpp.eq_one_or_self_of_dvd 2
        rcases Nat.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩
        · have := hpodd ⟨a, by omega⟩; omega
        · have := hqodd ⟨a+1, by omega⟩; omega
      · have h2 : 1 < ∑ i ∈ range (j+1), p^(2*i) := by
          have : ∑ i ∈ range 2, p^(2*i) ≤ ∑ i ∈ range (j+1), p^(2*i) :=
            sum_le_sum_of_subset (range_mono (by omega))
          rw [show ∑ i ∈ range 2, p^(2*i) = 1 + p^2 by simp [sum_range_succ]] at this
          have : 0 < p^2 := pow_pos hpp.pos 2
          omega
        have : (p+1) * 1 < (p+1) * ∑ i ∈ range (j+1), p^(2*i) :=
          Nat.mul_lt_mul_of_pos_left h2 (by omega)
        omega

lemma small : ∀ n ∈ range 256, 4 ≤ n → sigma1 n ∣ Nat.factorial n ∨ ∃ k ∈ range 16, k * k = n := by
  decide +kernel

end BdrA390815

open OeisA390815 Finset BdrA390815 in
theorem solution : type_of% @_root_.OeisA390815.sigma_not_dvd_factorial_isSquare := by
  intro n hn h
  by_cases hs : n < 256
  · rcases small n (mem_range.2 hs) hn with h1 | ⟨k, _, hk⟩
    · exact absurd h1 h
    · exact ⟨k, hk.symm⟩
  · by_contra hsq
    apply h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q e hq hd
    have hs0 : sigma1 n ≠ 0 := by
      unfold sigma1
      have : n ≤ ∑ d ∈ n.divisors, d :=
        single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self n (by omega))
      omega
    rcases Nat.eq_zero_or_pos e with he | he
    · simp [he]
    by_cases hqn : q ≤ n
    · have hle : e ≤ n / q := by
        by_contra hc
        have h1 : q^(n/q+1) ≤ q^e := Nat.pow_le_pow_right hq.pos (by omega)
        have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hd
        have h3 := sigma_le n
        have h4 := big n q (by omega) hq.two_le hqn
        omega
      exact (pow_dvd_pow q hle).trans ((pow_mul_fact_dvd q hq.pos _).trans
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n q)))
    · exact absurd (large_prime n q hn hq (by omega)
        ((dvd_pow_self q (by omega)).trans hd)) hsq
