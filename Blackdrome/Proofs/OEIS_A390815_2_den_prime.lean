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
import Blackdrome.Statements.OEIS_A390815_2

namespace OeisA390815Sol
open OeisA390815

theorem small_check : ∀ n < 52, n ≠ 3 → ∀ q < n + 1, 2 ≤ q → ¬ q ^ (n / q + 1) ∣ sigma1 n := by
  decide +kernel

theorem den_eq (a b : ℕ) (hb : 0 < b) : ((a : ℚ) / b).den = b / Nat.gcd a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨a', b', hco, ha, hb'⟩ := Nat.exists_coprime a b
  generalize Nat.gcd a b = G at hg ha hb' ⊢
  have hb'pos : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h] at hb'; omega
    · exact h
  have hq : ((a : ℚ) / b) = ((a' : ℤ) : ℚ) / ((b' : ℤ) : ℚ) := by
    rw [ha, hb']
    push_cast
    have : ((G : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    field_simp
  have := Rat.den_div_eq_of_coprime (a := (a' : ℤ)) (b := (b' : ℤ)) (by exact_mod_cast hb'pos)
    (by simpa using hco)
  rw [hq]
  have h2 : b / G = b' := by
    rw [hb']
    exact Nat.mul_div_cancel _ hg
  rw [h2]
  exact_mod_cast this

theorem sigma_pos (n : ℕ) (hn : 1 ≤ n) : 0 < sigma1 n := by
  unfold sigma1
  exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩

theorem sigma_le_sq (n : ℕ) : sigma1 n ≤ n * n := by
  unfold sigma1
  calc ∑ d ∈ n.divisors, d ≤ ∑ _d ∈ n.divisors, n :=
        Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = n.divisors.card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

theorem sigma_bound (n : ℕ) : sigma1 n ≤ 7 * n + n * (n / 8) := by
  unfold sigma1
  rw [show ∑ d ∈ n.divisors, d = ∑ d ∈ n.divisors, n / d from
    (Nat.sum_div_divisors n (fun d => d)).symm]
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d < 8)]
  apply Nat.add_le_add
  · calc ∑ d ∈ n.divisors.filter (fun d => d < 8), n / d
        ≤ ∑ _d ∈ n.divisors.filter (fun d => d < 8), n :=
          Finset.sum_le_sum (fun d _ => Nat.div_le_self _ _)
      _ = (n.divisors.filter (fun d => d < 8)).card * n := by simp
      _ ≤ 7 * n := by
          apply Nat.mul_le_mul_right
          have : n.divisors.filter (fun d => d < 8) ⊆ Finset.Ioo 0 8 := by
            intro d hd
            simp only [Finset.mem_filter] at hd
            have := Nat.pos_of_mem_divisors hd.1
            simp only [Finset.mem_Ioo]; omega
          simpa using Finset.card_le_card this
  · calc ∑ d ∈ n.divisors.filter (fun d => ¬ d < 8), n / d
        ≤ ∑ _d ∈ n.divisors.filter (fun d => ¬ d < 8), n / 8 :=
          Finset.sum_le_sum (fun d hd => by
            simp only [Finset.mem_filter] at hd
            exact Nat.div_le_div_left (by omega) (by norm_num))
      _ = (n.divisors.filter (fun d => ¬ d < 8)).card * (n / 8) := by simp
      _ ≤ n * (n / 8) := by
          apply Nat.mul_le_mul_right
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
            (Nat.card_divisors_le_self n)

theorem two_pow_ge (s : ℕ) : (s + 4) ^ 2 ≤ 2 ^ (s + 4) := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    have e : (2:ℕ) ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by ring
    rw [e]
    have h2 : (k + 1 + 4) ^ 2 ≤ 2 * (k + 4) ^ 2 := by ring_nf; nlinarith
    omega

theorem pow_ineq (x t n : ℕ) (hx : 2 ≤ x) (ht : 1 ≤ t) (hn : n < x * (t + 1)) (h7 : 7 ≤ n) :
    n * n < 4 * x ^ (t + 1) := by
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with h | h | h
  · subst h
    have : n < 2 * x := by linarith
    have h' : n * n < (2 * x) * (2 * x) := Nat.mul_lt_mul'' this this
    have e : x ^ (1 + 1) = x * x := by ring
    rw [e]; nlinarith
  · subst h
    have h3 : n * n * n < 27 * (x * x * x) := by
      have : n < 3 * x := by linarith
      have h' : n * n < (3 * x) * (3 * x) := Nat.mul_lt_mul'' this this
      calc n * n * n < (3 * x) * (3 * x) * (3 * x) := Nat.mul_lt_mul'' h' this
        _ = 27 * (x * x * x) := by ring
    have : 7 * (n * n) ≤ n * n * n := by nlinarith
    have : x ^ (2 + 1) = x * x * x := by ring
    rw [this]; nlinarith
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
    have h1 : x ^ (s + 3 + 1) = x * x * x ^ (s + 2) := by ring
    have h2 : 2 ^ (s + 2) ≤ x ^ (s + 2) := Nat.pow_le_pow_left hx _
    have h3 := two_pow_ge s
    have h4 : (2:ℕ) ^ (s + 4) = 4 * 2 ^ (s + 2) := by ring
    have h5 : n * n < (x * (s + 4)) * (x * (s + 4)) := Nat.mul_lt_mul'' hn hn
    rw [h1]
    have h6 : (x * (s + 4)) * (x * (s + 4)) = x * x * ((s + 4) ^ 2) := by ring
    have h7' : x * x * ((s + 4) ^ 2) ≤ x * x * (4 * x ^ (s + 2)) := by
      apply Nat.mul_le_mul_left; omega
    calc n * n < x * x * ((s + 4) ^ 2) := by rw [← h6]; exact h5
      _ ≤ x * x * (4 * x ^ (s + 2)) := h7'
      _ = 4 * (x * x * x ^ (s + 2)) := by ring

theorem large_check (n : ℕ) (hn : 52 ≤ n) (q : ℕ) (hq : 2 ≤ q) (hqn : q ≤ n) :
    ¬ q ^ (n / q + 1) ∣ sigma1 n := by
  intro hd
  have hpos := sigma_pos n (by omega)
  have hle := Nat.le_of_dvd hpos hd
  have hb := sigma_bound n
  have hk : n - 4 * (n / 8) - 28 + 4 * (n / 8) + 28 = n := by omega
  have h4 : 4 * (7 * n + n * (n / 8)) ≤ n * n := by
    have : n * (4 * (n / 8) + 28) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have ht : 1 ≤ n / q := (Nat.one_le_div_iff (by omega)).mpr hqn
  have hlt : n < q * (n / q + 1) := Nat.lt_mul_div_succ n (by omega)
  have := pow_ineq q (n / q) n hq ht hlt (by omega)
  omega

theorem fact_fac (n p : ℕ) (hp : p.Prime) : n / p ≤ (Nat.factorial n).factorization p := by
  have h1 := Nat.factorization_factorial_mul hp (n := n / p)
  have h2 : (Nat.factorial (p * (n / p))) ∣ Nat.factorial n :=
    Nat.factorial_dvd_factorial (Nat.mul_div_le n p)
  have h3 := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr h2 p
  omega

theorem main (n : ℕ) (hn : 1 ≤ n) (h : ¬ sigma1 n ∣ Nat.factorial n)
    (H : ∀ q, q.Prime → q ≤ n → ¬ q ^ (n / q + 1) ∣ sigma1 n) :
    (sigma1 n / Nat.gcd (Nat.factorial n) (sigma1 n)).Prime := by
  set s := sigma1 n with hs
  set g := Nat.gcd (Nat.factorial n) s with hg
  set D := s / g with hD
  have spos : 0 < s := sigma_pos n hn
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ spos
  have hDg : D * g = s := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have Dpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at hDg; omega
    · exact h0
  have claim1 : ∀ p, p.Prime → p ∣ D → n < p := by
    intro p hp hpD
    by_contra hcon
    push Not at hcon
    have hfs : s.factorization p = D.factorization p + g.factorization p := by
      rw [← hDg, Nat.factorization_mul Dpos.ne' gpos.ne']; rfl
    have hDp : 1 ≤ D.factorization p :=
      (hp.dvd_iff_one_le_factorization Dpos.ne').mp hpD
    have hgf : g.factorization p = min ((Nat.factorial n).factorization p) (s.factorization p) := by
      rw [hg, Nat.factorization_gcd (Nat.factorial_ne_zero _) spos.ne']; rfl
    have hff := fact_fac n p hp
    have hge : n / p + 1 ≤ s.factorization p := by omega
    exact H p hp hcon ((hp.pow_dvd_iff_le_factorization spos.ne').mpr hge)
  have hD1 : D ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hDg
    apply h
    rw [← hDg]
    exact Nat.gcd_dvd_left _ _
  have hDle : D ≤ n * n := by
    calc D ≤ s := Nat.div_le_self _ _
      _ ≤ n * n := sigma_le_sq n
  set p := D.minFac
  have hp : p.Prime := Nat.minFac_prime hD1
  have hpD : p ∣ D := Nat.minFac_dvd D
  have hnp := claim1 p hp hpD
  obtain ⟨m, hm⟩ := hpD
  by_cases hm1 : m = 1
  · rw [hm, hm1, mul_one]; exact hp
  · exfalso
    have mpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hm; omega
      · exact h0
    have hr : m.minFac.Prime := Nat.minFac_prime hm1
    have hrD : m.minFac ∣ D := by
      rw [hm]; exact Dvd.dvd.mul_left (Nat.minFac_dvd m) _
    have hnr := claim1 _ hr hrD
    have hrm : m.minFac ≤ m := Nat.minFac_le mpos
    have : (n + 1) * (n + 1) ≤ p * m := Nat.mul_le_mul hnp (by omega)
    rw [← hm] at this
    nlinarith

end OeisA390815Sol

open OeisA390815 OeisA390815Sol in
theorem solution : type_of% @_root_.OeisA390815.den_prime := by
  intro n hn h
  rw [den_eq _ _ (sigma_pos n hn)]
  by_cases h3 : n = 3
  · subst h3
    have : sigma1 3 = 4 := by decide +kernel
    rw [this]
    norm_num [Nat.factorial]
  apply main n hn h
  intro q hq hqn
  by_cases hsmall : n < 52
  · exact small_check n hsmall h3 q (by omega) hq.two_le
  · exact large_check n (by omega) q hq.two_le hqn
