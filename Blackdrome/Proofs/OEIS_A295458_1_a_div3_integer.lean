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
import Blackdrome.Statements.OEIS_A295458_1

open Finset Nat

namespace Sol

def P (a M : ℕ) : ℕ := ∏ i ∈ range M, (6*i+a)

lemma count_lemma (q a c r : ℕ) (hq : Nat.Coprime q 6) (hr : r < q) (hc : c ≤ 6)
    (h : 6*r+a = c*q) (M : ℕ) :
    ((range M).filter (fun i => q ∣ 6*i+a)).card = (M+q-1-r)/q := by
  induction M with
  | zero =>
    simp only [range_zero, filter_empty, card_empty]
    rw [Nat.div_eq_of_lt]; omega
  | succ M ih =>
    have hiff : q ∣ 6*M+a ↔ q ∣ M+q-r := by
      have e : 6*(M+q-r) = (6*M+a) + (6-c)*q := by
        have : (6-c)*q + c*q = 6*q := by rw [← add_mul]; congr 1; omega
        omega
      constructor
      · intro hd
        have : q ∣ 6*(M+q-r) := by rw [e]; exact dvd_add hd (dvd_mul_left _ _)
        exact hq.dvd_of_dvd_mul_left this
      · intro hd
        have : q ∣ 6*(M+q-r) := dvd_mul_of_dvd_right hd _
        rw [e] at this
        exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp this
    have e2 : M+1+q-1-r = (M+q-1-r)+1 := by omega
    have e3 : M+q-1-r+1 = M+q-r := by omega
    rw [e2, Nat.succ_div, e3, range_add_one, filter_insert]
    by_cases hd : q ∣ 6*M+a
    · rw [if_pos hd, if_pos (hiff.mp hd), card_insert_of_notMem (by simp), ih]
    · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h)), ih, add_zero]

lemma fac_P (p a M b : ℕ) (hp : p.Prime) (ha : 0 < a) (hb : 6*M+a < b) :
    (P a M).factorization p = ∑ j ∈ Ico 1 b, ((range M).filter (fun i => p^j ∣ 6*i+a)).card := by
  unfold P
  rw [Nat.factorization_prod_apply (fun i _ => by omega)]
  have : ∀ i ∈ range M, (6*i+a).factorization p = ∑ j ∈ Ico 1 b, if p^j ∣ 6*i+a then 1 else 0 := by
    intro i hi
    rw [mem_range] at hi
    have hne : 6*i+a ≠ 0 := by omega
    rw [Nat.factorization_eq_card_pow_dvd _ hp, ← card_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      have := Nat.le_of_dvd (by omega) h3
      have := Nat.lt_pow_self (n := j) hp.one_lt
      omega
    · rintro ⟨⟨h1, _⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      have := Nat.le_of_dvd (by omega) h3
      have := Nat.lt_pow_self (n := j) hp.one_lt
      omega
  rw [sum_congr rfl this, sum_comm]
  exact sum_congr rfl fun j _ => (card_filter _ _).symm

lemma fac_fact (p m b : ℕ) (hp : p.Prime) (hb : m < b) :
    (m !).factorization p = ∑ j ∈ Ico 1 b, m / p^j := by
  exact Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) hb)

lemma ineqA (q m E F : ℕ) (hq : 5 ≤ q) (hm : m < 3*q)
    (hE : E = (10*m+5*q-3)/(6*q)) (hF : F = (8*m+q-3)/(6*q)) :
    5*m/q + 2*m/q + E + F ≤ 10*m/q := by
  have hq0 : 0 < q := by omega
  have h6 : 0 < 6*q := by omega
  have hB : 5*m/q = (10*m/q)/2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (5*m) q (by norm_num : 0 < 2)]
    congr 1; ring
  have hC : 2*m/q = (10*m/q)/5 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (2*m) q (by norm_num : 0 < 5)]
    congr 1; ring
  have a2 : 10*m < (10*m/q+1)*q := (Nat.div_lt_iff_lt_mul hq0).mp (Nat.lt_succ_self _)
  have hA : 10*m/q < 30 := (Nat.div_lt_iff_lt_mul hq0).mpr (by omega)
  have e1 : E*(6*q) ≤ 10*m+5*q-3 := by rw [hE]; exact Nat.div_mul_le_self _ _
  have f1 : F*(6*q) ≤ 8*m+q-3 := by rw [hF]; exact Nat.div_mul_le_self _ _
  have e2 : (6*E)*q < (10*m/q+1+5)*q := by
    have : (6*E)*q = E*(6*q) := by ring
    rw [this, add_mul]; omega
  have f2 : (30*F)*q < (4*(10*m/q)+4+5*1)*q := by
    have h1 : (30*F)*q = 5*(F*(6*q)) := by ring
    have h2 : (4*(10*m/q)+4+5*1)*q = 4*((10*m/q+1)*q) + 5*(1*q) := by ring
    rw [h1, h2]; omega
  have e3 := Nat.lt_of_mul_lt_mul_right e2
  have f3 := Nat.lt_of_mul_lt_mul_right f2
  rw [hB, hC]
  have tab : ∀ A < 30, A/2 + A/5 + (A+5)/6 + (4*A+3+5*1)/30 ≤ A := by decide
  generalize 10*m/q = A at *
  have hE2 : E ≤ (A+5)/6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hF2 : F ≤ (4*A+3+5*1)/30 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have t := tab A hA
  clear e1 f1 e2 f2 a2 hE hF hB hC tab
  omega

lemma ineqB (q m E F : ℕ) (hq : 5 ≤ q) (hm : m < 3*q)
    (hE : E = (10*m+q-3)/(6*q)) (hF : F = (8*m+5*q-3)/(6*q)) :
    5*m/q + 2*m/q + E + F ≤ 10*m/q := by
  have hq0 : 0 < q := by omega
  have h6 : 0 < 6*q := by omega
  have hB : 5*m/q = (10*m/q)/2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (5*m) q (by norm_num : 0 < 2)]
    congr 1; ring
  have hC : 2*m/q = (10*m/q)/5 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (2*m) q (by norm_num : 0 < 5)]
    congr 1; ring
  have a2 : 10*m < (10*m/q+1)*q := (Nat.div_lt_iff_lt_mul hq0).mp (Nat.lt_succ_self _)
  have hA : 10*m/q < 30 := (Nat.div_lt_iff_lt_mul hq0).mpr (by omega)
  have e1 : E*(6*q) ≤ 10*m+q-3 := by rw [hE]; exact Nat.div_mul_le_self _ _
  have f1 : F*(6*q) ≤ 8*m+5*q-3 := by rw [hF]; exact Nat.div_mul_le_self _ _
  have e2 : (6*E)*q < (10*m/q+1+1)*q := by
    have : (6*E)*q = E*(6*q) := by ring
    rw [this, add_mul]; omega
  have f2 : (30*F)*q < (4*(10*m/q)+4+5*5)*q := by
    have h1 : (30*F)*q = 5*(F*(6*q)) := by ring
    have h2 : (4*(10*m/q)+4+5*5)*q = 4*((10*m/q+1)*q) + 5*(5*q) := by ring
    rw [h1, h2]; omega
  have e3 := Nat.lt_of_mul_lt_mul_right e2
  have f3 := Nat.lt_of_mul_lt_mul_right f2
  rw [hB, hC]
  have tab : ∀ A < 30, A/2 + A/5 + (A+1)/6 + (4*A+3+5*5)/30 ≤ A := by decide
  generalize 10*m/q = A at *
  have hE2 : E ≤ (A+1)/6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hF2 : F ≤ (4*A+3+5*5)/30 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have t := tab A hA
  clear e1 f1 e2 f2 a2 hE hF hB hC tab
  omega

lemma shift (c n q u : ℕ) (hq : 0 < q) : (c*(3*q*u+n))/q = c*(3*u) + c*n/q := by
  have : c*(3*q*u+n) = c*n + q*(c*(3*u)) := by ring
  rw [this, Nat.add_mul_div_left _ _ hq, add_comm]

lemma shift6 (c d u m q : ℕ) (hq : 0 < q) (hd : 3 ≤ d) :
    (2*c*(3*q*u+m)+d*q-3)/(6*q) = c*u + (2*c*m+d*q-3)/(6*q) := by
  have : 3 ≤ d*q := le_trans hd (Nat.le_mul_of_pos_right d hq)
  have e : 2*c*(3*q*u+m) = 2*c*m + 6*q*(c*u) := by ring
  have e' : 2*c*(3*q*u+m)+d*q-3 = (2*c*m+d*q-3) + 6*q*(c*u) := by omega
  rw [e', Nat.add_mul_div_left _ _ (by omega), add_comm]

lemma key (q n M1 M2 : ℕ) (hq : 5 ≤ q) (hc : Nat.Coprime q 6)
    (hM : (6*M1 = 10*n+2 ∧ 6*M2+2 = 8*n ∧ n % 3 = 1) ∨
          (6*M1 = 8*n+2 ∧ 6*M2+2 = 10*n ∧ n % 3 = 2)) :
    (5*n)/q + (2*n)/q + ((range M1).filter (fun i => q ∣ 6*i+1)).card
      + ((range M2).filter (fun i => q ∣ 6*i+5)).card ≤ (10*n)/q := by
  have hq0 : 0 < q := by omega
  have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by
    have h2 : ¬ 2 ∣ q := fun h => by
      have := Nat.dvd_gcd h (by norm_num : 2 ∣ 6)
      rw [hc] at this; omega
    have h3 : ¬ 3 ∣ q := fun h => by
      have := Nat.dvd_gcd h (by norm_num : 3 ∣ 6)
      rw [hc] at this; omega
    omega
  obtain ⟨u, m, hm, rfl⟩ : ∃ u m, m < 3*q ∧ n = 3*q*u+m :=
    ⟨n/(3*q), n%(3*q), Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  rw [shift 5 m q u hq0, shift 2 m q u hq0, shift 10 m q u hq0]
  rcases hM with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · rcases hq6 with h | h
    · rw [count_lemma q 1 1 ((q-1)/6) hc (by omega) (by omega) (by omega),
          count_lemma q 5 5 ((5*q-5)/6) hc (by omega) (by omega) (by omega)]
      have c1 : (M1+q-1-(q-1)/6)/q = (2*5*(3*q*u+m)+5*q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; congr 1; omega
      have c2 : (M2+q-1-(5*q-5)/6)/q = (2*4*(3*q*u+m)+q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; clear c1; congr 1; omega
      have e : (2*4*(3*q*u+m)+q-3)/(6*q) = 4*u + (2*4*m+q-3)/(6*q) := by
        clear c1 c2
        have e' : 2*4*(3*q*u+m)+q-3 = (2*4*m+q-3) + 6*q*(4*u) := by
          have : 2*4*(3*q*u+m) = 2*4*m + 6*q*(4*u) := by ring
          omega
        rw [e', Nat.add_mul_div_left _ _ (by omega), add_comm]
      rw [c1, c2, shift6 5 5 u m q hq0 (by norm_num), e]
      have := ineqA q m ((2*5*m+5*q-3)/(6*q)) ((2*4*m+q-3)/(6*q)) hq hm
        (by norm_num) (by norm_num)
      clear * - this
      omega
    · rw [count_lemma q 1 5 ((5*q-1)/6) hc (by omega) (by omega) (by omega),
          count_lemma q 5 1 ((q-5)/6) hc (by omega) (by omega) (by omega)]
      have c1 : (M1+q-1-(5*q-1)/6)/q = (2*5*(3*q*u+m)+q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; congr 1; omega
      have c2 : (M2+q-1-(q-5)/6)/q = (2*4*(3*q*u+m)+5*q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; clear c1; congr 1; omega
      have e : (2*5*(3*q*u+m)+q-3)/(6*q) = 5*u + (2*5*m+q-3)/(6*q) := by
        clear c1 c2
        have e' : 2*5*(3*q*u+m)+q-3 = (2*5*m+q-3) + 6*q*(5*u) := by
          have : 2*5*(3*q*u+m) = 2*5*m + 6*q*(5*u) := by ring
          omega
        rw [e', Nat.add_mul_div_left _ _ (by omega), add_comm]
      rw [c1, c2, shift6 4 5 u m q hq0 (by norm_num), e]
      have := ineqB q m ((2*5*m+q-3)/(6*q)) ((2*4*m+5*q-3)/(6*q)) hq hm
        (by norm_num) (by norm_num)
      clear * - this
      omega
  · rcases hq6 with h | h
    · rw [count_lemma q 1 1 ((q-1)/6) hc (by omega) (by omega) (by omega),
          count_lemma q 5 5 ((5*q-5)/6) hc (by omega) (by omega) (by omega)]
      have c1 : (M1+q-1-(q-1)/6)/q = (2*4*(3*q*u+m)+5*q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; congr 1; omega
      have c2 : (M2+q-1-(5*q-5)/6)/q = (2*5*(3*q*u+m)+q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; clear c1; congr 1; omega
      have e : (2*5*(3*q*u+m)+q-3)/(6*q) = 5*u + (2*5*m+q-3)/(6*q) := by
        clear c1 c2
        have e' : 2*5*(3*q*u+m)+q-3 = (2*5*m+q-3) + 6*q*(5*u) := by
          have : 2*5*(3*q*u+m) = 2*5*m + 6*q*(5*u) := by ring
          omega
        rw [e', Nat.add_mul_div_left _ _ (by omega), add_comm]
      rw [c1, c2, shift6 4 5 u m q hq0 (by norm_num), e]
      have := ineqB q m ((2*5*m+q-3)/(6*q)) ((2*4*m+5*q-3)/(6*q)) hq hm
        (by norm_num) (by norm_num)
      clear * - this
      omega
    · rw [count_lemma q 1 5 ((5*q-1)/6) hc (by omega) (by omega) (by omega),
          count_lemma q 5 1 ((q-5)/6) hc (by omega) (by omega) (by omega)]
      have c1 : (M1+q-1-(5*q-1)/6)/q = (2*4*(3*q*u+m)+q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; congr 1; omega
      have c2 : (M2+q-1-(q-5)/6)/q = (2*5*(3*q*u+m)+5*q-3)/(6*q) := by
        rw [← Nat.mul_div_mul_left _ q (by norm_num : 0 < 6)]; clear c1; congr 1; omega
      have e : (2*4*(3*q*u+m)+q-3)/(6*q) = 4*u + (2*4*m+q-3)/(6*q) := by
        clear c1 c2
        have e' : 2*4*(3*q*u+m)+q-3 = (2*4*m+q-3) + 6*q*(4*u) := by
          have : 2*4*(3*q*u+m) = 2*4*m + 6*q*(4*u) := by ring
          omega
        rw [e', Nat.add_mul_div_left _ _ (by omega), add_comm]
      rw [c1, c2, shift6 5 5 u m q hq0 (by norm_num), e]
      have := ineqA q m ((2*5*m+5*q-3)/(6*q)) ((2*4*m+q-3)/(6*q)) hq hm
        (by norm_num) (by norm_num)
      clear * - this
      omega

lemma P_pos (a M : ℕ) (ha : 0 < a) : 0 < P a M := prod_pos fun i _ => by omega

lemma not_dvd_P (p a M : ℕ) (hp : p.Prime) (h : ∀ i, ¬ p ∣ 6*i+a) : (P a M).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  unfold P
  rw [hp.prime.dvd_finsetProd_iff]
  rintro ⟨i, _, hi⟩
  exact h i hi

lemma dvd_main (n M1 M2 : ℕ)
    (hM : (6*M1 = 10*n+2 ∧ 6*M2+2 = 8*n ∧ n % 3 = 1) ∨
          (6*M1 = 8*n+2 ∧ 6*M2+2 = 10*n ∧ n % 3 = 2)) :
    2*8^n*(5*n)!*(2*n)!*P 1 M1*P 5 M2 ∣ 27^n*(10*n)! := by
  have hn : n ≠ 0 := by omega
  have h1 := P_pos 1 M1 (by norm_num)
  have h5 := P_pos 5 M2 (by norm_num)
  have f1 := Nat.factorial_pos (5*n)
  have f2 := Nat.factorial_pos (2*n)
  have f3 := Nat.factorial_pos (10*n)
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  rw [Nat.factorization_mul (by positivity) h5.ne', Nat.factorization_mul (by positivity) h1.ne',
    Nat.factorization_mul (by positivity) f2.ne', Nat.factorization_mul (by positivity) f1.ne',
    Nat.factorization_mul (by norm_num) (by positivity),
    Nat.factorization_mul (by positivity) f3.ne']
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have mono : ((5*n)!).factorization p + 0 ≤ ((10*n)!).factorization p := by
    have := (Nat.factorization_le_iff_dvd f1.ne' f3.ne').mpr
      (Nat.factorial_dvd_factorial (by omega : 5*n ≤ 10*n))
    simpa using this p
  by_cases hp2 : p = 2
  · subst hp2
    rw [not_dvd_P 2 1 M1 hp (fun i => by omega), not_dvd_P 2 5 M2 hp (fun i => by omega)]
    have a2 : (2:ℕ).factorization 2 = 1 := Nat.Prime.factorization_self hp
    have a8 : (8:ℕ).factorization 2 = 3 := by
      rw [show (8:ℕ) = 2^3 by norm_num, Nat.factorization_pow]; simp [a2]
    have a27 : (27:ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have l : ((2*n)!).factorization 2 < 2*n := by
      rw [Nat.factorization_def _ hp]
      haveI := Fact.mk hp
      exact padicValNat_factorial_lt_of_ne_zero _ (by omega)
    have e : ((10*n)!).factorization 2 = ((5*n)!).factorization 2 + 5*n := by
      have := Nat.factorization_factorial_mul (n := 5*n) hp
      rw [show 2*(5*n) = 10*n by ring] at this
      exact this
    rw [a2, a8, a27, e]
    omega
  by_cases hp3 : p = 3
  · subst hp3
    rw [not_dvd_P 3 1 M1 hp (fun i => by omega), not_dvd_P 3 5 M2 hp (fun i => by omega)]
    have a2 : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have a8 : (8:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have a27 : (27:ℕ).factorization 3 = 3 := by
      rw [show (27:ℕ) = 3^3 by norm_num, Nat.factorization_pow]; simp [Nat.Prime.factorization_self hp]
    have l : ((2*n)!).factorization 3 < 2*n := by
      rw [Nat.factorization_def _ hp]
      haveI := Fact.mk hp
      exact padicValNat_factorial_lt_of_ne_zero _ (by omega)
    rw [a2, a8, a27]
    omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have : p ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
    omega
  have a2 : (2:ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)
  have a8 : (8:ℕ).factorization p = 0 := by
    rw [show (8:ℕ) = 2^3 by norm_num, Nat.factorization_pow]; simp [a2]
  rw [a2, a8]
  have cop : Nat.Coprime p 6 := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have : p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl
    · omega
    · norm_num at hp
  obtain ⟨b, hb⟩ : ∃ b, b = 60*n+60 := ⟨_, rfl⟩
  rw [fac_fact p (5*n) b hp (by omega), fac_fact p (2*n) b hp (by omega),
    fac_fact p (10*n) b hp (by omega), fac_P p 1 M1 b hp (by norm_num) (by omega),
    fac_P p 5 M2 b hp (by norm_num) (by omega)]
  simp only [mul_zero, zero_add]
  have hs : ∑ j ∈ Ico 1 b, (5*n/p^j + 2*n/p^j + ((range M1).filter (fun i => p^j ∣ 6*i+1)).card
      + ((range M2).filter (fun i => p^j ∣ 6*i+5)).card) ≤ ∑ j ∈ Ico 1 b, 10*n/p^j := by
    refine sum_le_sum fun j hj => ?_
    rw [mem_Ico] at hj
    have : 5 ≤ p^j := le_trans hp5 (Nat.le_self_pow (by omega) p)
    exact key (p^j) n M1 M2 this (Nat.Coprime.pow_left _ cop) hM
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hs
  clear * - hs
  omega
lemma gamma_shift (a : ℕ) (ha : 0 < a) (M : ℕ) :
    Real.Gamma ((a:ℝ)/6 + M) = (P a M : ℝ) / 6^M * Real.Gamma ((a:ℝ)/6) := by
  induction M with
  | zero => simp [P]
  | succ M ih =>
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have : (a:ℝ)/6 + (M+1 : ℕ) = ((a:ℝ)/6 + M) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity), ih]
    have : P a (M+1) = P a M * (6*M+a) := by unfold P; rw [prod_range_succ]
    rw [this]; push_cast; rw [pow_succ]; field_simp; ring

lemma dup (y : ℝ) (hy : 0 ≤ y) :
    Real.Gamma (y+1) / Real.Gamma (2*y+1) = (2:ℝ)^(-(2*y)) * Real.sqrt Real.pi / Real.Gamma (y+1/2) := by
  have h := Real.Gamma_mul_Gamma_add_half (y+1/2)
  rw [show y+1/2+1/2 = y+1 by ring, show 2*(y+1/2) = 2*y+1 by ring,
    show 1-(2*y+1) = -(2*y) by ring] at h
  have a : Real.Gamma (2*y+1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have b : Real.Gamma (y+1/2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [div_eq_div_iff a b]
  linear_combination h

lemma fact_nat (m : ℕ) (x : ℝ) (h : x = m) : OeisA295458.fact x = (m ! : ℝ) := by
  subst h; exact Real.Gamma_nat_eq_factorial m

lemma finish (n M1 M2 : ℕ)
    (hM : (6*M1 = 10*n+2 ∧ 6*M2+2 = 8*n ∧ n % 3 = 1) ∨
          (6*M1 = 8*n+2 ∧ 6*M2+2 = 10*n ∧ n % 3 = 2))
    (hG : Real.Gamma (5*(n:ℝ)/3+1/2) * Real.Gamma (4*(n:ℝ)/3+1/2)
      = Real.Gamma (((1:ℕ):ℝ)/6 + M1) * Real.Gamma (((5:ℕ):ℝ)/6 + M2)) :
    ∃ z : ℤ, OeisA295458.fact (10*(n : ℝ))*OeisA295458.fact (5*(n : ℝ)/3)*OeisA295458.fact (4*(n : ℝ)/3) / (OeisA295458.fact (5*(n : ℝ))*OeisA295458.fact (10*(n : ℝ)/3)*OeisA295458.fact (8*(n : ℝ)/3)*OeisA295458.fact (2*(n : ℝ))) = z := by
  obtain ⟨k, hk⟩ := dvd_main n M1 M2 hM
  refine ⟨(k:ℤ), ?_⟩
  rw [fact_nat (10*n) _ (by push_cast; ring), fact_nat (5*n) (5*(n:ℝ)) (by push_cast; ring),
    fact_nat (2*n) (2*(n:ℝ)) (by push_cast; ring)]
  unfold OeisA295458.fact
  have d1 := dup (5*(n:ℝ)/3) (by positivity)
  have d2 := dup (4*(n:ℝ)/3) (by positivity)
  rw [show 2*(5*(n:ℝ)/3) = 10*(n:ℝ)/3 by ring] at d1
  rw [show 2*(4*(n:ℝ)/3) = 8*(n:ℝ)/3 by ring] at d2
  have regroup : ∀ a b c d e f g : ℝ, a*b*c/(d*e*f*g) = a/(d*g) * ((b/e) * (c/f)) := by
    intros; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [regroup, d1, d2]
  have comb : ∀ a b c d s : ℝ, a*s/b * (c*s/d) = (a*c) * (s*s) / (b*d) := by
    intros; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [comb, hG, Real.mul_self_sqrt Real.pi_pos.le, ← Real.rpow_add (by norm_num)]
  have e2 : (2:ℝ)^(-(10*(n:ℝ)/3) + -(8*(n:ℝ)/3)) = ((64:ℝ)^n)⁻¹ := by
    rw [show -(10*(n:ℝ)/3) + -(8*(n:ℝ)/3) = -((6*n : ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul]
    norm_num
  rw [e2, gamma_shift 1 (by norm_num), gamma_shift 5 (by norm_num)]
  have refl : Real.Gamma (((1:ℕ):ℝ)/6) * Real.Gamma (((5:ℕ):ℝ)/6) = 2 * Real.pi := by
    have := Real.Gamma_mul_Gamma_one_sub (1/6)
    rw [show Real.pi * (1/6) = Real.pi/6 by ring, Real.sin_pi_div_six,
      show (1:ℝ) - 1/6 = 5/6 by norm_num] at this
    push_cast; rw [this]; ring
  have regroup2 : ∀ a b c d : ℝ, a * c * (b * d) = a * b * (c * d) := by intros; ring
  rw [regroup2, refl]
  have h6 : (6:ℝ)^M1 * 6^M2 = 216^n := by
    rw [← pow_add, show M1+M2 = 3*n by omega, pow_mul]; norm_num
  have h1 : (P 1 M1 : ℝ) ≠ 0 := by exact_mod_cast (P_pos 1 M1 (by norm_num)).ne'
  have h5 : (P 5 M2 : ℝ) ≠ 0 := by exact_mod_cast (P_pos 5 M2 (by norm_num)).ne'
  have hk' : (27:ℝ)^n * ((10*n)! : ℝ)
      = 2*8^n*((5*n)! : ℝ)*((2*n)! : ℝ)*(P 1 M1 : ℝ)*(P 5 M2 : ℝ) * k := by exact_mod_cast hk
  have hpow : (216:ℝ)^n * 8^n = 27^n * 64^n := by rw [← mul_pow, ← mul_pow]; norm_num
  have g1 : (P 1 M1 : ℝ)/6^M1 * ((P 5 M2 : ℝ)/6^M2) = (P 1 M1 : ℝ) * P 5 M2 / 216^n := by
    rw [_root_.div_mul_div_comm, h6]
  rw [g1]
  have f5 : ((5*n)! : ℝ) ≠ 0 := by positivity
  have f2 : ((2*n)! : ℝ) ≠ 0 := by positivity
  have pi0 := Real.pi_pos.ne'
  push_cast
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (8:ℝ) ≠ 0))
  linear_combination ((10*n)! : ℝ) * hpow + (64:ℝ)^n * hk'

lemma zero_case (k : ℕ) :
    (15*k)! * (10*k)! * (8*k)! * (6*k)! ∣ (30*k)! * (5*k)! * (4*k)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  obtain ⟨b, hb⟩ : ∃ b, b = 30*k+1 := ⟨_, rfl⟩
  rw [fac_fact p (15*k) b hp (by omega), fac_fact p (10*k) b hp (by omega),
    fac_fact p (8*k) b hp (by omega), fac_fact p (6*k) b hp (by omega),
    fac_fact p (30*k) b hp (by omega), fac_fact p (5*k) b hp (by omega),
    fac_fact p (4*k) b hp (by omega)]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hq : 0 < p^j := pow_pos hp.pos _
  generalize p^j = q at *
  obtain ⟨u, m, hm, rfl⟩ : ∃ u m, m < q ∧ k = q*u+m :=
    ⟨k/q, k%q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have s : ∀ c, c*(q*u+m)/q = c*u + c*m/q := by
    intro c
    rw [show c*(q*u+m) = c*m + q*(c*u) by ring, Nat.add_mul_div_left _ _ hq, add_comm]
  simp only [s]
  suffices 15*m/q + 10*m/q + 8*m/q + 6*m/q ≤ 30*m/q + 5*m/q + 4*m/q by omega
  have d : ∀ c d, c*d = 30 → c*m/q = (30*m/q)/d := by
    intro c d h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (c*m) q hd]
    congr 1
    rw [← h]; ring
  rw [d 15 2 rfl, d 10 3 rfl, d 6 5 rfl, d 5 6 rfl]
  have a8 : 8*m/q < 8 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have a4 : 4*m/q = (8*m/q)/2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (4*m) q (by norm_num : 0 < 2)]
    congr 1; ring
  have a30 : 30*m/q < 30 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have l2 : 30*m < (30*m/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have r1 : (8*m/q)*q ≤ 8*m := Nat.div_mul_le_self _ _
  have l1 : (30*m/q)*q ≤ 30*m := Nat.div_mul_le_self _ _
  have r2 : 8*m < (8*m/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have u1 : (15*(8*m/q))*q < (4*(30*m/q)+4)*q := by
    have h1 : (15*(8*m/q))*q = 15*((8*m/q)*q) := by ring
    have h2 : (4*(30*m/q)+4)*q = 4*((30*m/q+1)*q) := by ring
    rw [h1, h2]; omega
  have u2 : (4*(30*m/q))*q < (15*(8*m/q)+15)*q := by
    have h1 : (4*(30*m/q))*q = 4*((30*m/q)*q) := by ring
    have h2 : (15*(8*m/q)+15)*q = 15*((8*m/q+1)*q) := by ring
    rw [h1, h2]; omega
  have v1 := Nat.lt_of_mul_lt_mul_right u1
  have v2 := Nat.lt_of_mul_lt_mul_right u2
  rw [a4]
  have tab : ∀ A < 30, ∀ B < 8, 15*B < 4*A+4 → 4*A < 15*B+15 →
      A/2 + A/3 + B + A/5 ≤ A + A/6 + B/2 := by decide
  exact tab _ a30 _ a8 v1 v2

end Sol

open Sol in
theorem solution : type_of% @_root_.OeisA295458.a_div3_integer := by
  intro n
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3, by omega⟩
  · obtain ⟨z, hz⟩ := zero_case k
    refine ⟨(z:ℤ), ?_⟩
    rw [fact_nat (30*k) _ (by push_cast; ring), fact_nat (5*k) (5*(((3*k : ℕ)):ℝ)/3) (by push_cast; ring),
      fact_nat (4*k) (4*(((3*k : ℕ)):ℝ)/3) (by push_cast; ring),
      fact_nat (15*k) (5*(((3*k : ℕ)):ℝ)) (by push_cast; ring),
      fact_nat (10*k) (10*(((3*k : ℕ)):ℝ)/3) (by push_cast; ring),
      fact_nat (8*k) (8*(((3*k : ℕ)):ℝ)/3) (by push_cast; ring),
      fact_nat (6*k) (2*(((3*k : ℕ)):ℝ)) (by push_cast; ring)]
    rw [div_eq_iff (by positivity)]
    have : (((30*k)! : ℝ)) * (5*k)! * (4*k)! = ((15*k)! : ℝ) * (10*k)! * (8*k)! * (6*k)! * z := by
      exact_mod_cast hz
    rw [this]; push_cast; ring
  · refine finish (3*k+1) (5*k+2) (4*k+1) (Or.inl (by omega)) ?_
    congr 2 <;> push_cast <;> ring
  · refine finish (3*k+2) (4*k+3) (5*k+3) (Or.inr (by omega)) ?_
    rw [mul_comm]
    congr 2 <;> push_cast <;> ring
