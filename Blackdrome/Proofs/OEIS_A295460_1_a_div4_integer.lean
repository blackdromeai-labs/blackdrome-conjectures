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
import Blackdrome.Statements.OEIS_A295460_1

open Finset Nat

namespace Sol

def N (m : ℕ) : ℕ := (m+3)/4
def P (m : ℕ) : ℕ := ∏ j ∈ range (N m), (m - 4*j)
noncomputable def G (m : ℕ) : ℝ := Real.Gamma ((m:ℝ)/4 - N m + 1)

lemma N_add (m : ℕ) : N (m+4) = N m + 1 := by unfold N; omega

lemma P_add (m : ℕ) : P (m+4) = P m * (m+4) := by
  unfold P
  rw [N_add, prod_range_succ']
  congr 1
  apply prod_congr rfl
  intro j _
  omega

lemma G_eq (a b : ℕ) (h : a % 4 = b % 4) : G a = G b := by
  have h1 : a + 4 * N b = b + 4 * N a := by unfold N; omega
  have h2 : (a:ℝ) + 4 * N b = b + 4 * N a := by exact_mod_cast h1
  unfold G
  congr 1
  linarith

lemma G_pos (m : ℕ) : 0 < G m := by
  apply Real.Gamma_pos_of_pos
  have h1 : 4 * N m ≤ m + 3 := by unfold N; omega
  have h2 : (4:ℝ) * N m ≤ m + 3 := by exact_mod_cast h1
  linarith

lemma fact_eq (m : ℕ) : OeisA295460.fact ((m:ℝ)/4) = G m * P m / 4^(N m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 4
    · by_cases h0 : m = 0
      · subst h0
        simp [OeisA295460.fact, G, N, P]
      have hN : N m = 1 := by unfold N; omega
      have hP : P m = m := by simp [P, hN]
      have hm0 : (m:ℝ)/4 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 h0) (by norm_num)
      unfold OeisA295460.fact G
      rw [hN, hP, Real.Gamma_add_one hm0, Nat.cast_one, sub_add_cancel]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m-4, by omega⟩
      have hG : G (k+4) = G k := G_eq _ _ (by omega)
      have e : (((k+4 : ℕ)):ℝ)/4 = (k:ℝ)/4 + 1 := by push_cast; ring
      have step : OeisA295460.fact ((k:ℝ)/4 + 1) = ((k:ℝ)/4+1) * OeisA295460.fact ((k:ℝ)/4) := by
        unfold OeisA295460.fact
        rw [Real.Gamma_add_one]
        positivity
      rw [e, step, ih k (by omega), hG, P_add, N_add, pow_succ]
      push_cast
      ring

lemma P_pos (m : ℕ) : 0 < P m := by
  apply prod_pos
  intro j hj
  rw [mem_range] at hj
  unfold N at hj
  omega

def r (q m : ℕ) : ℕ := if (q*m) % 4 = 0 then 4 else (q*m)%4

def cnt (q m : ℕ) : ℕ := ((range (N m)).filter (fun j => q ∣ m - 4*j)).card

lemma key (q m : ℕ) (hq : q % 2 = 1) : (m + (4 - r q m) * q) % 4 = 0 := by
  unfold r
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h <;> rcases hm with h' | h' | h' | h' <;>
    simp [Nat.add_mod, Nat.mul_mod, h, h']

lemma cnt_eq (q m : ℕ) (hq : q % 2 = 1) : cnt q m = (m + (4 - r q m) * q) / (4*q) := by
  have hq0 : 0 < q := by omega
  have hcop : Nat.Coprime 4 q := by
    have : Nat.Coprime 2 q := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hq)
    exact Nat.Coprime.pow_left 2 this
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 4
    · have hk := key q m hq
      by_cases h0 : m = 0
      · subst h0
        simp [cnt, N, r]
      have hN : N m = 1 := by unfold N; omega
      have hr : 1 ≤ r q m ∧ r q m ≤ 4 := by unfold r; split <;> omega
      have hle : (4 - r q m) * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
      unfold cnt
      rw [hN, range_one, filter_singleton]
      simp only [mul_zero, Nat.sub_zero]
      split
      · rename_i hd
        have hqm : q ≤ m := Nat.le_of_dvd (by omega) hd
        have h4q : 4*q ∣ m + (4 - r q m) * q :=
          hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hk) (dvd_add hd (dvd_mul_left _ _))
        have := Nat.le_of_dvd (by omega) h4q
        rw [card_singleton]
        symm
        apply Nat.div_eq_of_lt_le <;> omega
      · rename_i hd
        rw [card_empty]
        symm
        apply Nat.div_eq_of_lt
        have hq1 : q ≠ 1 := by rintro rfl; exact hd (one_dvd _)
        have hne : m + (4 - r q m) * q ≠ 4 * q := by
          intro h
          apply hd
          have h1 : q ∣ m + (4 - r q m) * q := h ▸ dvd_mul_left _ _
          exact (Nat.dvd_add_left (dvd_mul_left _ _)).1 h1
        have hmq : m < q := by
          by_contra hc
          have : m = 3 ∧ q = 3 := by omega
          exact hd (by rw [this.1, this.2])
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m-4, by omega⟩
      have hr : r q (k+4) = r q k := by
        unfold r
        have : q * (k+4) % 4 = q * k % 4 := by rw [mul_add]; omega
        rw [this]
      have hstep : cnt q (k+4) = cnt q k + if q ∣ k+4 then 1 else 0 := by
        unfold cnt
        rw [N_add, card_filter, card_filter, sum_range_succ']
        congr 1
        apply sum_congr rfl
        intro j _
        have : k + 4 - 4*(j+1) = k - 4*j := by omega
        rw [this]
      rw [hstep, ih k (by omega), hr]
      have hk := key q (k+4) hq
      rw [hr] at hk
      set t := (4 - r q k) * q with ht
      have e : k + 4 + t = (k + t) + 4 := by omega
      have hk' : (k+t) % 4 = 0 := by omega
      have hiff : q ∣ k+4 ↔ 4*q ∣ (k+t)+4 := by
        rw [← e]
        constructor
        · intro h
          exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hk) (dvd_add h (ht ▸ dvd_mul_left _ _))
        · intro h
          have h1 : q ∣ k+4+t := dvd_trans (dvd_mul_left _ _) h
          exact (Nat.dvd_add_left (ht ▸ dvd_mul_left _ _)).1 h1
      rw [e]
      obtain ⟨s, hs⟩ : ∃ s, k + t = 4 * s := ⟨(k+t)/4, by omega⟩
      have e2 : (k+t+4)/(4*q) = (s+1)/q := by
        rw [hs, show 4*s+4 = 4*(s+1) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 4)]
      have e3 : (k+t)/(4*q) = s/q := by
        rw [hs, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 4)]
      have e4 : (4*q ∣ k+t+4) ↔ q ∣ s+1 := by
        rw [hs, show 4*s+4 = 4*(s+1) by ring]
        exact Nat.mul_dvd_mul_iff_left (by norm_num)
      rw [e2, e3, Nat.succ_div]
      simp only [hiff, e4]

def T (a e k : ℕ) : ℕ := (k/(60/a) + 4 - (if (a*e)%4 = 0 then 4 else (a*e)%4))/4

lemma fin0 : ∀ e < 4, ∀ j < 20, T 15 e (0+j) + T 10 e (0+j) + T 6 e (0+j) + T 4 e (0+j)
    ≤ T 30 e (0+j) + T 3 e (0+j) + T 2 e (0+j) := by
  decide

lemma fin1 : ∀ e < 4, ∀ j < 20, T 15 e (20+j) + T 10 e (20+j) + T 6 e (20+j) + T 4 e (20+j)
    ≤ T 30 e (20+j) + T 3 e (20+j) + T 2 e (20+j) := by
  decide

lemma fin2 : ∀ e < 4, ∀ j < 20, T 15 e (40+j) + T 10 e (40+j) + T 6 e (40+j) + T 4 e (40+j)
    ≤ T 30 e (40+j) + T 3 e (40+j) + T 2 e (40+j) := by
  decide

lemma fin3 : ∀ e < 4, ∀ j < 20, T 15 e (60+j) + T 10 e (60+j) + T 6 e (60+j) + T 4 e (60+j)
    ≤ T 30 e (60+j) + T 3 e (60+j) + T 2 e (60+j) := by
  decide

lemma fin4 : ∀ e < 4, ∀ j < 20, T 15 e (80+j) + T 10 e (80+j) + T 6 e (80+j) + T 4 e (80+j)
    ≤ T 30 e (80+j) + T 3 e (80+j) + T 2 e (80+j) := by
  decide

lemma fin5 : ∀ e < 4, ∀ j < 20, T 15 e (100+j) + T 10 e (100+j) + T 6 e (100+j) + T 4 e (100+j)
    ≤ T 30 e (100+j) + T 3 e (100+j) + T 2 e (100+j) := by
  decide

lemma fin6 : ∀ e < 4, ∀ j < 20, T 15 e (120+j) + T 10 e (120+j) + T 6 e (120+j) + T 4 e (120+j)
    ≤ T 30 e (120+j) + T 3 e (120+j) + T 2 e (120+j) := by
  decide

lemma fin7 : ∀ e < 4, ∀ j < 20, T 15 e (140+j) + T 10 e (140+j) + T 6 e (140+j) + T 4 e (140+j)
    ≤ T 30 e (140+j) + T 3 e (140+j) + T 2 e (140+j) := by
  decide

lemma fin8 : ∀ e < 4, ∀ j < 20, T 15 e (160+j) + T 10 e (160+j) + T 6 e (160+j) + T 4 e (160+j)
    ≤ T 30 e (160+j) + T 3 e (160+j) + T 2 e (160+j) := by
  decide

lemma fin9 : ∀ e < 4, ∀ j < 20, T 15 e (180+j) + T 10 e (180+j) + T 6 e (180+j) + T 4 e (180+j)
    ≤ T 30 e (180+j) + T 3 e (180+j) + T 2 e (180+j) := by
  decide

lemma fin10 : ∀ e < 4, ∀ j < 20, T 15 e (200+j) + T 10 e (200+j) + T 6 e (200+j) + T 4 e (200+j)
    ≤ T 30 e (200+j) + T 3 e (200+j) + T 2 e (200+j) := by
  decide

lemma fin11 : ∀ e < 4, ∀ j < 20, T 15 e (220+j) + T 10 e (220+j) + T 6 e (220+j) + T 4 e (220+j)
    ≤ T 30 e (220+j) + T 3 e (220+j) + T 2 e (220+j) := by
  decide

lemma finite : ∀ e < 4, ∀ k < 240, T 15 e k + T 10 e k + T 6 e k + T 4 e k ≤ T 30 e k + T 3 e k + T 2 e k := by
  intro e he k hk
  obtain ⟨i, j, hj, hi, rfl⟩ : ∃ i j, j < 20 ∧ i < 12 ∧ k = 20*i+j :=
    ⟨k/20, k%20, by omega, by omega, by omega⟩
  interval_cases i
  · exact fin0 e he j hj
  · exact fin1 e he j hj
  · exact fin2 e he j hj
  · exact fin3 e he j hj
  · exact fin4 e he j hj
  · exact fin5 e he j hj
  · exact fin6 e he j hj
  · exact fin7 e he j hj
  · exact fin8 e he j hj
  · exact fin9 e he j hj
  · exact fin10 e he j hj
  · exact fin11 e he j hj

lemma term (q n a : ℕ) (hq : q % 2 = 1) (ha : a ∣ 60) (ha0 : 0 < a) :
    cnt q (a*n) = a * ((60*n/q)/240) + T a ((q*n)%4) ((60*n/q)%240) := by
  have hq0 : 0 < q := by omega
  rw [cnt_eq q _ hq]
  obtain ⟨d, hd⟩ := ha
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hr : r q (a*n) = if (a*((q*n)%4))%4 = 0 then 4 else (a*((q*n)%4))%4 := by
    unfold r
    have : q*(a*n) % 4 = (a*((q*n)%4))%4 := by
      rw [Nat.mul_mod_mod]; congr 1; ring
    rw [this]
  have hr4 : r q (a*n) ≤ 4 := by unfold r; split <;> omega
  unfold T
  rw [← hr]
  set R := r q (a*n)
  have h1 : (a*n + (4-R)*q)/(4*q) = (a*n/q + (4-R))/4 := by
    rw [mul_comm 4 q, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hq0]
  have h2 : a*n/q = (60*n/q)/d := by
    rw [Nat.div_div_eq_div_mul, hd, mul_assoc, mul_comm q d,
      show a*(d*n) = d*(a*n) by ring, Nat.mul_div_mul_left _ _ hd0]
  have h3 : 60/a = d := by rw [hd, Nat.mul_div_cancel_left _ ha0]
  rw [h1, h2, h3]
  set k := 60*n/q
  have h4 : k/d = k%240/d + 4*(a*(k/240)) := by
    have : k = k%240 + d * (4*(a*(k/240))) := by
      have : d * (4*(a*(k/240))) = 240*(k/240) := by
        rw [show d * (4*(a*(k/240))) = 4*(a*d)*(k/240) by ring, ← hd]
      omega
    conv_lhs => rw [this]
    rw [Nat.add_mul_div_left _ _ hd0]
  rw [h4]
  generalize k%240/d = x
  generalize a*(k/240) = y
  omega

lemma cnt_le (q n : ℕ) (hq : q % 2 = 1) :
    cnt q (15*n) + cnt q (10*n) + cnt q (6*n) + cnt q (4*n)
      ≤ cnt q (30*n) + cnt q (3*n) + cnt q (2*n) := by
  rw [term q n 15 hq (by norm_num) (by norm_num), term q n 10 hq (by norm_num) (by norm_num),
    term q n 6 hq (by norm_num) (by norm_num), term q n 4 hq (by norm_num) (by norm_num),
    term q n 30 hq (by norm_num) (by norm_num), term q n 3 hq (by norm_num) (by norm_num),
    term q n 2 hq (by norm_num) (by norm_num)]
  have := finite ((q*n)%4) (Nat.mod_lt _ (by norm_num)) ((60*n/q)%240) (Nat.mod_lt _ (by norm_num))
  omega

lemma fac_P (m p : ℕ) : (P m).factorization p = ∑ j ∈ range (N m), (m - 4*j).factorization p := by
  unfold P
  rw [Nat.factorization_prod_apply]
  intro j hj
  rw [mem_range] at hj
  unfold N at hj
  omega

lemma fac_P_odd (m p B : ℕ) (hp : p.Prime) (hB : m < p^B) :
    (P m).factorization p = ∑ i ∈ Ico 1 B, cnt (p^i) m := by
  rw [fac_P]
  unfold cnt
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  unfold N at hj
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) hB),
    card_filter]

lemma two_odd (m : ℕ) (h : m % 2 = 1) : (P m).factorization 2 = 0 := by
  rw [fac_P]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  unfold N at hj
  apply Nat.factorization_eq_zero_of_not_dvd
  omega

lemma two_two (m : ℕ) (h : m % 4 = 2) : (P m).factorization 2 = N m := by
  rw [fac_P]
  conv_rhs => rw [← card_range (N m), card_eq_sum_ones]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  unfold N at hj
  obtain ⟨s, hs, hs2⟩ : ∃ s, m - 4*j = 2 * s ∧ ¬ 2 ∣ s := ⟨(m-4*j)/2, by omega, by omega⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact hs2 (dvd_zero _)
  rw [hs, Nat.factorization_mul (by norm_num) hs0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hs2, Nat.prime_two.factorization_self]

lemma P_four (a : ℕ) : P (4*a) = 4^a * a ! := by
  induction a with
  | zero => simp [P, N]
  | succ a ih =>
    rw [show 4*(a+1) = 4*a+4 by ring, P_add, ih, Nat.factorial_succ, pow_succ]
    ring

lemma two_four (a : ℕ) : (P (4*a)).factorization 2 = 2*a + (a !).factorization 2 := by
  rw [P_four, Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _), Finsupp.add_apply,
    show (4:ℕ)^a = 2^(2*a) by rw [pow_mul]; norm_num, Nat.prime_two.factorization_pow]
  simp

lemma v_le (a : ℕ) : (a !).factorization 2 ≤ a := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have := sub_one_mul_padicValNat_factorial (p := 2) a
  omega

lemma v_dbl (a : ℕ) : ((2*a) !).factorization 2 = (a !).factorization 2 + a := by
  rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
  exact padicValNat_factorial_mul a

lemma v_mono (a b : ℕ) (h : a ∣ b) (hb : b ≠ 0) : a.factorization 2 ≤ b.factorization 2 :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hb h) hb).2 h 2

lemma main (n : ℕ) : P (15*n) * P (10*n) * P (6*n) * P (4*n) ∣ P (30*n) * P (3*n) * P (2*n) := by
  have h0 : ∀ m, P m ≠ 0 := fun m => (P_pos m).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (by simp [h0]) (by simp [h0])]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, h0, or_self, not_false_eq_true,
    Finsupp.add_apply]
  rcases hp.eq_two_or_odd with h2 | hodd
  · subst h2
    have hn : n % 2 = 1 ∨ n % 4 = 2 ∨ n % 4 = 0 := by omega
    rcases hn with h | h | h
    · rw [two_odd (15*n) (by omega), two_two (10*n) (by omega), two_two (6*n) (by omega),
        two_four n, two_two (30*n) (by omega), two_odd (3*n) (by omega), two_two (2*n) (by omega)]
      have := v_le n
      unfold N
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
      rw [show 30*(2*m) = 4*(15*m) by ring, show 10*(2*m) = 4*(5*m) by ring,
        show 6*(2*m) = 4*(3*m) by ring, show 4*(2*m) = 4*(2*m) by ring,
        show 2*(2*m) = 4*m by ring, two_two (15*(2*m)) (by omega), two_two (3*(2*m)) (by omega),
        two_four, two_four, two_four, two_four, two_four]
      have hd : (5*m)! * (3*m)! * (2*m)! ∣ (15*m)! := by
        have h1 : (5*m)! * (3*m)! ∣ (5*m+3*m)! := Nat.factorial_mul_factorial_dvd_factorial_add _ _
        have h2 : (5*m+3*m)! * (2*m)! ∣ (5*m+3*m+2*m)! := Nat.factorial_mul_factorial_dvd_factorial_add _ _
        exact (Nat.mul_dvd_mul_right h1 _).trans (h2.trans (Nat.factorial_dvd_factorial (by omega)))
      have := v_mono _ _ hd (Nat.factorial_ne_zero _)
      rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at this
      simp only [Finsupp.add_apply] at this
      unfold N
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4*k := ⟨n/4, by omega⟩
      rw [show 15*(4*k) = 4*(15*k) by ring, show 10*(4*k) = 4*(10*k) by ring,
        show 6*(4*k) = 4*(6*k) by ring,
        show 30*(4*k) = 4*(30*k) by ring, show 3*(4*k) = 4*(3*k) by ring,
        show 2*(4*k) = 4*(2*k) by ring]
      simp only [two_four]
      have a1 : ((30*k)!).factorization 2 = ((15*k)!).factorization 2 + 15*k := by
        rw [show 30*k = 2*(15*k) by ring, v_dbl]
      have a2 : ((10*k)!).factorization 2 = ((5*k)!).factorization 2 + 5*k := by
        rw [show 10*k = 2*(5*k) by ring, v_dbl]
      have a3 : ((6*k)!).factorization 2 = ((3*k)!).factorization 2 + 3*k := by
        rw [show 6*k = 2*(3*k) by ring, v_dbl]
      have a4 : ((4*k)!).factorization 2 = ((2*k)!).factorization 2 + 2*k := by
        rw [show 4*k = 2*(2*k) by ring, v_dbl]
      have a5 := v_dbl k
      have a6 := v_le (5*k)
      omega
  · have hB : ∀ m ≤ 30*n, m < p^(30*n+1) := fun m hm =>
      lt_of_le_of_lt hm (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.one_lt))
    rw [fac_P_odd (15*n) p _ hp (hB _ (by omega)), fac_P_odd (10*n) p _ hp (hB _ (by omega)),
      fac_P_odd (6*n) p _ hp (hB _ (by omega)), fac_P_odd (4*n) p _ hp (hB _ (by omega)),
      fac_P_odd (30*n) p _ hp (hB _ (by omega)), fac_P_odd (3*n) p _ hp (hB _ (by omega)),
      fac_P_odd (2*n) p _ hp (hB _ (by omega))]
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact cnt_le _ _ (Nat.odd_iff.1 ((Nat.odd_iff.2 hodd).pow))

end Sol

open Sol in
theorem solution : type_of% @_root_.OeisA295460.a_div4_integer := by
  intro n
  obtain ⟨z, hz⟩ := main n
  refine ⟨(z:ℤ), ?_⟩
  have e1 : 15*(n:ℝ)/2 = ((30*n : ℕ):ℝ)/4 := by push_cast; ring
  have e2 : 3*(n:ℝ)/4 = ((3*n : ℕ):ℝ)/4 := by push_cast; ring
  have e3 : (n:ℝ)/2 = ((2*n : ℕ):ℝ)/4 := by push_cast; ring
  have e4 : 15*(n:ℝ)/4 = ((15*n : ℕ):ℝ)/4 := by push_cast; ring
  have e5 : 5*(n:ℝ)/2 = ((10*n : ℕ):ℝ)/4 := by push_cast; ring
  have e6 : 3*(n:ℝ)/2 = ((6*n : ℕ):ℝ)/4 := by push_cast; ring
  have e7 : (n:ℝ) = ((4*n : ℕ):ℝ)/4 := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  conv_lhs => arg 2; arg 2; rw [e7]
  simp only [fact_eq]
  rw [G_eq (30*n) (10*n) (by omega), G_eq (3*n) (15*n) (by omega), G_eq (2*n) (6*n) (by omega),
    G_eq (4*n) 0 (by omega)]
  have g0 : G 0 = 1 := by simp [G, N]
  rw [g0]
  have hN : N (30*n) + N (3*n) + N (2*n) = N (15*n) + N (10*n) + N (6*n) + N (4*n) := by
    obtain ⟨k, s, hs, rfl⟩ : ∃ k s, s < 4 ∧ n = 4*k+s := ⟨n/4, n%4, by omega, by omega⟩
    unfold N
    interval_cases s <;> omega
  have hz' : (P (30*n) : ℝ) * P (3*n) * P (2*n)
      = P (15*n) * P (10*n) * P (6*n) * P (4*n) * z := by exact_mod_cast hz
  have h1 := (G_pos (10*n)).ne'
  have h2 := (G_pos (15*n)).ne'
  have h3 := (G_pos (6*n)).ne'
  have p : ∀ m, (P m : ℝ) ≠ 0 := fun m => by exact_mod_cast (P_pos m).ne'
  have h4 : (4:ℝ)^(N (30*n)) * 4^(N (3*n)) * 4^(N (2*n))
      = 4^(N (15*n)) * 4^(N (10*n)) * 4^(N (6*n)) * 4^(N (4*n)) := by
    simp only [← pow_add, hN]
  rw [_root_.div_mul_div_comm, _root_.div_mul_div_comm, _root_.div_mul_div_comm,
    _root_.div_mul_div_comm, _root_.div_mul_div_comm,
    h4, div_div_div_cancel_right₀ (by positivity), Int.cast_natCast, div_eq_iff]
  · linear_combination (G (10*n) * G (15*n) * G (6*n)) * hz'
  · simp [h1, h2, h3, p]
