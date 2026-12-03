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
import Blackdrome.Statements.OEIS_A295432_1

open Nat Finset

namespace A295432Sol

lemma hdiv (c m q : ℕ) (hc : 0 < c) : (c * m) / q / c = m / q := by
  rw [Nat.div_div_eq_div_mul, mul_comm q c, Nat.mul_div_mul_left _ _ hc]

lemma reduce (n q : ℕ) :
    6*n/q = 12*n/q/2 ∧ 3*n/q = 12*n/q/4 ∧ 2*n/q = 12*n/q/6 ∧ 4*n/q = 12*n/q/3 ∧
      n/q = 12*n/q/12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 12*n = 2*(6*n) by ring, hdiv _ _ _ (by norm_num)]
  · rw [show 12*n = 4*(3*n) by ring, hdiv _ _ _ (by norm_num)]
  · rw [show 12*n = 6*(2*n) by ring, hdiv _ _ _ (by norm_num)]
  · rw [show 12*n = 3*(4*n) by ring, hdiv _ _ _ (by norm_num)]
  · rw [hdiv _ _ _ (by norm_num)]

def S (n q : ℕ) : ℕ := 2*(6*n/q) + 4*n/q + n/q
def T (n q : ℕ) : ℕ := 12*n/q + 3*n/q + 2*n/q

lemma ST (n q : ℕ) : S n q ≤ T n q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reduce n q
  unfold S T; rw [h1, h2, h3, h4, h5]; generalize 12*n/q = k; omega

lemma ST1 (n q : ℕ) (h : (12*n/q)%12 = 1 ∨ (12*n/q)%12 = 5 ∨ (12*n/q)%12 = 7 ∨
    (12*n/q)%12 = 8 ∨ (12*n/q)%12 = 9 ∨ (12*n/q)%12 = 11) : S n q + 1 ≤ T n q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reduce n q
  unfold S T; rw [h1, h2, h3, h4, h5]; generalize 12*n/q = k at h ⊢; omega

lemma sum_lemma (n p b : ℕ) (E : Finset ℕ) (hE : E ⊆ Ico 1 b)
    (hgood : ∀ i ∈ E, S n (p^i) + 1 ≤ T n (p^i)) :
    (∑ i ∈ Ico 1 b, S n (p^i)) + E.card ≤ ∑ i ∈ Ico 1 b, T n (p^i) := by
  have : ∑ i ∈ Ico 1 b, (S n (p^i) + if i ∈ E then 1 else 0) ≤ ∑ i ∈ Ico 1 b, T n (p^i) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · exact hgood i h
    · simpa using ST n (p^i)
  rw [Finset.sum_add_distrib, Finset.sum_boole] at this
  rwa [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE, Nat.cast_id] at this

lemma vN (n p : ℕ) (hp : p.Prime) (b : ℕ) (hb : log p (12*n) < b) :
    ((12*n)! * (3*n)! * (2*n)!).factorization p = ∑ i ∈ Ico 1 b, T n (p^i) := by
  have h1 := factorization_factorial hp hb
  have h2 := factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : 3*n ≤ 12*n)) hb)
  have h3 := factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : 2*n ≤ 12*n)) hb)
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, h1, h2, h3, T, Finset.sum_add_distrib]

lemma vD (n p : ℕ) (hp : p.Prime) (b : ℕ) (hb : log p (12*n) < b) :
    ((6*n)! * (6*n)! * (4*n)! * n !).factorization p = ∑ i ∈ Ico 1 b, S n (p^i) := by
  have h1 := factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : 6*n ≤ 12*n)) hb)
  have h2 := factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : 4*n ≤ 12*n)) hb)
  have h3 := factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 12*n)) hb)
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, h1, h2, h3, S, Finset.sum_add_distrib, two_mul]

lemma good6 (n q : ℕ) (hq : 2 ≤ q) (hd : q ∣ 6*n+1) : S n q + 1 ≤ T n q := by
  obtain ⟨m, hm⟩ := hd
  have h2 : ¬ 2 ∣ m := fun h => by
    have := Dvd.dvd.mul_left h q; rw [← hm] at this; omega
  have h3 : ¬ 3 ∣ m := fun h => by
    have := Dvd.dvd.mul_left h q; rw [← hm] at this; omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk : 12*n/q = 2*m'+1 := by
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  apply ST1; rw [hk]; omega

lemma good12 (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) (hd : q ∣ 12*n-1) : S n q + 1 ≤ T n q := by
  obtain ⟨m, hm⟩ := hd
  have h2 : ¬ 2 ∣ m := fun h => by
    have := Dvd.dvd.mul_left h q; rw [← hm] at this; omega
  have h3 : ¬ 3 ∣ m := fun h => by
    have := Dvd.dvd.mul_left h q; rw [← hm] at this; omega
  have hm' : 12*n = q*m + 1 := by omega
  have hk : 12*n/q = m := by
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  apply ST1; rw [hk]; omega

lemma inrange (n p i : ℕ) (hp : p.Prime) (h1 : 1 ≤ i) (h : p^i ≤ 12*n) :
    i ∈ Ico 1 (log p (12*n) + 1) := by
  rw [mem_Ico]
  exact ⟨h1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h)⟩

lemma kcalc (p s u c : ℕ) (hp : 0 < p) : 12*(p^s*u)/(p^(s+c)) = 12*u/p^c := by
  rw [pow_add, show 12*(p^s*u) = p^s*(12*u) by ring, Nat.mul_div_mul_left _ _ (by positivity)]

lemma v6 (p : ℕ) (hp : p.Prime) : (6).factorization p ≤ 1 := by
  by_contra h
  push Not at h
  have h' := (hp.pow_dvd_iff_le_factorization (by norm_num : (6:ℕ) ≠ 0)).mpr
    (show 2 ≤ (6).factorization p by omega)
  have := Nat.le_of_dvd (by norm_num) h'
  have h2 := hp.two_le
  have : p ≤ 2 := by nlinarith
  have : p = 2 := by omega
  subst this; norm_num at h'

lemma v6' (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (6).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> revert h hp <;> norm_num

lemma key (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : p.Prime) :
    ∃ E, E ⊆ Ico 1 (log p (12*n) + 1) ∧ (∀ i ∈ E, S n (p^i) + 1 ≤ T n (p^i)) ∧
      (6*(6*n+1)*(12*n-1)).factorization p ≤ E.card := by
  rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul (by omega) (by omega)]
  simp only [Finsupp.add_apply]
  have hv6 := v6 p hp
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 6*n+1),
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 12*n-1)]
    obtain ⟨s, u, hu, rfl⟩ := exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by norm_num)
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hn
      · exact h
    have hps : 0 < 2^s := by positivity
    rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h | h
    · refine ⟨{s+3}, ?_, ?_, ?_⟩
      · rw [Finset.singleton_subset_iff]
        apply inrange _ _ _ hp (by omega)
        rw [pow_add]; nlinarith
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        apply ST1; rw [kcalc _ _ _ _ (by norm_num)]; norm_num; omega
      · simp; omega
    · refine ⟨{s+2}, ?_, ?_, ?_⟩
      · rw [Finset.singleton_subset_iff]
        apply inrange _ _ _ hp (by omega)
        rw [pow_add]; nlinarith
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        apply ST1; rw [kcalc _ _ _ _ (by norm_num)]; norm_num; omega
      · simp; omega
  by_cases hp3 : p = 3
  · subst hp3
    rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 6*n+1),
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 12*n-1)]
    obtain ⟨s, u, hu, rfl⟩ := exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by norm_num)
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hn
      · exact h
    have hps : 0 < 3^s := by positivity
    rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
    · refine ⟨{s+2}, ?_, ?_, ?_⟩
      · rw [Finset.singleton_subset_iff]
        apply inrange _ _ _ hp (by omega)
        rw [pow_add]; nlinarith
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        apply ST1; rw [kcalc _ _ _ _ (by norm_num)]; norm_num; omega
      · simp; omega
    · refine ⟨{s+1}, ?_, ?_, ?_⟩
      · rw [Finset.singleton_subset_iff]
        apply inrange _ _ _ hp (by omega)
        rw [pow_add]; nlinarith
      · intro i hi; rw [Finset.mem_singleton] at hi; subst hi
        apply ST1; rw [kcalc _ _ _ _ (by norm_num)]; norm_num; omega
      · simp; omega
  have h5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hc
    interval_cases p <;> simp_all <;> norm_num at hp
  rw [v6' p hp h5]
  have hp1 := hp.one_lt
  set e1 := (6*n+1).factorization p with he1
  set e2 := (12*n-1).factorization p with he2
  have hor : e1 = 0 ∨ e2 = 0 := by
    by_contra hc
    push Not at hc
    have d1 := Nat.dvd_of_factorization_pos hc.1
    have d2 := Nat.dvd_of_factorization_pos hc.2
    have : p ∣ 3 := by
      have : 2*(6*n+1) = (12*n-1) + 3 := by omega
      exact (Nat.dvd_add_right d2).mp (this ▸ Dvd.dvd.mul_left d1 2)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rcases hor with h | h
  · refine ⟨Ico 1 (e2+1), ?_, ?_, ?_⟩
    · apply Finset.Ico_subset_Ico_right
      have hd : p^e2 ∣ 12*n-1 := by rw [he2]; exact Nat.ordProj_dvd _ _
      have := Nat.le_of_dvd (by omega) hd
      have := Nat.le_log_of_pow_le hp1 (show p^e2 ≤ 12*n by omega)
      omega
    · intro i hi
      rw [mem_Ico] at hi
      apply good12 n _ hn
      · have := Nat.one_lt_pow (by omega : i ≠ 0) hp1; omega
      · exact (Nat.pow_dvd_pow p (show i ≤ e2 by omega)).trans (by rw [he2]; exact Nat.ordProj_dvd _ _)
    · simp only [Nat.card_Ico]; omega
  · refine ⟨Ico 1 (e1+1), ?_, ?_, ?_⟩
    · apply Finset.Ico_subset_Ico_right
      have hd : p^e1 ∣ 6*n+1 := by rw [he1]; exact Nat.ordProj_dvd _ _
      have := Nat.le_of_dvd (by omega) hd
      have := Nat.le_log_of_pow_le hp1 (show p^e1 ≤ 12*n by omega)
      omega
    · intro i hi
      rw [mem_Ico] at hi
      apply good6 n _
      · have := Nat.one_lt_pow (by omega : i ≠ 0) hp1; omega
      · exact (Nat.pow_dvd_pow p (show i ≤ e1 by omega)).trans (by rw [he1]; exact Nat.ordProj_dvd _ _)
    · simp only [Nat.card_Ico]; omega

lemma main_dvd (n : ℕ) (hn : 1 ≤ n) :
    6*(6*n+1)*(12*n-1) * ((6*n)! * (6*n)! * (4*n)! * n !) ∣ (12*n)! * (3*n)! * (2*n)! := by
  have hd0 : 6*(6*n+1)*(12*n-1) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (by omega)
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd0 (by positivity)) (by positivity),
    Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul hd0 (by positivity), Finsupp.add_apply,
    vD n p hp (log p (12*n) + 1) (by omega), vN n p hp (log p (12*n) + 1) (by omega)]
  obtain ⟨E, hE, hgood, hcard⟩ := key n hn p hp
  have := sum_lemma n p _ E hE hgood
  omega

end A295432Sol

theorem solution : type_of% @_root_.OeisA295432.dvd_a := by
  intro n hn
  unfold OeisA295432.a
  apply Nat.dvd_div_of_mul_dvd
  rw [mul_comm]
  exact A295432Sol.main_dvd n hn
