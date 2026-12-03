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
import Blackdrome.Statements.OEIS_A096126_1

namespace BdrA096126

open Nat

def s (p n : ℕ) : ℕ := (Nat.digits p n).sum

lemma s_step (p : ℕ) (hp : 1 < p) (q r : ℕ) (hr : r < p) : s p (r + p * q) = r + s p q := by
  unfold s
  by_cases h : r ≠ 0 ∨ q ≠ 0
  · rw [Nat.digits_add p hp r q hr h]; simp
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2; simp

lemma legendre (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial + s p n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have h2 : s p n ≤ n := Nat.digit_sum_le p n
  unfold s at *
  omega

lemma s_add (p : ℕ) [Fact p.Prime] (a b : ℕ) : s p (a + b) ≤ s p a + s p b := by
  have hp : p.Prime := Fact.out
  have hd : a.factorial * b.factorial ∣ (a + b).factorial := Nat.factorial_mul_factorial_dvd_factorial_add a b
  have h1 := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hd p
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp] at h1
  have h2 := Nat.mul_le_mul_left (p - 1) h1
  rw [Nat.mul_add] at h2
  have := legendre p a
  have := legendre p b
  have := legendre p (a + b)
  omega

lemma s_smul (p : ℕ) [Fact p.Prime] (r n : ℕ) : s p (r * n) ≤ r * s p n := by
  induction r with
  | zero => simp [s]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (s_add p _ _).trans (Nat.add_le_add_right ih _)

lemma s_mul (p : ℕ) [Fact p.Prime] (m n : ℕ) : s p (m * n) ≤ s p m * s p n := by
  have hp : p.Prime := Fact.out
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [s]
    have hq : m / p < m := Nat.div_lt_self hm hp.one_lt
    have hr : m % p < p := Nat.mod_lt _ hp.pos
    have hm' : m % p + p * (m / p) = m := Nat.mod_add_div m p
    have h1 : s p m = m % p + s p (m / p) := by
      conv_lhs => rw [← hm']
      exact s_step p hp.one_lt _ _ hr
    have h2 : m * n = (m % p) * n + p * (m / p * n) := by
      conv_lhs => rw [← hm']
      ring
    have h3 : s p (p * (m / p * n)) = s p (m / p * n) := by
      have := s_step p hp.one_lt (m / p * n) 0 hp.pos
      simpa using this
    rw [h1, h2, Nat.add_mul]
    refine (s_add p _ _).trans (Nat.add_le_add (s_smul p _ _) ?_)
    rw [h3]
    exact ih _ hq

lemma s_le_one (p : ℕ) (hp : 1 < p) (n : ℕ) (hn : n ≠ 0) (h : s p n ≤ 1) : ∃ k, n = p ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hq : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
    have hr : n % p < p := Nat.mod_lt _ (by omega)
    have hm' : n % p + p * (n / p) = n := Nat.mod_add_div n p
    have h1 : s p n = n % p + s p (n / p) := by
      conv_lhs => rw [← hm']
      exact s_step p hp _ _ hr
    by_cases hq0 : n / p = 0
    · rw [hq0] at hm'
      refine ⟨0, ?_⟩
      simp at hm' ⊢
      omega
    · have hs : s p (n / p) ≠ 0 := by
        intro h0
        have hne : Nat.digits p (n / p) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hq0
        have hlast := Nat.getLast_digit_ne_zero p hq0
        apply hlast
        unfold s at h0
        exact List.sum_eq_zero_iff.1 h0 _ (List.getLast_mem hne)
      have hr0 : n % p = 0 := by omega
      obtain ⟨k, hk⟩ := ih _ hq hq0 (by omega)
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', ← hk]
      omega

lemma base_dvd (n : ℕ) (hn : 2 ≤ n) : n.factorial ^ (n + 1) ∣ (n ^ 2).factorial := by
  have h := Nat.uniformBell_mul_eq n (n := n) (by omega)
  rw [sq, ← h, pow_succ, mul_assoc]
  exact Dvd.intro_left _ rfl

lemma key (n : ℕ) (hn : 2 ≤ n) :
    n.factorial ^ (n + 2) ∣ (n ^ 2).factorial ↔ ¬ IsPrimePow n := by
  constructor
  · intro hd hpp
    obtain ⟨p, a, hp, ha, hpa⟩ := hpp
    have hp' : p.Prime := hp.nat_prime
    haveI : Fact p.Prime := ⟨hp'⟩
    have h1 := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hd p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_def _ hp', Nat.factorization_def _ hp'] at h1
    have hs1 : ∀ k, s p (p ^ k) = 1 := by
      intro k
      induction k with
      | zero =>
        have := s_step p hp'.one_lt 0 1 hp'.one_lt
        simpa [s] using this
      | succ k ih =>
        have := s_step p hp'.one_lt (p ^ k) 0 hp'.pos
        rw [pow_succ']
        simpa [ih] using this
    have L1 := legendre p n
    have L2 := legendre p (n ^ 2)
    have e1 : s p n = 1 := by rw [← hpa]; exact hs1 a
    have e2 : s p (n ^ 2) = 1 := by rw [← hpa, ← pow_mul]; exact hs1 _
    have h2 := Nat.mul_le_mul_left (p - 1) h1
    rw [Nat.mul_left_comm] at h2
    rw [e1] at L1
    rw [e2] at L2
    set A := (p - 1) * padicValNat p n.factorial
    set B := (p - 1) * padicValNat p (n ^ 2).factorial
    have hA : A = n - 1 := by omega
    have hB : B = n ^ 2 - 1 := by omega
    rw [hA, hB] at h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e3 : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
      have : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
      omega
    have e4 : m + 2 - 1 = m + 1 := by omega
    rw [e3, e4] at h2
    nlinarith
  · intro hnp
    rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
    intro p
    by_cases hp : p.Prime
    swap
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    have hs2 : 2 ≤ s p n := by
      by_contra hc
      obtain ⟨k, hk⟩ := s_le_one p hp.one_lt n (by omega) (by omega)
      apply hnp
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        omega
      exact ⟨p, k, hp.prime, Nat.pos_of_ne_zero hk0, hk.symm⟩
    have L1 := legendre p n
    have L2 := legendre p (n ^ 2)
    have hsn : s p n ≤ n := Nat.digit_sum_le p n
    have hmul : s p (n ^ 2) ≤ s p n * s p n := by
      rw [sq]; exact s_mul p n n
    apply Nat.le_of_mul_le_mul_left (c := p - 1) _ (by have := hp.two_le; omega)
    rw [Nat.mul_left_comm]
    set A := (p - 1) * padicValNat p n.factorial
    set B := (p - 1) * padicValNat p (n ^ 2).factorial
    set S := s p n
    set T := s p (n ^ 2)
    have main : T + 2 * n ≤ (n + 2) * S := by
      obtain ⟨u, hu⟩ : ∃ u, S = u + 2 := ⟨S - 2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, n = S + v := ⟨n - S, by omega⟩
      rw [hu] at hmul hv ⊢
      subst hv
      nlinarith [Nat.zero_le (u * v)]
    have hA : (n + 2) * A + (n + 2) * S = (n + 2) * n := by
      rw [← Nat.mul_add, L1]
    have : (n + 2) * n = n ^ 2 + 2 * n := by ring
    omega

end BdrA096126

theorem solution : type_of% @_root_.OeisA096126.kk_eq_succ_iff := by
  intro n hn
  have hle : n + 2 ≤ n ^ 2 := by nlinarith
  have hb := BdrA096126.base_dvd n hn
  have hk := BdrA096126.key n hn
  unfold OeisA096126.kk
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨-, -, h3⟩
    by_contra hc
    exact h3 (n := n + 2) (by omega) hle (hk.2 hc)
  · intro hpp
    refine ⟨by omega, fun _ => hb, ?_⟩
    intro m hm _ hd
    exact (hk.1 ((pow_dvd_pow _ (by omega : n + 2 ≤ m)).trans hd)) hpp
