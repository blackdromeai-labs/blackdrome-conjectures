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

public import Blackdrome.Statements.OEIS_A175385_1
import Blackdrome.Statements.OEIS_A175385_1

open Finset

lemma bd_sum1 (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (2 * n - i).choose i = Nat.fib (2*n+1) := by
  rw [Nat.fib_succ_eq_sum_choose, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => b.choose a)]
  rw [← Finset.sum_subset (s₁ := Finset.range (n+1)) (s₂ := Finset.range (2*n).succ)]
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_range] at hx
    exact Nat.choose_eq_zero_of_lt (by omega)

lemma bd_sum2 (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), (2 * m - i).choose i = Nat.fib (2*m+1) := bd_sum1 m

lemma bd_key (n : ℕ) (hn : 1 < n) :
    (2 * n : ℚ) * OeisA175385.s n = (Nat.fib (2*n+1) : ℚ) + Nat.fib (2*n-1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hI : ∀ f : ℕ → ℚ, ∑ i ∈ Finset.Icc 1 (m+1), f i = ∑ j ∈ Finset.range (m+1), f (j+1) := by
    intro f
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have hterm : ∀ j ∈ Finset.range (m+1),
      (2 * ((m+1 : ℕ) : ℚ)) * (((2 * (m+1) - (j+1) - 1).choose (j+1 - 1) : ℚ) / ((j+1 : ℕ) : ℚ))
      = ((2 * (m+1) - (j+1)).choose (j+1) : ℚ) + ((2 * m - j).choose j : ℚ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : 2 * (m+1) - (j+1) - 1 = 2 * m - j := by omega
    have e2 : 2 * (m+1) - (j+1) = (2 * m - j) + 1 := by omega
    have e3 : j + 1 - 1 = j := by omega
    rw [e1, e2, e3]
    have h := Nat.add_one_mul_choose_eq (2*m-j) j
    have h' : (((2*m-j : ℕ) : ℚ) + 1) * ((2*m-j).choose j : ℚ)
        = ((2*m-j+1).choose (j+1) : ℚ) * ((j:ℚ)+1) := by exact_mod_cast h
    have hc : ((2*m-j : ℕ) : ℚ) = 2*(m:ℚ) - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc] at h'
    have hj0 : ((j:ℚ)+1) ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination h'
  have hA : ∑ j ∈ Finset.range (m+1), ((2 * (m+1) - (j+1)).choose (j+1) : ℚ)
      = (Nat.fib (2*(m+1)+1) : ℚ) - 1 := by
    have h := bd_sum1 (m+1)
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.choose_zero_right] at h
    have h' := congrArg (fun k : ℕ => (k : ℚ)) h
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at h'
    linear_combination h'
  have hB : ∑ j ∈ Finset.range (m+1), ((2 * m - j).choose j : ℚ)
      = (Nat.fib (2*(m+1)-1) : ℚ) := by
    have e : 2*(m+1)-1 = 2*m+1 := by omega
    rw [e, ← bd_sum2 m]
    push_cast; rfl
  unfold OeisA175385.s
  rw [hI, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hA, hB]
  ring

lemma bd_pow {K : Type*} [CommRing K] (x : K) (hx : x^2 = x + 1) (k : ℕ) :
    x^(k+1) = (Nat.fib (k+1) : K) * x + Nat.fib k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.fib_add_two (n := k)]
    push_cast
    linear_combination (Nat.fib (k+1) : K) * hx

lemma bd_per (k : ℕ) : (Nat.fib (k+6) : ZMod 4) = Nat.fib k := by
  have h : Nat.fib (k+6) = 5 * Nat.fib k + 8 * Nat.fib (k+1) := by
    simp only [Nat.fib_add_two]; ring
  rw [h]
  push_cast
  have h5 : (5 : ZMod 4) = 1 := by decide
  have h8 : (8 : ZMod 4) = 0 := by decide
  rw [h5, h8]; ring

lemma bd_per' (r q : ℕ) : (Nat.fib (r+6*q) : ZMod 4) = Nat.fib r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 6 * (q+1) = (r + 6*q) + 6 by ring, bd_per, ih]

public theorem solution : type_of% @_root_.OeisA175385.s_not_int := by
  intro n hn ⟨z, hz⟩
  have hk := bd_key n hn
  rw [hz] at hk
  have hZ : (2 * n : ℤ) * z = (Nat.fib (2*n+1) : ℤ) + Nat.fib (2*n-1) - 1 := by
    exact_mod_cast hk

  have h6 : n % 2 = 1 ∧ n % 3 ≠ 0 := by
    by_contra hc
    have : n % 2 = 0 ∨ n % 3 = 0 := by omega
    rcases this with h2 | h3
    · obtain ⟨j, hj⟩ : ∃ j, n = 2 * j := ⟨n/2, by omega⟩
      have h4 := congrArg (fun a : ℤ => (a : ZMod 4)) hZ
      have h40 : (4 : ZMod 4) = 0 := by decide
      have hl : (((2 * n : ℤ) * z : ℤ) : ZMod 4) = 0 := by
        subst hj
        push_cast
        rw [show (2:ZMod 4) * (2 * (j:ZMod 4)) = 4 * j by ring, h40]; ring
      simp only [hl] at h4
      push_cast at h4
      have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases this with h | h | h
      · have e1 : 2*n+1 = 1 + 6 * (2*(j/3)) := by omega
        have e2 : 2*n-1 = 5 + 6 * (2*(j/3) - 1) := by omega
        rw [e1, e2, bd_per', bd_per'] at h4
        revert h4; decide
      · have e1 : 2*n+1 = 5 + 6 * (2*(j/3)) := by omega
        have e2 : 2*n-1 = 3 + 6 * (2*(j/3)) := by omega
        rw [e1, e2, bd_per', bd_per'] at h4
        revert h4; decide
      · have e1 : 2*n+1 = 3 + 6 * (2*(j/3)+1) := by omega
        have e2 : 2*n-1 = 1 + 6 * (2*(j/3)+1) := by omega
        rw [e1, e2, bd_per', bd_per'] at h4
        revert h4; decide
    · obtain ⟨j, hj⟩ : ∃ j, n = 3 * j := ⟨n/3, by omega⟩
      have h4 := congrArg (fun a : ℤ => (a : ZMod 2)) hZ
      have h20 : (2 : ZMod 2) = 0 := by decide
      have hl : (((2 * n : ℤ) * z : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [h20]; ring
      simp only [hl] at h4
      push_cast at h4
      have per : ∀ r q : ℕ, (Nat.fib (r+6*q) : ZMod 2) = Nat.fib r := by
        intro r q
        have := congrArg (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)) (bd_per' r q)
        simpa only [map_natCast] using this
      have e1 : 2*n+1 = 1 + 6 * j := by omega
      have e2 : 2*n-1 = 5 + 6 * (j - 1) := by omega
      rw [e1, e2, per, per] at h4
      revert h4; decide

  set p := n.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ≠ 2 := by
    intro h; rw [h] at hpn; omega
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), CharP K p :=
    ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance,
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p⟩
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  obtain ⟨α, hα⟩ : ∃ α : K, α^2 = α + 1 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
      (Polynomial.X^2 - Polynomial.X - 1 : Polynomial K) (by
        have : (Polynomial.X^2 - Polynomial.X - 1 : Polynomial K).degree = 2 := by
          compute_degree!
        rw [this]; decide)
    refine ⟨r, ?_⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hr
    linear_combination hr
  have hβ : (1-α)^2 = (1-α) + 1 := by linear_combination hα

  have hsum : α^(2*n) + (1-α)^(2*n) = 1 := by
    have e : 2*n = (2*n-1)+1 := by omega
    have h1 := bd_pow α hα (2*n-1)
    have h2 := bd_pow (1-α) hβ (2*n-1)
    rw [← e] at h1 h2
    rw [h1, h2]
    have hf : Nat.fib (2*n+1) = Nat.fib (2*n-1) + Nat.fib (2*n) := by
      have := Nat.fib_add_two (n := 2*n-1)
      rw [show 2*n-1+2 = 2*n+1 by omega, ← e] at this
      exact this
    have h0 : ((2*n : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      exact Dvd.dvd.mul_left hpn 2
    have hK := congrArg (fun a : ℤ => (a : K)) hZ
    push_cast at hK h0
    rw [h0, zero_mul, hf] at hK
    push_cast at hK
    linear_combination -hK
  have hprod : α^(2*n) * (1-α)^(2*n) = 1 := by
    rw [← mul_pow]
    have : α * (1-α) = -1 := by linear_combination -hα
    rw [this, pow_mul]; simp
  obtain ⟨u, hu⟩ : ∃ u : K, u = α^2 := ⟨_, rfl⟩
  have hun : α^(2*n) = u^n := by rw [hu, pow_mul]
  have ht : (u^n)^2 - u^n + 1 = 0 := by
    rw [← hun]
    linear_combination (α^(2*n)) * hsum - hprod
  have hfrob : u^(p-1) = 1 ∨ u^(p+1) = 1 := by
    have hq : (α^p)^2 = α^p + 1 := by
      have := congrArg (frobenius K p) hα
      simpa only [map_pow, map_add, map_one, frobenius_def] using this
    have : (α^p - α) * (α^p - (1-α)) = 0 := by linear_combination hq - hα
    have hα0 : α ≠ 0 := by
      intro h; rw [h] at hα; simp at hα
    rcases mul_eq_zero.1 this with h | h
    · left
      have h1 : α^(p-1) * α = 1 * α := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, one_mul]
        exact sub_eq_zero.1 h
      have h2 := mul_right_cancel₀ hα0 h1
      rw [hu, ← pow_mul, mul_comm, pow_mul, h2, one_pow]
    · right
      have h1 : α^(p+1) = -1 := by
        rw [pow_succ, sub_eq_zero.1 h]; linear_combination -hα
      rw [hu, ← pow_mul, mul_comm, pow_mul, h1]; simp
  have hu6n : u^(6*n) = 1 := by
    have : (u^n)^3 = -1 := by linear_combination (u^n + 1) * ht
    rw [show 6*n = n*3*2 by ring, pow_mul, pow_mul, this]; simp
  have hcop : Nat.Coprime (orderOf u) n := by
    refine Nat.coprime_of_dvd fun q hq hqo hqn => ?_
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
    have hq2 : q ≠ 2 := by intro h; rw [h] at hqn; omega
    have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hcq : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
    have hp1 := hp.two_le
    rcases hfrob with h | h
    · have hd : q ∣ p - 1 := hqo.trans (orderOf_dvd_of_pow_eq_one h)
      have h2d : 2 * q ∣ p - 1 := hcq.mul_dvd_of_dvd_of_dvd (by omega) hd
      have := Nat.le_of_dvd (by omega) h2d
      omega
    · have hd : q ∣ p + 1 := hqo.trans (orderOf_dvd_of_pow_eq_one h)
      have h2d : 2 * q ∣ p + 1 := hcq.mul_dvd_of_dvd_of_dvd (by omega) hd
      have := Nat.le_of_dvd (by omega) h2d
      omega
  have hu6 : u^6 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.1
    exact hcop.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one hu6n)
  have hquad : u^2 - u + 1 = 0 := by
    have hmod : u^n = u^(n % 6) := by
      conv_lhs => rw [← Nat.div_add_mod n 6]
      rw [pow_add, pow_mul, hu6, one_pow, one_mul]
    have : n % 6 = 1 ∨ n % 6 = 5 := by omega
    rcases this with h | h
    · rw [hmod, h, pow_one] at ht
      exact ht
    · rw [hmod, h] at ht
      linear_combination u^2 * ht + (u - u^6 - 1) * hu6
  have h2a : (2:K) * (α + 1) = 0 := by
    rw [hu] at hquad
    linear_combination hquad - (α^2 + α + 1) * hα
  have ha : α = -1 := by
    have := (mul_eq_zero.1 h2a).resolve_left h2K
    linear_combination this
  rw [ha] at hα
  have : (1:K) = 0 := by linear_combination hα
  exact one_ne_zero this
