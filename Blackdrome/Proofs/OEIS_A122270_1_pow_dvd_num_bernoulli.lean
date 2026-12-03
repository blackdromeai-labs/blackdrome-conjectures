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
import Blackdrome.Statements.OEIS_A122270_1

open Finset

namespace BdrSol

lemma step_p (p : ℕ) (X Y : ℤ) (i : ℕ) (hi : 1 ≤ i) (h : (p:ℤ)^i ∣ X - Y) :
    (p:ℤ)^(i+1) ∣ X^p - Y^p := by
  rw [← geom_sum₂_mul, pow_succ, mul_comm]
  have hp1 : (p:ℤ) ∣ X - Y := (dvd_pow_self (p:ℤ) (by omega)).trans h
  exact mul_dvd_mul (dvd_geom_sum₂_self hp1) h

lemma lift (p : ℕ) (X Y : ℤ) (i : ℕ) (hi : 1 ≤ i) (h : (p:ℤ)^i ∣ X - Y) (k : ℕ) :
    (p:ℤ)^(i+k) ∣ X^(p^k) - Y^(p^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step_p p (X^(p^k)) (Y^(p^k)) (i+k) (by omega) ih
    rw [← pow_mul, ← pow_mul, ← pow_succ] at this
    simpa [add_assoc] using this

lemma key_int (p k n : ℕ) (hp : p.Prime) (h3 : 3 < p) (hn : 1 ≤ n) :
    (p:ℤ)^(n+k) ∣ ∑ i ∈ range (p^n), (i:ℤ)^(2 * p^k) := by
  set N := p^n with hN
  set m := 2 * p^k with hm
  have hNpos : 0 < N := pow_pos hp.pos n
  have hcop : Nat.Coprime 2 N := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_primes Nat.prime_two hp]; omega

  have hinj : Set.InjOn (fun i => 2 * i % N) (range N : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have : a ≡ b [MOD N] := Nat.ModEq.cancel_left_of_coprime (by
      rw [Nat.gcd_comm]; exact hcop) hab
    exact Nat.ModEq.eq_of_lt_of_lt this ha hb
  have himg : (range N).image (fun i => 2 * i % N) = range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨a, _, rfl⟩ := hx
      exact Nat.mod_lt _ hNpos
    · rw [card_image_of_injOn hinj]
  have hperm : ∑ i ∈ range N, (((2 * i % N : ℕ) : ℤ))^m = ∑ i ∈ range N, (i:ℤ)^m := by
    conv_rhs => rw [← himg]
    rw [sum_image hinj]
  have hdiff : (p:ℤ)^(n+k) ∣ ((2:ℤ)^m - 1) * ∑ i ∈ range N, (i:ℤ)^m := by
    have : ((2:ℤ)^m - 1) * ∑ i ∈ range N, (i:ℤ)^m =
        ∑ i ∈ range N, (((2 * i : ℕ) : ℤ)^m - (((2 * i % N : ℕ) : ℤ))^m) := by
      rw [sum_sub_distrib, hperm, sub_mul, mul_sum, one_mul]
      congr 1
      apply sum_congr rfl; intro i _; push_cast; ring
    rw [this]
    apply dvd_sum
    intro i _
    have h1 : (p:ℤ)^n ∣ ((2 * i : ℕ) : ℤ) - ((2 * i % N : ℕ) : ℤ) := by
      have := Nat.mod_add_div (2 * i) N
      rw [show ((2 * i : ℕ) : ℤ) - ((2 * i % N : ℕ) : ℤ) = (N:ℤ) * ((2 * i / N : ℕ) : ℤ) by
        rw [sub_eq_iff_eq_add]; exact_mod_cast (by omega : 2 * i = N * (2 * i / N) + 2 * i % N)]
      rw [hN]; push_cast; exact dvd_mul_right _ _
    have h2 : (p:ℤ)^n ∣ (((2 * i : ℕ) : ℤ))^2 - (((2 * i % N : ℕ) : ℤ))^2 := by
      rw [sq_sub_sq]; exact h1.mul_left _
    have := lift p _ _ n hn h2 k
    rw [← pow_mul, ← pow_mul] at this
    simpa [hm] using this

  have hnd : ¬ (p:ℤ) ∣ (2:ℤ)^m - 1 := by
    have := Fact.mk hp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm, pow_mul', ZMod.pow_card_pow]
    norm_num
    intro h
    have : ((3:ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop2 : IsCoprime ((p:ℤ)^(n+k)) ((2:ℤ)^m - 1) := by
    apply IsCoprime.pow_left
    exact (Prime.coprime_iff_not_dvd hprime).mpr hnd
  exact hcop2.dvd_of_dvd_mul_left hdiff

end BdrSol

namespace BdrSol

lemma one_le_mul_norm (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hd : d ≠ 0) :
    1 ≤ (d:ℚ) * padicNorm p d := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  rw [padicNorm.eq_zpow_of_nonzero hd', padicValRat.of_nat, zpow_neg, zpow_natCast]
  obtain ⟨r, hr⟩ := pow_padicValNat_dvd (p := p) (n := d)
  generalize padicValNat p d = v at hr ⊢
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hd hr
  have hpz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  subst hr; push_cast
  rw [mul_comm ((p:ℚ)^v), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpz), mul_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0

lemma norm_pos_of_nat (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hd : d ≠ 0) :
    0 < padicNorm p d := by
  have h1 := one_le_mul_norm p d hd
  rcases (padicNorm.nonneg (p := p) (d:ℚ)).lt_or_eq with h | h
  · exact h
  · exfalso; rw [← h] at h1; norm_num at h1

lemma norm_le_den (p : ℕ) [hp : Fact p.Prime] (q : ℚ) : padicNorm p q ≤ q.den := by
  have h1 := one_le_mul_norm p q.den q.den_nz
  have hden := norm_pos_of_nat p q.den q.den_nz
  have hq : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  rw [hq, div_le_iff₀ hden]
  have hn : padicNorm p (q.num : ℚ) ≤ 1 := padicNorm.of_int _
  nlinarith

lemma norm_inv_le (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hd : d ≠ 0) :
    1 / padicNorm p d ≤ d := by
  have h1 := one_le_mul_norm p d hd
  have hden := norm_pos_of_nat p d hd
  rw [div_le_iff₀ hden]; linarith

lemma norm_ppow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicNorm p ((p:ℚ)^n) = ((p:ℚ)^n)⁻¹ := by
  have hpz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ hpz),
    show ((p:ℚ)^n) = ((p^n : ℕ) : ℚ) by push_cast; rfl, padicValRat.of_nat,
    padicValNat.prime_pow]
  push_cast
  simp [zpow_neg, zpow_natCast]

lemma norm_dvd (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (z : ℤ) (h : (p:ℤ)^n ∣ z) :
    padicNorm p (z:ℚ) ≤ ((p:ℚ)^n)⁻¹ := by
  have := (padicNorm.dvd_iff_norm_le (p := p) (n := n) (z := z)).mp (by exact_mod_cast h)
  simpa [zpow_neg, zpow_natCast] using this

theorem main (p k : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    padicNorm p (bernoulli (2 * p^k)) ≤ ((p:ℚ)^k)⁻¹ := by
  have := Fact.mk hp
  set m := 2 * p^k with hm
  set K := ∑ i ∈ range m, (bernoulli i).den * (m+1) with hK
  set n := k + K + 1 with hn
  set N := p^n with hN
  have hpq : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hpq0 : (0:ℚ) < p := by linarith
  have hS := key_int p k n hp h3 (by omega)
  have hfaul := sum_range_pow N m
  rw [sum_range_succ] at hfaul
  have hNq : (N:ℚ) ≠ 0 := by positivity
  set A := ∑ i ∈ range m, bernoulli i * ((m+1).choose i : ℚ) * (N:ℚ)^(m-i) / (m+1) with hA
  have h1 : ∀ i ∈ range m, bernoulli i * ((m+1).choose i : ℚ) * (N:ℚ)^(m+1-i) / (m+1) =
      (bernoulli i * ((m+1).choose i : ℚ) * (N:ℚ)^(m-i) / (m+1)) * N := by
    intro i hi; rw [mem_range] at hi
    rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
  rw [sum_congr rfl h1, ← sum_mul, ← hA, Nat.choose_succ_self_right,
    show m + 1 - m = 1 by omega, pow_one] at hfaul
  have hB : bernoulli m = (∑ i ∈ range N, (i:ℚ)^m) / N - A := by
    rw [hfaul]; field_simp; push_cast; ring
  rw [hB]
  have hpk : (0:ℚ) < ((p:ℚ)^k)⁻¹ := by positivity
  apply le_trans (padicNorm.sub) (max_le _ _)
  ·
    have hSq : (∑ i ∈ range N, (i:ℚ)^m) = ((∑ i ∈ range N, (i:ℤ)^m : ℤ) : ℚ) := by push_cast; rfl
    rw [padicNorm.div, hSq]
    have e1 := norm_dvd p (n+k) _ hS
    have e2 : padicNorm p (N:ℚ) = ((p:ℚ)^n)⁻¹ := by rw [hN]; push_cast; exact norm_ppow p n
    rw [e2, div_le_iff₀ (by positivity)]
    calc _ ≤ ((p:ℚ)^(n+k))⁻¹ := e1
      _ = _ := by rw [pow_add, mul_inv, mul_comm]
  · apply padicNorm.sum_le' _ hpk.le
    intro i hi
    have hi' := mem_range.mp hi
    rw [padicNorm.div, padicNorm.mul, padicNorm.mul]
    have b1 := norm_le_den p (bernoulli i)
    have b2 : padicNorm p ((m+1).choose i : ℚ) ≤ 1 := by
      have := padicNorm.of_int (p := p) ((m+1).choose i : ℤ); simpa using this
    have b3 : padicNorm p ((N:ℚ)^(m-i)) ≤ ((p:ℚ)^n)⁻¹ := by
      have := norm_dvd p n ((N:ℤ)^(m-i)) (by
        rw [hN]; push_cast
        exact dvd_pow_self _ (by omega))
      simpa using this
    have b4 := norm_inv_le p (m+1) (by omega)
    have b4' : padicNorm p ((m:ℚ)+1) > 0 := by
      have := norm_pos_of_nat p (m+1) (by omega); simpa using this
    have b4'' : 1 / padicNorm p ((m:ℚ)+1) ≤ (m:ℚ)+1 := by simpa using b4
    have hKi : (bernoulli i).den * (m+1) ≤ K := by
      rw [hK]; exact single_le_sum (f := fun i => (bernoulli i).den * (m+1)) (fun _ _ => Nat.zero_le _) hi
    have hKp : (K:ℚ) < (p:ℚ)^(K+1) := by
      exact_mod_cast (Nat.lt_pow_self (by omega : 1 < p)).trans (Nat.pow_lt_pow_right hp.one_lt (by omega))
    have hpn : ((p:ℚ)^n) = (p:ℚ)^k * (p:ℚ)^(K+1) := by rw [hn, ← pow_add]; ring_nf
    have hKiq : ((bernoulli i).den : ℚ) * ((m:ℚ)+1) ≤ K := by exact_mod_cast hKi
    have n1 := padicNorm.nonneg (p := p) (bernoulli i)
    have n2 := padicNorm.nonneg (p := p) ((m+1).choose i : ℚ)
    have n3 := padicNorm.nonneg (p := p) ((N:ℚ)^(m-i))
    rw [div_le_iff₀ b4']
    rw [one_div, inv_le_iff_one_le_mul₀ b4'] at b4''
    have hpk0 : (0:ℚ) < (p:ℚ)^k := by positivity
    have hpK0 : (0:ℚ) < (p:ℚ)^(K+1) := by positivity
    rw [hpn, mul_inv] at b3

    have step : padicNorm p (bernoulli i) * padicNorm p ((m+1).choose i : ℚ) * padicNorm p ((N:ℚ)^(m-i))
        ≤ (bernoulli i).den * (((p:ℚ)^k)⁻¹ * ((p:ℚ)^(K+1))⁻¹) := by
      calc _ ≤ (bernoulli i).den * 1 * (((p:ℚ)^k)⁻¹ * ((p:ℚ)^(K+1))⁻¹) := by gcongr
        _ = _ := by ring
    calc _ ≤ (bernoulli i).den * (((p:ℚ)^k)⁻¹ * ((p:ℚ)^(K+1))⁻¹) := step
      _ ≤ ((p:ℚ)^k)⁻¹ * padicNorm p ((m:ℚ)+1) := by
        have : ((bernoulli i).den : ℚ) * ((p:ℚ)^(K+1))⁻¹ ≤ padicNorm p ((m:ℚ)+1) := by
          rw [← div_eq_mul_inv, div_le_iff₀ hpK0]
          nlinarith
        nlinarith

end BdrSol

theorem solution : type_of% @_root_.OeisA122270.pow_dvd_num_bernoulli := by
  intro p k hp h3 hk
  have := Fact.mk hp.1
  have hB := BdrSol.main p k hp.1 h3
  set q := bernoulli (2 * p^k)
  have hnum : padicNorm p (q.num : ℚ) ≤ ((p:ℚ)^k)⁻¹ := by
    have : (q.num : ℚ) = q * q.den := by rw [Rat.mul_den_eq_num]
    rw [this, padicNorm.mul]
    have h1 : padicNorm p (q.den : ℚ) ≤ 1 := by
      have := padicNorm.of_int (p := p) (q.den : ℤ); simpa using this
    have := padicNorm.nonneg (p := p) q
    nlinarith
  have := (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := q.num)).mpr (by simpa [zpow_neg, zpow_natCast] using hnum)
  exact_mod_cast this
