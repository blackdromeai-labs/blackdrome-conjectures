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
import Blackdrome.Statements.OEIS_A365027_1

open Finset

namespace BdrA365027

def S (p N : ℕ) : Finset ℕ := (Ioc 0 N).filter (fun k => ¬ p ∣ k)

lemma prod_Ioc_shift {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ k ∈ Ioc 0 N, f k = ∏ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [prod_Ioc_succ_top (Nat.zero_le _), prod_range_succ, ih]

lemma split (p b : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ k ∈ Ioc 0 (p * b), f k = (∏ k ∈ S p (p * b), f k) * ∏ j ∈ Ioc 0 b, f (p * j) := by
  rw [← prod_filter_not_mul_prod_filter (Ioc 0 (p * b)) (fun k => p ∣ k)]
  congr 1
  have : (Ioc 0 (p * b)).filter (fun k => p ∣ k) = (Ioc 0 b).image (fun j => p * j) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      exact ⟨j, ⟨Nat.pos_of_mul_pos_left h1, Nat.le_of_mul_le_mul_left h2 hp⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right _ _⟩
  rw [this, prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

lemma asc (c n : ℕ) : ∏ k ∈ Ioc 0 n, (c + k) = n.factorial * (c + n).choose n := by
  rw [prod_Ioc_shift, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  exact prod_congr rfl (fun k _ => by omega)

lemma binom_id (p b c : ℕ) (hp : 0 < p) :
    (p * (b + c)).choose (p * b) * ∏ k ∈ S p (p * b), k
      = (b + c).choose b * ∏ k ∈ S p (p * b), (p * c + k) := by
  have h1 := split p b hp (fun k => p * c + k)
  have h2 := split p b hp (fun k => k)
  have h3 : ∏ j ∈ Ioc 0 b, (p * c + p * j) = p ^ b * (b.factorial * (c + b).choose b) := by
    rw [← asc, show p ^ b = ∏ j ∈ Ioc 0 b, p by simp, ← prod_mul_distrib]
    exact prod_congr rfl (fun k _ => by ring)
  have h4 : ∏ j ∈ Ioc 0 b, (p * j) = p ^ b * b.factorial := by
    have := asc 0 b
    simp only [zero_add, Nat.choose_self, mul_one] at this
    rw [prod_mul_distrib, this]
    simp
  have h5 : ∏ k ∈ Ioc 0 (p * b), k = (p * b).factorial := by
    have := asc 0 (p * b)
    simpa using this
  rw [asc, h3] at h1
  rw [h5, h4] at h2
  rw [show p * c + p * b = p * (b + c) by ring, show c + b = b + c by ring, h2] at h1
  have hpos : 0 < p ^ b * b.factorial := Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc _ = (∏ k ∈ S p (p * b), k) * (p ^ b * b.factorial) * (p * (b + c)).choose (p * b) := by ring
    _ = _ := by rw [h1]; ring

lemma expand {R : Type*} [CommRing R] (C : R) (hC : C ^ 3 = 0) (s : Finset ℕ) (v : ℕ → R) :
    2 * ∏ k ∈ s, (1 + C * v k)
      = 2 + 2 * C * (∑ k ∈ s, v k) + C ^ 2 * ((∑ k ∈ s, v k) ^ 2 - ∑ k ∈ s, v k ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, mul_left_comm, ih]
    linear_combination (v a * ((∑ k ∈ s, v k) ^ 2 - ∑ k ∈ s, v k ^ 2)) * hC

lemma sum_inv_sq (p t u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ S p (p ^ (t+1) * u), (Ring.inverse (k : ZMod (p ^ (t+1)))) ^ 2 = 0 := by
  set P := p ^ (t+1) with hP
  have : NeZero P := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : ∀ k : ℕ, IsUnit (k : ZMod P) ↔ ¬ p ∣ k := by
    intro k
    rw [ZMod.isUnit_iff_coprime, hP, Nat.coprime_pow_right_iff (Nat.succ_pos t),
      Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hsmall : ∀ q : ℕ, 0 < q → q < 5 → IsUnit (q : ZMod P) := by
    intro q hq hq5
    rw [hu]
    intro h
    have := Nat.le_of_dvd hq h
    omega
  let g : ZMod P → ZMod P := fun x => Ring.inverse x ^ 2
  have h1 : ∑ k ∈ S p (P * u), (Ring.inverse (k : ZMod P)) ^ 2
      = ∑ k ∈ Ioc 0 (P * u), g (k : ZMod P) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl (fun k _ => ?_)
    split_ifs with h
    · have : ¬ IsUnit (k : ZMod P) := by rw [hu]; exact not_not_intro h
      simp [g, Ring.inverse_non_unit _ this]
    · rfl
  have h2 : ∑ k ∈ range P, g (k : ZMod P) = ∑ x : ZMod P, g x := by
    refine sum_bij (fun k _ => (k : ZMod P)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (mem_range.1 ha), ZMod.val_cast_of_lt (mem_range.1 hb)] at this
    · intro x _
      exact ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  have h3 : ∑ x : ZMod P, g x = 0 := by
    have h2u : IsUnit (2 : ZMod P) := by exact_mod_cast hsmall 2 (by norm_num) (by norm_num)
    have h3u : IsUnit (3 : ZMod P) := by exact_mod_cast hsmall 3 (by norm_num) (by norm_num)
    have hperm : ∑ x : ZMod P, g (2 * x) = ∑ x : ZMod P, g x :=
      Equiv.sum_comp (Units.mulLeft h2u.unit) g
    have hg : ∀ x, g (2 * x) = Ring.inverse (2 : ZMod P) ^ 2 * g x := by
      intro x
      simp only [g]
      rw [Ring.mul_inverse_rev]
      ring
    simp only [hg, ← mul_sum] at hperm
    have hw := Ring.mul_inverse_cancel (2 : ZMod P) h2u
    set w := Ring.inverse (2 : ZMod P)
    set T := ∑ x : ZMod P, g x
    have : (3 : ZMod P) * T = 0 := by
      linear_combination (-4 : ZMod P) * hperm + (T * (2 * w + 1)) * hw
    exact h3u.mul_right_eq_zero.1 this
  have h4 : ∀ u : ℕ, ∑ k ∈ range (P * u), g (k : ZMod P) = 0 := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [h2, h3]
  rw [h1]
  have h6 : ∀ n : ℕ, ∑ k ∈ Ioc 0 n, g (k : ZMod P) + g ((0:ℕ) : ZMod P)
      = ∑ k ∈ range n, g (k : ZMod P) + g (n : ZMod P) := by
    intro n
    induction n with
    | zero => simp
    | succ N ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _), sum_range_succ, ← ih]
      ring
  have h7 := h6 (P * u)
  rw [h4, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_zero] at h7
  exact add_right_cancel (h7.trans (zero_add _).symm)

lemma prod_cong (p t b c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hb : p ^ t ∣ b) (hc : p ^ t ∣ c) :
    ((∏ k ∈ S p (p * b), (p * c + k) : ℕ) : ZMod (p ^ (3*t+3)))
      = ((∏ k ∈ S p (p * b), k : ℕ) : ZMod (p ^ (3*t+3))) := by
  obtain ⟨u, hu⟩ := hb
  obtain ⟨w, hw⟩ := hc
  set q := p ^ (3*t+3) with hq
  set P := p ^ (t+1) with hP
  have hN : p * b = P * u := by rw [hu, hP]; ring
  have hCP : p * c = P * w := by rw [hw, hP]; ring
  have hPq : P ∣ q := pow_dvd_pow _ (by omega)
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hunit : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : ZMod q) := by
    intro k hk
    rw [ZMod.isUnit_iff_coprime, hq, Nat.coprime_pow_right_iff (by omega),
      Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact hk
  have h2u : IsUnit (2 : ZMod q) := by
    have : IsUnit ((2:ℕ) : ZMod q) := hunit 2 (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  set s := S p (p * b) with hs
  have hmem : ∀ k ∈ s, 0 < k ∧ k ≤ p * b ∧ ¬ p ∣ k := by
    intro k hk
    simpa [hs, S, and_assoc] using hk
  set v : ℕ → ZMod q := fun k => Ring.inverse (k : ZMod q) with hv
  set C : ZMod q := ((p * c : ℕ) : ZMod q) with hC
  have hfac : ((∏ k ∈ s, (p * c + k) : ℕ) : ZMod q)
      = ((∏ k ∈ s, k : ℕ) : ZMod q) * ∏ k ∈ s, (1 + C * v k) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl (fun k hk => ?_)
    have h := Ring.mul_inverse_cancel _ (hunit k (hmem k hk).2.2)
    rw [Nat.cast_add, ← hC]
    simp only [hv]
    linear_combination (-C) * h
  rw [hfac]
  suffices ∏ k ∈ s, (1 + C * v k) = 1 by rw [this, mul_one]
  have hq0 : (P : ZMod q) ^ 3 = 0 := by
    have : P ^ 3 = q := by rw [hP, hq, ← pow_mul]; congr 1; ring
    rw [← Nat.cast_pow, this, ZMod.natCast_self]
  have hCe : C = (P : ZMod q) * w := by rw [hC, hCP, Nat.cast_mul]
  have hC3 : C ^ 3 = 0 := by rw [hCe, mul_pow, hq0, zero_mul]
  let φ : ZMod q →+* ZMod P := ZMod.castHom hPq (ZMod P)
  have hker : ∀ x : ZMod q, φ x = 0 → ∃ y, x = (P : ZMod q) * y := by
    intro x hx
    have hx' : ((x.val : ℕ) : ZMod P) = 0 := by
      rw [← map_natCast φ, ZMod.natCast_zmod_val]; exact hx
    rw [ZMod.natCast_eq_zero_iff] at hx'
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, by rw [← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]⟩
  have hφinv : ∀ x : ZMod q, IsUnit x → φ (Ring.inverse x) = Ring.inverse (φ x) := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    rw [Ring.inverse_unit]
    have : φ (y : ZMod q) = (Units.map (φ : ZMod q →* ZMod P) y : ZMod P) := rfl
    rw [this, Ring.inverse_unit, ← map_inv]
    rfl
  have hsq : ∑ k ∈ s, (Ring.inverse (k : ZMod P)) ^ 2 = 0 := by
    rw [hs, hN]
    exact sum_inv_sq p t u hp h5
  have hH2 : φ (∑ k ∈ s, v k ^ 2) = 0 := by
    rw [map_sum, ← hsq]
    refine sum_congr rfl (fun k hk => ?_)
    rw [map_pow]
    simp only [hv]
    rw [hφinv _ (hunit k (hmem k hk).2.2), map_natCast]
  have hlt : ∀ k ∈ s, k < p * b := by
    intro k hk
    obtain ⟨_, h2, h3⟩ := hmem k hk
    refine lt_of_le_of_ne h2 (fun h => h3 ?_)
    rw [h]; exact dvd_mul_right _ _
  have hrefl_mem : ∀ k ∈ s, p * b - k ∈ s := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hmem k hk
    have := hlt k hk
    simp only [hs, S, mem_filter, mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, fun h => h3 ?_⟩
    have := Nat.dvd_sub (dvd_mul_right p b) h
    rwa [Nat.sub_sub_self h2] at this
  have hrefl : ∑ k ∈ s, v (p * b - k) = ∑ k ∈ s, v k := by
    refine sum_nbij' (fun k => p * b - k) (fun k => p * b - k) hrefl_mem hrefl_mem ?_ ?_
      (fun _ _ => rfl)
    · intro k hk; have := hlt k hk; omega
    · intro k hk; have := hlt k hk; omega
  set T := ∑ k ∈ s, v k * v (p * b - k) with hT
  have h2H : 2 * (∑ k ∈ s, v k) = ((p * b : ℕ) : ZMod q) * T := by
    rw [two_mul]
    nth_rewrite 2 [← hrefl]
    rw [← sum_add_distrib, hT, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have a1 := Ring.mul_inverse_cancel _ (hunit k (hmem k hk).2.2)
    have a2 := Ring.mul_inverse_cancel _ (hunit _ (hmem _ (hrefl_mem k hk)).2.2)
    have e : ((p * b : ℕ) : ZMod q) = (k : ZMod q) + ((p * b - k : ℕ) : ZMod q) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (hlt k hk).le]
    rw [e]
    simp only [hv]
    linear_combination (-(Ring.inverse ((p * b - k : ℕ) : ZMod q))) * a1
      + (-(Ring.inverse (k : ZMod q))) * a2
  have hφT : φ T = 0 := by
    have : φ T = - ∑ k ∈ s, (Ring.inverse (k : ZMod P)) ^ 2 := by
      rw [hT, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl (fun k hk => ?_)
      simp only [hv]
      rw [map_mul, hφinv _ (hunit k (hmem k hk).2.2),
        hφinv _ (hunit _ (hmem _ (hrefl_mem k hk)).2.2), map_natCast, map_natCast,
        Nat.cast_sub (hlt k hk).le, hN, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub,
        show (-(k : ZMod P)) = (-1) * (k : ZMod P) by ring, Ring.mul_inverse_rev]
      have : Ring.inverse (-1 : ZMod P) = -1 := by
        have := Ring.inverse_unit (-1 : (ZMod P)ˣ)
        simpa using this
      rw [this]; ring
    rw [this, hsq, neg_zero]
  obtain ⟨y, hy⟩ := hker _ hφT
  obtain ⟨z, hz⟩ := hker _ hH2
  have h2H' : 2 * (∑ k ∈ s, v k) = (P : ZMod q) ^ 2 * (u * y) := by
    rw [h2H, hy, hN, Nat.cast_mul]; ring
  set H := ∑ k ∈ s, v k with hH
  have e1 : C * (2 * H) = 0 := by
    rw [h2H', hCe]; linear_combination ((w : ZMod q) * u * y) * hq0
  have e2 : C * H = 0 := by
    apply h2u.mul_right_eq_zero.1
    rw [← e1]; ring
  have e3 : C ^ 2 * (∑ k ∈ s, v k ^ 2) = 0 := by
    rw [hz, hCe]; linear_combination ((w : ZMod q) ^ 2 * z) * hq0
  have key := expand C hC3 s v
  rw [← hH] at key
  have : 2 * ∏ k ∈ s, (1 + C * v k) = 2 * 1 := by
    rw [key]; linear_combination (2 + C * H) * e2 - e3
  exact h2u.mul_left_cancel this

lemma jac (p t b c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hb : p ^ t ∣ b) (hc : p ^ t ∣ c) :
    ∃ K L : ℕ, ¬ p ∣ K ∧ (p * (b + c)).choose (p * b) * K = (b + c).choose b * L ∧
      (L : ZMod (p ^ (3*t+3))) = (K : ZMod (p ^ (3*t+3))) := by
  refine ⟨_, _, ?_, binom_id p b c hp.pos, prod_cong p t b c hp h5 hb hc⟩
  intro h
  obtain ⟨k, hk, hd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h
  exact (mem_filter.1 hk).2 hd

lemma cancel_pow (p m t k X : ℕ) (hp : p.Prime) (hk : 0 < k) (ht : p ^ t ∣ k)
    (ht' : ¬ p ^ (t+1) ∣ k) (htm : t ≤ m) (h : p ^ m ∣ X * k) : p ^ (m - t) ∣ X := by
  obtain ⟨k', hk'⟩ := ht
  have hnd : ¬ p ∣ k' := by
    intro hd
    apply ht'
    rw [hk', pow_succ]
    exact mul_dvd_mul_left _ hd
  have : p ^ t * p ^ (m - t) ∣ p ^ t * (X * k') := by
    rw [← pow_add, Nat.add_sub_cancel' htm]
    rw [hk'] at h
    rwa [mul_left_comm] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) this
  exact (Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).2 hnd)).dvd_of_dvd_mul_right h2

lemma dvd1 (p m n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (h : p ^ m ∣ n) : p ^ m ∣ n.choose k * k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [← Nat.add_one_mul_choose_eq]
  exact dvd_mul_of_dvd_left h _

lemma id2 (M i : ℕ) (hM : 0 < M) : (M + i - 1).choose i * (M + i) = (M + i).choose i * M := by
  have := Nat.choose_mul_succ_eq (M + i - 1) i
  rwa [show M + i - 1 + 1 = M + i by omega, show M + i - i = M by omega] at this

lemma dvd2 (p m M k : ℕ) (hk : 0 < k) (hM : 0 < M) (h : p ^ m ∣ M) :
    p ^ m ∣ (M + k - 1).choose k * k := by
  have h1 := id2 M k hM
  have h2 : (M + k - 1).choose k * k + (M+k-1).choose k * M = (M + k).choose k * M := by
    rw [← h1]; ring
  have h3 : p ^ m ∣ (M + k - 1).choose k * k + (M+k-1).choose k * M := by
    rw [h2]; exact dvd_mul_of_dvd_right h _
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h _)).1 h3

def term (N j : ℕ) : ℕ := (Nat.choose (7 * N) (3 * N - j)) ^ 2 * Nat.choose (N + j - 1) j

lemma nondiv (p r N j : ℕ) (hp : p.Prime) (hN : 0 < N) (h : p ^ r ∣ N) (hj : j ≤ 3 * N)
    (hnd : ¬ p ∣ j) : p ^ (3 * r) ∣ term N j := by
  have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h0 => hnd (h0 ▸ dvd_zero _))
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]
  have hpN : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) h
  have hk0 : 0 < 3 * N - j := by
    rcases Nat.eq_or_lt_of_le hj with e | e
    · exact absurd (e ▸ dvd_mul_of_dvd_right hpN 3) hnd
    · omega
  have hnk : ¬ p ∣ 3 * N - j := by
    intro hd
    have := Nat.dvd_sub (dvd_mul_of_dvd_right hpN 3) hd
    rw [Nat.sub_sub_self hj] at this
    exact hnd this
  have a1 := cancel_pow p r 0 (3*N-j) ((7*N).choose (3*N-j)) hp hk0 (by simp) (by simpa using hnk)
    (Nat.zero_le _) (dvd1 p r _ _ hk0 (by omega) (dvd_mul_of_dvd_right h 7))
  have a2 := cancel_pow p r 0 j ((N+j-1).choose j) hp hj0 (by simp) (by simpa using hnd)
    (Nat.zero_le _) (dvd2 p r N j hj0 hN h)
  rw [Nat.sub_zero] at a1 a2
  rw [show 3 * r = r * 2 + r by ring, pow_add, pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd a1 2) a2

lemma divcase (p m M i : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hM : 0 < M) (hm : p ^ m ∣ M)
    (hi : i ≤ 3 * M) :
    (term (p * M) (p * i) : ZMod (p ^ (3*m+3))) = (term M i : ZMod (p ^ (3*m+3))) := by
  have hex : ∃ t, t ≤ m ∧ p ^ t ∣ i ∧ (t < m → ¬ p ^ (t+1) ∣ i) := by
    have : ∀ n, n ≤ m → ∃ t, t ≤ n ∧ p ^ t ∣ i ∧ (t < n → ¬ p ^ (t+1) ∣ i) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨0, le_refl _, by simp, by omega⟩
      | succ n ih =>
        intro hn
        obtain ⟨t, h1, h2, h3⟩ := ih (by omega)
        by_cases h : t < n
        · exact ⟨t, by omega, h2, fun _ => h3 h⟩
        · have : t = n := by omega
          subst this
          by_cases hd : p ^ (t+1) ∣ i
          · exact ⟨t+1, le_refl _, hd, by omega⟩
          · exact ⟨t, by omega, h2, fun _ => hd⟩
    exact this m le_rfl
  obtain ⟨t, htm, hti, htn⟩ := hex
  have htM : p ^ t ∣ M := dvd_trans (pow_dvd_pow _ htm) hm
  have hk : p ^ t ∣ 3 * M - i := Nat.dvd_sub (dvd_mul_of_dvd_right htM 3) hti
  have hc : p ^ t ∣ 4 * M + i := dvd_add (dvd_mul_of_dvd_right htM 4) hti
  obtain ⟨K1, L1, nd1, e1, c1⟩ := jac p t (3*M - i) (4*M+i) hp h5 hk hc
  obtain ⟨K2, L2, nd2, e2, c2⟩ := jac p t i M hp h5 hti htM
  have s1 : 3 * M - i + (4 * M + i) = 7 * M := by omega
  have s2 : p * (3 * M - i) = 3 * (p * M) - p * i := by
    rw [Nat.mul_sub]; congr 1; ring
  rw [s1, s2, show p * (7 * M) = 7 * (p * M) by ring] at e1
  have e2' : (p * M + p * i - 1).choose (p * i) * K2 = (M + i - 1).choose i * L2 := by
    have a := id2 M i hM
    have b := id2 (p * M) (p * i) (Nat.mul_pos hp.pos hM)
    rw [show p * M + p * i = p * (i + M) by ring] at b ⊢
    rw [Nat.add_comm i M] at e2 b ⊢
    have b' : (p * (M + i) - 1).choose (p * i) * (M + i) = (p * (M + i)).choose (p * i) * M := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      linear_combination b
    apply Nat.eq_of_mul_eq_mul_right (show 0 < M + i by omega)
    calc _ = ((p * (M + i) - 1).choose (p * i) * (M + i)) * K2 := by ring
      _ = ((p * (M + i)).choose (p * i) * K2) * M := by rw [b']; ring
      _ = ((M + i).choose i * M) * L2 := by rw [e2]; ring
      _ = _ := by rw [← a]; ring
  set K := K1 ^ 2 * K2 with hK
  set L := L1 ^ 2 * L2 with hL
  have eq : term (p * M) (p * i) * K = term M i * L := by
    unfold term
    rw [hK, hL]
    calc _ = ((7 * (p * M)).choose (3 * (p * M) - p * i) * K1) ^ 2
          * ((p * M + p * i - 1).choose (p * i) * K2) := by ring
      _ = _ := by rw [e1, e2']; ring
  have cLK : (L : ZMod (p ^ (3*t+3))) = (K : ZMod (p ^ (3*t+3))) := by
    rw [hK, hL]; push_cast; rw [c1, c2]
  have hY : p ^ (3 * (m - t)) ∣ term M i := by
    rcases Nat.eq_or_lt_of_le htm with h | h
    · simp [h]
    have hni := htn h
    have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h0 => hni (h0 ▸ dvd_zero _))
    have hnk : ¬ p ^ (t+1) ∣ 3 * M - i := by
      intro hd
      have h3M : p ^ (t+1) ∣ 3 * M := dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ h) hm) 3
      have := Nat.dvd_sub h3M hd
      rw [Nat.sub_sub_self hi] at this
      exact hni this
    have hk0 : 0 < 3 * M - i := Nat.pos_of_ne_zero (fun h0 => hnk (h0 ▸ dvd_zero _))
    have a1 := cancel_pow p m t (3*M-i) ((7*M).choose (3*M-i)) hp hk0 hk hnk htm
      (dvd1 p m _ _ hk0 (by omega) (dvd_mul_of_dvd_right hm 7))
    have a2 := cancel_pow p m t i ((M+i-1).choose i) hp hi0 hti hni htm (dvd2 p m M i hi0 hM hm)
    rw [show 3 * (m-t) = (m-t) * 2 + (m-t) by ring, pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd a1 2) a2
  have hLK : ((p ^ (3*t+3) : ℕ) : ℤ) ∣ (K : ℤ) - L :=
    Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 cLK)
  have hprod : ((p ^ (3*m+3) : ℕ) : ℤ) ∣ (term M i : ℤ) * ((K : ℤ) - L) := by
    have e : p ^ (3*m+3) = p ^ (3 * (m-t)) * p ^ (3*t+3) := by
      rw [← pow_add]; congr 1; omega
    rw [e, Nat.cast_mul]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.2 hY) hLK
  have hprod2 : ((p ^ (3*m+3) : ℕ) : ℤ) ∣ ((term M i : ℤ) - term (p*M) (p*i)) * K := by
    have : ((term M i : ℤ) - term (p*M) (p*i)) * K = (term M i : ℤ) * ((K : ℤ) - L) := by
      have : (term (p * M) (p * i) : ℤ) * K = term M i * L := by exact_mod_cast eq
      linear_combination -this
    rw [this]; exact hprod
  have hKnd : ¬ p ∣ K := by
    rw [hK]
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact nd1 (hp.dvd_of_dvd_pow h)
    · exact nd2 h
  have hcop : IsCoprime ((p ^ (3*m+3) : ℕ) : ℤ) (K : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).2 hKnd))
  have fin := hcop.dvd_of_dvd_mul_right hprod2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.modEq_iff_dvd.2 fin)

lemma main (p m M : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hM : 0 < M) (hm : p ^ m ∣ M) :
    OeisA365027.a (p * M) ≡ OeisA365027.a M [MOD p ^ (3 * (m+1))] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have ha : ∀ N, OeisA365027.a N = ∑ j ∈ range (3 * N + 1), term N j := fun N => rfl
  rw [ha, ha, Nat.cast_sum, Nat.cast_sum]
  rw [← sum_filter_add_sum_filter_not (range (3 * (p * M) + 1)) (fun j => p ∣ j)]
  have h0 : ∑ j ∈ (range (3 * (p * M) + 1)).filter (fun j => ¬ p ∣ j),
      (term (p * M) j : ZMod (p ^ (3 * (m+1)))) = 0 := by
    refine sum_eq_zero (fun j hj => ?_)
    rw [mem_filter, mem_range] at hj
    rw [ZMod.natCast_eq_zero_iff]
    refine nondiv p (m+1) (p*M) j hp (Nat.mul_pos hp.pos hM) ?_ (by omega) hj.2
    rw [pow_succ']
    exact mul_dvd_mul_left _ hm
  have himg : (range (3 * (p * M) + 1)).filter (fun j => p ∣ j)
      = (range (3 * M + 1)).image (fun i => p * i) := by
    ext j
    simp only [mem_filter, mem_range, mem_image, Nat.lt_succ_iff]
    have e : 3 * (p * M) = p * (3 * M) := by ring
    rw [e]
    constructor
    · rintro ⟨h, i, rfl⟩
      exact ⟨i, Nat.le_of_mul_le_mul_left h hp.pos, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨Nat.mul_le_mul_left p h, dvd_mul_right _ _⟩
  rw [h0, add_zero, himg, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  exact divcase p m M i hp h5 hM hm (by omega)

end BdrA365027

theorem solution : type_of% @_root_.OeisA365027.a_supercongruence := by
  intro p n r hp h5 hn hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have e : n * p ^ (m+1) = p * (n * p ^ m) := by ring
  rw [e, Nat.add_sub_cancel]
  exact BdrA365027.main p m (n * p ^ m) hp h5 (Nat.mul_pos hn (pow_pos hp.pos _))
    (dvd_mul_left _ _)
