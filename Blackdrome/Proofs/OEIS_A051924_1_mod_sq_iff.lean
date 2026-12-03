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
import FormalConjecturesUtil
import Blackdrome.Statements.OEIS_A051924_1

open Finset

namespace BdrA051924

def rp (c m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 1 else (c + lo) % m
  | d+1, lo, len => rp c m d lo (len/2) * rp c m d (lo + len/2) (len - len/2) % m

lemma rp_spec (c m : ℕ) : ∀ d lo len, len ≤ 2^d →
    (rp c m d lo len : ZMod m) = ∏ i ∈ range len, ((c + lo + i : ℕ) : ZMod m) := by
  intro d
  induction d with
  | zero =>
    intro lo len h
    have : len = 0 ∨ len = 1 := by simp at h; omega
    rcases this with rfl | rfl
    · simp [rp]
    · simp [rp, ZMod.natCast_mod]
  | succ d ih =>
    intro lo len h
    rw [pow_succ] at h
    simp only [rp, ZMod.natCast_mod, Nat.cast_mul]
    rw [ih lo (len/2) (by omega), ih (lo + len/2) (len - len/2) (by omega)]
    conv_rhs => rw [show len = len/2 + (len - len/2) by omega, prod_range_add]
    congr 1
    refine prod_congr (by congr 1; try omega) fun i _ => ?_
    congr 1
    omega

lemma prod_Ico_fact (n : ℕ) : ∏ i ∈ Ico 1 (n+1), i = n.factorial :=
  prod_Ico_id_eq_factorial n

lemma prod_add_choose (n : ℕ) :
    ∏ i ∈ Ico 1 (n+1), (n + i) = (2*n).choose n * n.factorial := by
  have h1 : ∏ i ∈ Ico 1 (n+1), (n + i) = (n+1).ascFactorial n := by
    rw [prod_Ico_eq_prod_range, Nat.ascFactorial_eq_prod_range]
    refine prod_congr (by simp) fun i _ => by omega
  rw [h1, Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]
  congr 2
  omega

lemma filter_mult (p : ℕ) (hp : 0 < p) :
    (Ico 1 (p^2+1)).filter (fun i => p ∣ i) = (Ico 1 (p+1)).image (fun j => p * j) := by
  ext i
  simp only [mem_filter, mem_Ico, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, j, rfl⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at h1
      · exact h
    · have : p * j ≤ p * p := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hp
      omega
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · exact Nat.mul_pos hp h1
    · have : p * j ≤ p * p := Nat.mul_le_mul_left _ (by omega)
      nlinarith

lemma key (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (((2*p^2).choose (p^2) : ℕ) : ZMod (p^4)) = (((2*p).choose p : ℕ) : ZMod (p^4)) := by
  have hp0 : 0 < p := hp.pos
  set S := (Ico 1 (p^2+1)).filter (fun i => ¬ p ∣ i) with hS
  set P := ∏ i ∈ S, (p^2 + i) with hP
  set Q := ∏ i ∈ S, i with hQ
  have split : ∀ f : ℕ → ℕ, ∏ i ∈ Ico 1 (p^2+1), f i
      = (∏ j ∈ Ico 1 (p+1), f (p*j)) * ∏ i ∈ S, f i := by
    intro f
    rw [← prod_filter_mul_prod_filter_not (Ico 1 (p^2+1)) (fun i => p ∣ i), filter_mult p hp0,
      prod_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp0 h
  have e1 := split (fun i => p^2 + i)
  have e2 := split (fun i => i)
  rw [prod_add_choose] at e1
  rw [prod_Ico_fact] at e2
  have e3 : ∏ j ∈ Ico 1 (p+1), (p^2 + p*j) = p^p * ((2*p).choose p * p.factorial) := by
    rw [← prod_add_choose]
    have : ∀ j, p^2 + p*j = p * (p + j) := fun j => by ring
    simp_rw [this]
    rw [prod_mul_distrib, prod_const]
    simp
  have e4 : ∏ j ∈ Ico 1 (p+1), (p*j) = p^p * p.factorial := by
    rw [prod_mul_distrib, prod_const, prod_Ico_fact]
    simp
  rw [e3] at e1
  rw [e4] at e2
  have main : (2*p^2).choose (p^2) * Q = (2*p).choose p * P := by
    have hpos : 0 < p^p * p.factorial := Nat.mul_pos (pow_pos hp0 _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e2] at e1
    rw [← hP, ← hQ] at e1
    calc p^p * p.factorial * ((2*p^2).choose (p^2) * Q)
        = (2*p^2).choose (p^2) * (p^p * p.factorial * Q) := by ring
      _ = p^p * ((2*p).choose p * p.factorial) * P := e1
      _ = p^p * p.factorial * ((2*p).choose p * P) := by ring

  have mem : ∀ i ∈ S, 1 ≤ i ∧ i < p^2 ∧ ¬ p ∣ i := by
    intro i hi
    rw [hS, mem_filter, mem_Ico] at hi
    refine ⟨hi.1.1, ?_, hi.2⟩
    rcases Nat.lt_or_ge i (p^2) with h | h
    · exact h
    · have : i = p^2 := by omega
      exact absurd (this ▸ dvd_pow_self p two_ne_zero) hi.2
  have mem' : ∀ i ∈ S, p^2 - i ∈ S := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := mem i hi
    rw [hS, mem_filter, mem_Ico]
    refine ⟨by omega, fun h => h3 ?_⟩
    have := Nat.dvd_sub (dvd_pow_self p two_ne_zero) h
    rwa [Nat.sub_sub_self h2.le] at this
  have refl : ∀ f : ℕ → ZMod (p^4), ∏ i ∈ S, f (p^2 - i) = ∏ i ∈ S, f i := by
    intro f
    refine prod_nbij' (fun i => p^2 - i) (fun i => p^2 - i) mem' mem' ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have := (mem i hi).2.1
      omega
    · intro i hi
      have := (mem i hi).2.1
      omega
  have h4 : ((p : ZMod (p^4)))^4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have sq : (P : ZMod (p^4))^2 = (Q : ZMod (p^4))^2 := by
    have a1 : (P : ZMod (p^4))^2
        = ∏ i ∈ S, (((p:ZMod (p^4))^2 + (i:ℕ)) * ((p:ZMod (p^4))^2 + ((p^2 - i : ℕ) : ZMod (p^4)))) := by
      rw [prod_mul_distrib, refl (fun i => (p:ZMod (p^4))^2 + (i : ZMod (p^4))), sq, hP]
      push_cast
      rfl
    have a2 : (Q : ZMod (p^4))^2
        = ∏ i ∈ S, ((i : ZMod (p^4)) * ((p^2 - i : ℕ) : ZMod (p^4))) := by
      rw [prod_mul_distrib, refl (fun i => (i : ZMod (p^4))), sq, hQ]
      push_cast
      rfl
    rw [a1, a2]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (mem i hi).2.1.le]
    push_cast
    linear_combination (2 : ZMod (p^4)) * h4
  have cop : ∀ x : ℕ, ¬ p ∣ x → IsUnit (x : ZMod (p^4)) := by
    intro x hx
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 hx).symm))
  have uQ : IsUnit (Q : ZMod (p^4)) := by
    rw [hQ, Nat.cast_prod, IsUnit.prod_iff]
    exact fun i hi => cop i (mem i hi).2.2
  have uPQ : IsUnit ((P + Q : ℕ) : ZMod (p^4)) := by
    apply cop
    intro h
    have hPQ : (P : ZMod p) = (Q : ZMod p) := by
      rw [hP, hQ, Nat.cast_prod, Nat.cast_prod]
      refine prod_congr rfl fun i _ => ?_
      simp
    have h0 : ((P + Q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_add, hPQ, ← two_mul] at h0
    haveI : Fact p.Prime := ⟨hp⟩
    rcases mul_eq_zero.1 h0 with h2 | hq
    · have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 this)
      omega
    · rw [hQ, Nat.cast_prod, prod_eq_zero_iff] at hq
      obtain ⟨i, hi, h0⟩ := hq
      exact (mem i hi).2.2 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have PQ : (P : ZMod (p^4)) = (Q : ZMod (p^4)) := by
    have : ((P : ZMod (p^4)) - Q) * ((P + Q : ℕ) : ZMod (p^4)) = 0 := by
      push_cast
      linear_combination sq
    exact sub_eq_zero.1 (uPQ.mul_left_eq_zero.1 this)
  have := congrArg (fun x : ℕ => (x : ZMod (p^4))) main
  simp only [Nat.cast_mul] at this
  rw [PQ] at this
  exact uQ.mul_right_cancel this

lemma small (p : ℕ) (hp : p.Prime) (d : ℕ) (hd : p - 1 ≤ 2^d)
    (h : rp p (p^4) d 1 (p-1) = rp 0 (p^4) d 1 (p-1)) :
    (((2*p).choose p : ℕ) : ZMod (p^4)) = 2 := by
  have hp0 : 0 < p := hp.pos
  have h' := congrArg (fun x : ℕ => (x : ZMod (p^4))) h
  simp only [rp_spec _ _ _ _ _ hd, ← Nat.cast_prod] at h'
  have l : ∏ i ∈ range (p-1), (p + 1 + i) = (2*p-1).choose (p-1) * (p-1).factorial := by
    have : ∏ i ∈ range (p-1), (p + 1 + i) = (p+1).ascFactorial (p-1) := by
      rw [Nat.ascFactorial_eq_prod_range]
    rw [this, Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]
    congr 2
    omega
  have r : ∏ i ∈ range (p-1), (0 + 1 + i) = (p-1).factorial := by
    rw [← prod_range_add_one_eq_factorial]
    exact prod_congr rfl fun i _ => by omega
  rw [l, r, Nat.cast_mul] at h'
  have u : IsUnit (((p-1).factorial : ℕ) : ZMod (p^4)) := by
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    refine (hp.coprime_iff_not_dvd.2 ?_).symm
    rw [hp.dvd_factorial]
    omega
  have c1 : (((2*p-1).choose (p-1) : ℕ) : ZMod (p^4)) = 1 :=
    u.mul_right_cancel (by rw [one_mul]; exact h')
  have c2 : (2*p).choose p = 2 * (2*p-1).choose (p-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [show 2*(k+1) = (2*k+1)+1 by ring, Nat.choose_succ_succ',
      show 2*k+1+1-1 = 2*k+1 by omega, show k+1-1 = k by omega,
      ← Nat.choose_symm_half k]
    ring
  rw [c2, Nat.cast_mul, c1]
  simp

lemma final (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hc : (((2*p).choose p : ℕ) : ZMod (p^4)) = 2) :
    OeisA051924.a (p^2) % (p^2)^2 = p^2 + 2 := by
  have hA := (key p hp h5).trans hc
  have hn : 25 ≤ p^2 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, p^2 = m + 1 := ⟨p^2 - 1, by omega⟩
  have hrec := Nat.succ_mul_centralBinom_succ m
  have hle : m.centralBinom ≤ (m+1).centralBinom := by
    have : (m+1) * m.centralBinom ≤ (m+1) * (m+1).centralBinom := by
      rw [hrec]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have ha : OeisA051924.a (p^2) = (m+1).centralBinom - m.centralBinom := by
    unfold OeisA051924.a
    rw [hm, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
      show 2*(m+1)-2 = 2*m by omega, show m+1-1 = m by omega]
  have hA' : (((m+1).centralBinom : ℕ) : ZMod (p^4)) = 2 := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← hm]; exact hA
  have hn2 : (((m+1 : ℕ)) : ZMod (p^4))^2 = 0 := by
    rw [← hm, ← Nat.cast_pow, show (p^2)^2 = p^4 by ring, ZMod.natCast_self]
  have u2 : IsUnit (2 : ZMod (p^4)) := by
    have : IsUnit ((2:ℕ) : ZMod (p^4)) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      refine (hp.coprime_iff_not_dvd.2 fun h => ?_).symm
      have := Nat.le_of_dvd (by norm_num) h
      omega
    exact_mod_cast this
  have rec' := congrArg (fun x : ℕ => (x : ZMod (p^4))) hrec
  simp only [Nat.cast_mul] at rec'
  rw [hA'] at rec'
  have e : ((m+1 : ℕ) : ZMod (p^4))
      = (2 * ((m+1 : ℕ) : ZMod (p^4)) - 1) * (m.centralBinom : ZMod (p^4)) := by
    apply u2.mul_right_cancel
    rw [rec']
    push_cast
    ring
  have hB : (m.centralBinom : ZMod (p^4)) = -((m+1 : ℕ) : ZMod (p^4)) := by
    linear_combination
      (2 * ((m+1 : ℕ) : ZMod (p^4)) + 1) * e + (4 * (m.centralBinom : ZMod (p^4)) - 2) * hn2
  have res : ((OeisA051924.a (p^2) : ℕ) : ZMod (p^4)) = ((p^2 + 2 : ℕ) : ZMod (p^4)) := by
    rw [ha, Nat.cast_sub hle, hA', hB, hm]
    push_cast
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at res
  rw [show (p^2)^2 = p^4 by ring, res]
  apply Nat.mod_eq_of_lt
  have : p^4 = p^2 * p^2 := by ring
  rw [this]
  nlinarith

lemma comp : rp 16843 (16843^4) 15 1 (16843-1) = rp 0 (16843^4) 15 1 (16843-1) := by
  decide +kernel

lemma refute (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (d : ℕ) (hd : p - 1 ≤ 2^d)
    (hr : rp p (p^4) d 1 (p-1) = rp 0 (p^4) d 1 (p-1)) :
    ¬ ∀ n : ℕ, 1 ≤ n → (OeisA051924.a n % n ^ 2 = n + 2 ↔ n.Prime ∧ Odd n) := by
  intro h
  have h1 := final p hp h5 (small p hp d hd hr)
  have h2 := (h (p^2) (Nat.one_le_pow _ _ hp.pos)).1 h1
  exact Nat.Prime.not_prime_pow (le_refl 2) h2.1

end BdrA051924

theorem solution : ¬ (type_of% @_root_.OeisA051924.mod_sq_iff) :=
  BdrA051924.refute 16843 (by norm_num) (by norm_num) 15 (by norm_num) BdrA051924.comp
