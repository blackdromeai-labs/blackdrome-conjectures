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
public import Blackdrome.Statements.OEIS_A241023_1
import Blackdrome.Statements.OEIS_A241023_1

open Finset

namespace Sol

variable {p : ℕ} [hpf : Fact p.Prime]

noncomputable def v (j : ℕ) : ℤ_[p] := Ring.inverse (j : ℤ_[p])

lemma isU (j : ℕ) (h : ¬ p ∣ j) : IsUnit (j : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => h ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (j : ℤ)).1 (by simpa using hlt)
  exact_mod_cast this

lemma v_mul (j : ℕ) (h : ¬ p ∣ j) : (j : ℤ_[p]) * v j = 1 :=
  Ring.mul_inverse_cancel _ (isU j h)

lemma v_zero (j : ℕ) (h : p ∣ j) : (v j : ℤ_[p]) = 0 := by
  apply Ring.inverse_non_unit
  rw [PadicInt.isUnit_iff]
  have : ‖((j : ℤ) : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd (p := p) (j : ℤ)).2 (by exact_mod_cast h)
  simp only [Int.cast_natCast] at this
  exact this.ne

lemma dvd_iff_zmod (m : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ x ↔ PadicInt.toZModPow m x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma map_v (m : ℕ) (hm : 0 < m) (j : ℕ) :
    PadicInt.toZModPow m (v j : ℤ_[p]) = Ring.inverse (j : ZMod (p ^ m)) := by
  by_cases h : p ∣ j
  · rw [v_zero j h, map_zero, Ring.inverse_non_unit]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hm, Nat.coprime_comm,
      hpf.out.coprime_iff_not_dvd]
    exact not_not_intro h
  · have hu : IsUnit (j : ZMod (p ^ m)) := by
      have := (isU j h).map (PadicInt.toZModPow m)
      rwa [map_natCast] at this
    have h1 := congrArg (PadicInt.toZModPow m) (v_mul j h)
    rw [map_mul, map_natCast, map_one] at h1
    calc PadicInt.toZModPow m (v j : ℤ_[p])
        = (Ring.inverse (j : ZMod (p ^ m)) * j) * PadicInt.toZModPow m (v j : ℤ_[p]) := by
          rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = _ := by rw [mul_assoc, h1, mul_one]

lemma unit_small (m : ℕ) (hm : 0 < m) (j : ℕ) (h : ¬ p ∣ j) : IsUnit (j : ZMod (p ^ m)) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hm, Nat.coprime_comm,
    hpf.out.coprime_iff_not_dvd]
  exact h

lemma sum_zmod (q : ℕ) [NeZero q] (f : ZMod q → ZMod q) :
    ∑ t ∈ range q, f (t : ZMod q) = ∑ x : ZMod q, f x := by
  refine Finset.sum_bij' (fun t _ => (t : ZMod q)) (fun x _ => x.val) (by simp)
    (fun x _ => by simpa using ZMod.val_lt x) ?_ (by simp) (by simp)
  intro t ht
  exact ZMod.val_cast_of_lt (by simpa using ht)

lemma sq_block (hp5 : 5 ≤ p) (m c : ℕ) (hm : 0 < m) :
    (p : ℤ_[p]) ^ m ∣ ∑ t ∈ range (p ^ m), v (c * p ^ m + t) ^ 2 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  rw [dvd_iff_zmod, map_sum]
  have e : ∀ t, PadicInt.toZModPow m (v (c * p ^ m + t) ^ 2 : ℤ_[p])
      = (Ring.inverse (t : ZMod (p ^ m))) ^ 2 := by
    intro t
    rw [map_pow, map_v m hm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  simp_rw [e]
  rw [sum_zmod (p ^ m) (fun x => Ring.inverse x ^ 2)]
  have h2 : IsUnit ((2 : ℕ) : ZMod (p ^ m)) := unit_small m hm 2 (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)
  have h3 : IsUnit ((3 : ℕ) : ZMod (p ^ m)) := unit_small m hm 3 (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)
  push_cast at h2 h3
  set S := ∑ x : ZMod (p ^ m), Ring.inverse x ^ 2 with hS
  have key : S = Ring.inverse (2 : ZMod (p ^ m)) ^ 2 * S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (Units.mulLeft h2.unit)]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Units.mulLeft_apply, IsUnit.unit_spec]
    rw [Ring.mul_inverse_rev, mul_pow, mul_comm]
  have h4 : (2 : ZMod (p ^ m)) * Ring.inverse 2 = 1 := Ring.mul_inverse_cancel _ h2
  have : (3 : ZMod (p ^ m)) * S = 0 := by
    have : (4 : ZMod (p ^ m)) * S = S := by
      conv_lhs => rw [key]
      linear_combination (S * (2 * Ring.inverse (2 : ZMod (p ^ m)) + 1)) * h4
    linear_combination this
  exact h3.mul_right_eq_zero.1 this

lemma alt_block (hp2 : Odd p) (m c : ℕ) (hm : 0 < m) :
    (p : ℤ_[p]) ^ m ∣ ∑ t ∈ range (p ^ m), (-1) ^ (c * p ^ m + t) * v (c * p ^ m + t) ^ 2 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  rw [dvd_iff_zmod, map_sum]
  have e : ∀ t, PadicInt.toZModPow m ((-1) ^ (c * p ^ m + t) * v (c * p ^ m + t) ^ 2 : ℤ_[p])
      = (-1) ^ (c * p ^ m) * ((-1) ^ t * (Ring.inverse (t : ZMod (p ^ m))) ^ 2) := by
    intro t
    rw [map_mul, map_pow, map_pow, map_neg, map_one, map_v m hm, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, zero_add, pow_add, mul_assoc]
  simp_rw [e]
  rw [← Finset.mul_sum]
  set f : ℕ → ZMod (p ^ m) := fun t => (-1) ^ t * (Ring.inverse (t : ZMod (p ^ m))) ^ 2 with hf
  have hz : f (p ^ m) = 0 := by
    have : ¬ IsUnit (0 : ZMod (p ^ m)) := by
      have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow hm.ne' hpf.out.one_lt⟩
      exact not_isUnit_zero
    simp only [hf, ZMod.natCast_self, Ring.inverse_non_unit _ this]
    ring
  have h0 : ∑ t ∈ range (p ^ m + 1), f t = ∑ t ∈ range (p ^ m), f t := by
    rw [sum_range_succ, hz, add_zero]
  have hr : ∑ t ∈ range (p ^ m + 1), f (p ^ m + 1 - 1 - t) = -∑ t ∈ range (p ^ m + 1), f t := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ≤ p ^ m := by simp at ht; omega
    rw [Nat.add_sub_cancel]
    have hs : (-1 : ZMod (p ^ m)) ^ (p ^ m - t) = -(-1) ^ t := by
      have h1 : (-1 : ZMod (p ^ m)) ^ (p ^ m - t) * (-1) ^ t = -1 := by
        rw [← pow_add, Nat.sub_add_cancel ht', (hp2.pow).neg_one_pow]
      have h2 : (-1 : ZMod (p ^ m)) ^ t * (-1) ^ t = 1 := by
        rw [← mul_pow]; simp
      linear_combination (-1 : ZMod (p ^ m)) ^ t * h1 - (-1 : ZMod (p ^ m)) ^ (p ^ m - t) * h2
    have hi : Ring.inverse (-(t : ZMod (p ^ m))) = -Ring.inverse (t : ZMod (p ^ m)) := by
      rw [← neg_one_mul, Ring.mul_inverse_rev]
      have : Ring.inverse (-1 : ZMod (p ^ m)) = -1 := by
        have := Ring.inverse_unit (-1 : (ZMod (p ^ m))ˣ)
        simpa using this
      rw [this, mul_neg_one]
    simp only [hf, Nat.cast_sub ht', ZMod.natCast_self, zero_sub, hs, hi]
    ring
  rw [sum_range_reflect, h0] at hr
  have h2 : IsUnit ((2 : ℕ) : ZMod (p ^ m)) := unit_small m hm 2 (fun h => by
    have h' := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).1 h
    rw [h'] at hp2; exact absurd hp2 (by decide))
  push_cast at h2
  have : ∑ t ∈ range (p ^ m), f t = 0 :=
    h2.mul_right_eq_zero.1 (by linear_combination hr)
  rw [this, mul_zero]

lemma blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L B : ℕ) :
    ∑ k ∈ range (L * B), f k = ∑ c ∈ range L, ∑ t ∈ range B, f (c * B + t) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma prod_exp {ι : Type*} (s : Finset ι) (c : ℤ_[p]) (f : ι → ℤ_[p]) :
    c ^ 2 ∣ ∏ i ∈ s, (1 + c * f i) - 1 - c * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih
    rw [prod_insert ha, sum_insert ha]
    have : ∏ i ∈ s, (1 + c * f i) = 1 + c * ∑ i ∈ s, f i + c ^ 2 * w := by
      linear_combination hw
    rw [this]
    exact ⟨w + f a * ∑ i ∈ s, f i + c * f a * w, by ring⟩

noncomputable def U (b : ℕ) (x : ℤ_[p]) : ℤ_[p] := ∏ j ∈ range (p * b), (1 + x * v j)

lemma U_jac (hp5 : 5 ≤ p) (b d α β γ : ℕ) (ha : p ^ α ∣ b + d) (hb : p ^ β ∣ b) (hd : p ^ γ ∣ d)
    (hle : β ≤ γ) : (p : ℤ_[p]) ^ (3 + α + β + γ) ∣ U (p := p) b ((p : ℤ_[p]) * (d : ℤ_[p])) - 1 := by
  set x : ℤ_[p] := (p : ℤ_[p]) * d with hx
  set c : ℤ_[p] := x * (x + (p * b : ℕ)) with hc
  have hext : U b x = ∏ j ∈ range (p * b + 1), (1 + x * v j) := by
    rw [prod_range_succ, v_zero (p * b) (dvd_mul_right _ _), mul_zero, add_zero, mul_one, U]
  have hsq : U b x ^ 2 = ∏ j ∈ range (p * b + 1), (1 + c * (v j * v (p * b - j))) := by
    have hr := prod_range_reflect (fun j => (1 + x * v j : ℤ_[p])) (p * b + 1)
    rw [sq]
    conv_lhs => arg 2; rw [hext, ← hr]
    rw [hext, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j ≤ p * b := by simp at hj; omega
    rw [show p * b + 1 - 1 - j = p * b - j by omega]
    by_cases h : p ∣ j
    · have h' : p ∣ p * b - j := Nat.dvd_sub (dvd_mul_right _ _) h
      rw [v_zero _ h, v_zero _ h']; ring
    · have h' : ¬ p ∣ p * b - j := fun hh => h (by
        have := Nat.dvd_sub (dvd_mul_right p b) hh
        rwa [Nat.sub_sub_self hj'] at this)
      have e1 := v_mul _ h
      have e2 := v_mul _ h'
      rw [Nat.cast_sub hj'] at e2
      rw [hc]
      linear_combination (-(x * v (p * b - j))) * e1 - (x * v j) * e2
  have hsum : (p : ℤ_[p]) ^ (β + 1) ∣ ∑ j ∈ range (p * b + 1), v j * v (p * b - j) := by
    have h1 : (p : ℤ_[p]) ^ (β + 1) ∣ ∑ j ∈ range (p * b + 1), (v j : ℤ_[p]) ^ 2 := by
      rw [sum_range_succ, v_zero (p * b) (dvd_mul_right _ _), zero_pow two_ne_zero, add_zero]
      obtain ⟨e, he⟩ := hb
      rw [show p * b = e * p ^ (β + 1) by rw [he]; ring, blocks]
      exact dvd_sum fun i _ => sq_block hp5 (β + 1) i (by omega)
    have h2 : (p : ℤ_[p]) ^ (β + 1) ∣
        ∑ j ∈ range (p * b + 1), (v j * v (p * b - j) + (v j : ℤ_[p]) ^ 2) := by
      refine dvd_sum fun j hj => ?_
      have hj' : j ≤ p * b := by simp at hj; omega
      by_cases h : p ∣ j
      · rw [v_zero _ h]; simp
      · have h' : ¬ p ∣ p * b - j := fun hh => h (by
          have := Nat.dvd_sub (dvd_mul_right p b) hh
          rwa [Nat.sub_sub_self hj'] at this)
        have e1 := v_mul _ h
        have e2 := v_mul _ h'
        rw [Nat.cast_sub hj'] at e2
        have : (v j * v (p * b - j) + (v j : ℤ_[p]) ^ 2)
            = ((p * b : ℕ) : ℤ_[p]) * (v j ^ 2 * v (p * b - j)) := by
          linear_combination (-(v j * v (p * b - j))) * e1 - (v j ^ 2) * e2
        rw [this]
        apply Dvd.dvd.mul_right
        have : p ^ (β + 1) ∣ p * b := by
          rw [pow_succ']; exact mul_dvd_mul_left p hb
        exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) this
    rw [sum_add_distrib] at h2
    exact (dvd_add_left h1).1 h2
  have hc1 : (p : ℤ_[p]) ^ (2 + α + γ) ∣ c := by
    have e : c = (p : ℤ_[p]) ^ 2 * (((b + d : ℕ) : ℤ_[p]) * (d : ℤ_[p])) := by
      rw [hc, hx]; push_cast; ring
    rw [e, add_assoc, pow_add, pow_add]
    refine mul_dvd_mul_left _ (mul_dvd_mul ?_ ?_)
    · exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) ha
    · exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hd
  have hmain : (p : ℤ_[p]) ^ (3 + α + β + γ) ∣ U b x ^ 2 - 1 := by
    have h1 := prod_exp (p := p) (range (p * b + 1)) c (fun j => v j * v (p * b - j))
    rw [← hsq] at h1
    have h2 : (p : ℤ_[p]) ^ (3 + α + β + γ) ∣ c ^ 2 := by
      refine dvd_trans (pow_dvd_pow _ (show 3 + α + β + γ ≤ (2 + α + γ) * 2 by omega)) ?_
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hc1 2
    have h3 : (p : ℤ_[p]) ^ (3 + α + β + γ) ∣ c * ∑ j ∈ range (p * b + 1), v j * v (p * b - j) := by
      rw [show 3 + α + β + γ = (2 + α + γ) + (β + 1) by omega, pow_add]
      exact mul_dvd_mul hc1 hsum
    have := dvd_add (h2.trans h1) h3
    rwa [sub_add_cancel] at this
  have hunit : IsUnit (U b x + 1) := by
    have h1 : PadicInt.toZModPow 1 (U b x) = 1 := by
      rw [U, map_prod]
      refine prod_eq_one fun j _ => ?_
      rw [map_add, map_mul, map_one, hx, map_mul, map_natCast]
      have : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by
        have := ZMod.natCast_self (p ^ 1)
        rwa [pow_one] at this ⊢
      rw [this]; ring
    have h2 : (p : ℤ_[p]) ∣ U b x - 1 := by
      have := (dvd_iff_zmod 1 (U b x - 1)).2 (by rw [map_sub, h1, map_one, sub_self])
      rwa [pow_one] at this
    by_contra hn
    have h3 : (p : ℤ_[p]) ∣ U b x + 1 := by
      rw [← PadicInt.norm_lt_one_iff_dvd]
      exact PadicInt.mem_nonunits.1 hn
    have h4 : (p : ℤ_[p]) ∣ ((2 : ℕ) : ℤ_[p]) := by
      have := dvd_sub h3 h2
      rwa [show U b x + 1 - (U b x - 1) = ((2 : ℕ) : ℤ_[p]) by push_cast; ring] at this
    have h5 := isU (p := p) 2 (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
    exact PadicInt.prime_p.not_unit (isUnit_of_dvd_unit h4 h5)
  rw [show U b x ^ 2 - 1 = (U b x - 1) * (U b x + 1) by ring] at hmain
  exact (IsUnit.dvd_mul_right hunit).1 hmain

def P (d n : ℕ) : ℕ := ∏ j ∈ range n, (d + j + 1)

lemma P_choose (d n : ℕ) : P 0 n * (d + n).choose n = P d n := by
  have h : ∀ d, (d + 1).ascFactorial n = P d n := by
    intro d
    rw [Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl fun j _ => by omega
  rw [← h d, ← h 0, zero_add, Nat.one_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]

lemma P_split (d b : ℕ) :
    (P (p * d) (p * b) : ℤ_[p]) * ∏ j ∈ range (p * b), (1 : ℤ_[p])
      = (p : ℤ_[p]) ^ b * P d b *
        ∏ j ∈ range (p * b), (if p ∣ j then 1 else ((p * d + j : ℕ) : ℤ_[p])) := by
  rw [prod_const_one, mul_one]
  induction b with
  | zero => simp [P]
  | succ b ih =>
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hpf.out.one_lt.le
    have e1 : P (p * d) (p * (b + 1))
        = P (p * d) (p * b) * ((∏ t ∈ range (p - 1), (p * d + (p * b + (t + 1)))) * (p * (d + b + 1))) := by
      unfold P
      rw [Nat.mul_succ, prod_range_add]
      congr 1
      conv_lhs => rw [← hp1, prod_range_succ]
      rw [hp1]
      congr 1
      have : p * (d + b + 1) = p * d + p * b + p := by ring
      omega
    have e2 : ∏ j ∈ range (p * (b + 1)), (if p ∣ j then 1 else ((p * d + j : ℕ) : ℤ_[p]))
        = (∏ j ∈ range (p * b), (if p ∣ j then 1 else ((p * d + j : ℕ) : ℤ_[p])))
          * ∏ t ∈ range (p - 1), ((p * d + (p * b + (t + 1)) : ℕ) : ℤ_[p]) := by
      rw [Nat.mul_succ, prod_range_add]
      congr 1
      conv_lhs => arg 1; rw [← hp1]
      rw [prod_range_succ', add_zero, if_pos (dvd_mul_right _ _), mul_one]
      refine prod_congr rfl fun t ht => ?_
      rw [if_neg]
      intro h
      have h' := (Nat.dvd_add_right (dvd_mul_right p b)).1 h
      have := Nat.le_of_dvd (by omega) h'
      simp at ht; omega
    have e3 : P d (b + 1) = P d b * (d + b + 1) := by
      unfold P; rw [prod_range_succ]
    rw [e1, e2, e3]
    rw [Nat.cast_mul, ih]
    push_cast
    ring

lemma factor (d b : ℕ) :
    ((p * d + p * b).choose (p * b) : ℤ_[p]) = ((d + b).choose b : ℤ_[p]) * U (p := p) b ((p : ℤ_[p]) * (d : ℤ_[p])) := by
  set Q := ∏ j ∈ range (p * b), (if p ∣ j then 1 else (j : ℤ_[p])) with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ, prod_ne_zero_iff]
    intro j _
    split_ifs with h
    · exact one_ne_zero
    · exact (isU j h).ne_zero
  have hprod : ∏ j ∈ range (p * b), (if p ∣ j then 1 else ((p * d + j : ℕ) : ℤ_[p]))
      = Q * U (p := p) b ((p : ℤ_[p]) * (d : ℤ_[p])) := by
    rw [hQ, U, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [v_zero j h]; ring
    · push_cast
      linear_combination (-((p : ℤ_[p]) * d)) * v_mul j h
  have h1 := P_split (p := p) d b
  have h0 := P_split (p := p) 0 b
  rw [prod_const_one, mul_one] at h1 h0
  simp only [mul_zero, zero_add] at h0
  rw [← hQ] at h0
  rw [hprod, ← P_choose (p * d) (p * b), ← P_choose d b] at h1
  push_cast at h1
  rw [h0] at h1
  have hP : (P 0 b : ℤ_[p]) ≠ 0 := by
    have : P 0 b ≠ 0 := by
      unfold P; rw [prod_ne_zero_iff]; intros; omega
    exact_mod_cast this
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hpf.out.ne_zero
  have : (p : ℤ_[p]) ^ b * (P 0 b : ℤ_[p]) * Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) hP) hQ0
  apply mul_left_cancel₀ this
  linear_combination h1

lemma jac (hp5 : 5 ≤ p) (b d α β γ : ℕ) (ha : p ^ α ∣ b + d) (hb : p ^ β ∣ b) (hd : p ^ γ ∣ d) :
    ∃ u : ℤ_[p], ((p * (b + d)).choose (p * b) : ℤ_[p]) = ((b + d).choose b : ℤ_[p]) * u ∧
      (p : ℤ_[p]) ^ (3 + α + β + γ) ∣ u - 1 := by
  rcases le_total β γ with h | h
  · refine ⟨U (p := p) b ((p : ℤ_[p]) * (d : ℤ_[p])), ?_, U_jac hp5 b d α β γ ha hb hd h⟩
    rw [add_comm b d, mul_add]
    exact factor (p := p) d b
  · refine ⟨U (p := p) d ((p : ℤ_[p]) * (b : ℤ_[p])), ?_, ?_⟩
    · rw [Nat.choose_symm_add, mul_add, Nat.choose_symm_add]
      exact factor (p := p) b d
    · have := U_jac hp5 d b α γ β (by rwa [add_comm]) hd hb h
      rwa [show 3 + α + γ + β = 3 + α + β + γ by omega] at this

def T (N k : ℕ) : ℕ := N.choose k * (N + k - 1).choose k

def G (N k : ℕ) : ℤ := (-1) ^ k * ((N - 1).choose k : ℤ) * ((N + k).choose k : ℤ)

lemma G_rec (N k : ℕ) (hN : 0 < N) :
    ((k : ℤ) + 1) ^ 2 * G N (k + 1) = (((k : ℤ) + 1) ^ 2 - (N : ℤ) ^ 2) * G N k := by
  have h1 : ((N - 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
      = ((N - 1).choose k : ℤ) * ((N : ℤ) - 1 - k) := by
    by_cases h : k ≤ N - 1
    · have := Nat.choose_succ_right_eq (N - 1) k
      have := congrArg (Nat.cast : ℕ → ℤ) this
      push_cast [Nat.cast_sub h, Nat.cast_sub (show 1 ≤ N by omega)] at this
      linear_combination this
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h2 : ((N + (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
      = ((N : ℤ) + k + 1) * ((N + k).choose k : ℤ) := by
    have := Nat.add_one_mul_choose_eq (N + k) k
    have := congrArg (Nat.cast : ℕ → ℤ) this
    push_cast at this
    rw [← add_assoc]
    linear_combination -this
  unfold G
  rw [pow_succ]
  linear_combination
    (-(-1) ^ k * ((N + (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) * h1
    - ((-1) ^ k * ((N - 1).choose k : ℤ) * ((N : ℤ) - 1 - k)) * h2

lemma G_red (M K : ℕ) (hM : 0 < M) :
    (G (p * M) K : ℤ_[p]) = (G M (K / p) : ℤ_[p]) *
      ∏ j ∈ range (K + 1), (1 + (-((p * M : ℕ) : ℤ_[p]) ^ 2) * v j ^ 2) := by
  have hpM : 0 < p * M := Nat.mul_pos hpf.out.pos hM
  induction K with
  | zero =>
    rw [prod_range_one, v_zero 0 (dvd_zero _)]
    simp [G]
  | succ K ih =>
    rw [prod_range_succ]
    have hr := congrArg (Int.cast : ℤ → ℤ_[p]) (G_rec (p * M) K hpM)
    push_cast at hr
    have hK : ((K : ℤ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
    apply mul_left_cancel₀ (pow_ne_zero 2 hK)
    rw [hr, ih]
    by_cases h : p ∣ K + 1
    · have hq : (K + 1) / p = K / p + 1 := by rw [Nat.succ_div, if_pos h]
      have hk : K + 1 = p * (K / p + 1) := by rw [← hq, Nat.mul_div_cancel' h]
      have hk' : (K : ℤ_[p]) + 1 = (p : ℤ_[p]) * (((K / p : ℕ) : ℤ_[p]) + 1) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) hk
      generalize K / p = Q at hk' hq ⊢
      have hr2 := congrArg (Int.cast : ℤ → ℤ_[p]) (G_rec M Q hM)
      push_cast at hr2
      rw [hq, v_zero _ h, hk']
      push_cast
      linear_combination (-(p : ℤ_[p]) ^ 2 *
        ∏ j ∈ range (K + 1), (1 + -((p : ℤ_[p]) * M) ^ 2 * (v j : ℤ_[p]) ^ 2)) * hr2
    · have hq : (K + 1) / p = K / p := by rw [Nat.succ_div, if_neg h, add_zero]
      have e := v_mul _ h
      push_cast at e
      rw [hq]
      push_cast
      linear_combination ((G M (K / p) : ℤ_[p]) *
        (∏ j ∈ range (K + 1), (1 + -((p : ℤ_[p]) * M) ^ 2 * (v j : ℤ_[p]) ^ 2)) * ((p : ℤ_[p]) * M) ^ 2
          * (((K : ℤ_[p]) + 1) * v (K + 1) + 1)) * e

lemma G_cong (M K m : ℕ) (hM : 0 < M) (h : p ^ m ∣ p * M) :
    (p : ℤ_[p]) ^ (2 * m) ∣ (G (p * M) K : ℤ_[p]) - (G M (K / p) : ℤ_[p]) := by
  rw [G_red M K hM]
  set c : ℤ_[p] := -((p * M : ℕ) : ℤ_[p]) ^ 2 with hc
  have h1 : (p : ℤ_[p]) ^ (2 * m) ∣ c := by
    rw [hc, dvd_neg, mul_comm 2, pow_mul]
    refine pow_dvd_pow_of_dvd ?_ 2
    exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) h
  have h2 : c ∣ ∏ j ∈ range (K + 1), (1 + c * v j ^ 2) - 1 := by
    have := (dvd_pow_self c two_ne_zero).trans
      (prod_exp (p := p) (range (K + 1)) c (fun j => v j ^ 2))
    have := dvd_add this (dvd_mul_right c (∑ j ∈ range (K + 1), (v j : ℤ_[p]) ^ 2))
    rwa [sub_add_cancel] at this
  rw [show ∀ a b : ℤ_[p], a * b - a = a * (b - 1) from fun a b => by ring]
  exact Dvd.dvd.mul_left (h1.trans h2) _

noncomputable def w (k : ℕ) : ℤ_[p] := (-1) ^ k * v k ^ 2

lemma const_sum (hp2 : Odd p) (L i : ℕ) (hi : 0 < i) (H : ℕ → ℤ_[p]) (e : ℕ)
    (hH : ∀ c, (p : ℤ_[p]) ^ e ∣ H c) :
    (p : ℤ_[p]) ^ (e + i) ∣ ∑ k ∈ range (L * p ^ i), w k * H (k / p ^ i) := by
  rw [blocks]
  refine dvd_sum fun c _ => ?_
  have : ∑ t ∈ range (p ^ i), w (c * p ^ i + t) * H ((c * p ^ i + t) / p ^ i)
      = H c * ∑ t ∈ range (p ^ i), (w (c * p ^ i + t) : ℤ_[p]) := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have : (c * p ^ i + t) / p ^ i = c := by
      rw [add_comm, Nat.add_mul_div_right _ _ (pow_pos hpf.out.pos _),
        Nat.div_eq_of_lt (by simpa using ht), zero_add]
    rw [this, mul_comm]
  rw [this, pow_add]
  exact mul_dvd_mul (hH c) (alt_block hp2 i c hi)

lemma S_dvd (hp2 : Odd p) (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (p : ℤ_[p]) ^ r ∣ ∑ k ∈ range (n * p ^ r), w k * (G (n * p ^ (r - 1)) (k / p) : ℤ_[p]) := by
  set h : ℕ → ℕ → ℤ_[p] := fun i k => (G (n * p ^ (r - i)) (k / p ^ i) : ℤ_[p]) with hh
  have key : ∀ j, j + 1 ≤ r → (p : ℤ_[p]) ^ r ∣
      ∑ k ∈ range (n * p ^ r), w k * (h 1 k - h (j + 1) k) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : (p : ℤ_[p]) ^ r ∣
          ∑ k ∈ range (n * p ^ r), w k * (h (j + 1) k - h (j + 2) k) := by
        have hN : n * p ^ r = (n * p ^ (r - (j + 1))) * p ^ (j + 1) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        set M := n * p ^ (r - (j + 2)) with hM
        have hM0 : 0 < M := Nat.mul_pos hn (pow_pos hpf.out.pos _)
        have hpM : p * M = n * p ^ (r - (j + 1)) := by
          rw [hM, show r - (j + 1) = (r - (j + 2)) + 1 by omega, pow_succ]; ring
        have e : ∀ k, h (j + 1) k - h (j + 2) k
            = (fun c => (G (p * M) c : ℤ_[p]) - (G M (c / p) : ℤ_[p])) (k / p ^ (j + 1)) := by
          intro k
          simp only [hh]
          rw [Nat.div_div_eq_div_mul, ← pow_succ, hpM]
        simp_rw [e]
        rw [hN]
        refine dvd_trans (pow_dvd_pow _ (show r ≤ 2 * (r - (j + 1)) + (j + 1) by omega))
          (const_sum hp2 (n * p ^ (r - (j + 1))) (j + 1) (by omega)
            (fun c => (G (p * M) c : ℤ_[p]) - (G M (c / p) : ℤ_[p])) (2 * (r - (j + 1))) fun c => ?_)
        refine G_cong M c (r - (j + 1)) hM0 ?_
        rw [hpM]; exact dvd_mul_left _ _
      have := dvd_add h1 h2
      rw [← sum_add_distrib] at this
      convert this using 2 with k
      ring
  have h1 := key (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at h1
  have h2 : (p : ℤ_[p]) ^ r ∣ ∑ k ∈ range (n * p ^ r), w k * h r k := by
    have := const_sum (p := p) hp2 n r hr (fun c => (G (n * p ^ (r - r)) c : ℤ_[p])) 0
      (fun c => by simp)
    rwa [zero_add] at this
  have := dvd_add h1 h2
  rw [← sum_add_distrib] at this
  have e : ∀ k, w k * (h 1 k - h r k) + w k * h r k
      = w k * (G (n * p ^ (r - 1)) (k / p) : ℤ_[p]) := by
    intro k; simp only [hh, pow_one]; ring
  simp_rw [e] at this
  exact this

lemma mult_term (hp5 : 5 ≤ p) (n r m : ℕ) (hn : 0 < n) (hr : 0 < r) (hm : m ≤ n * p ^ (r - 1)) :
    (p : ℤ_[p]) ^ (3 * r) ∣
      (T (p * (n * p ^ (r - 1))) (p * m) : ℤ_[p]) - (T (n * p ^ (r - 1)) m : ℤ_[p]) := by
  set M := n * p ^ (r - 1) with hM
  have hM0 : 0 < M := Nat.mul_pos hn (pow_pos hpf.out.pos _)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [T]
  obtain ⟨s, m', hm', hms⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' p hpf.out.ne_one
  have hsm : p ^ s ∣ m := ⟨m', hms⟩
  have hrM : p ^ (r - 1) ∣ M := dvd_mul_left _ _
  set t := min s (r - 1) with ht
  have htm : p ^ t ∣ m := (pow_dvd_pow _ (min_le_left _ _)).trans hsm
  have htM : p ^ t ∣ M := (pow_dvd_pow _ (min_le_right _ _)).trans hrM
  have htd : p ^ t ∣ M - m := Nat.dvd_sub htM htm
  have hts : p ^ t ∣ M + m := dvd_add htM htm
  have hmd : m + (M - m) = M := by omega
  have J1 : ∃ u : ℤ_[p], ((p * M).choose (p * m) : ℤ_[p]) = (M.choose m : ℤ_[p]) * u ∧
      (p : ℤ_[p]) ^ (3 + (r - 1) + t + t) ∣ u - 1 := by
    have := jac hp5 m (M - m) (r - 1) t t (by rwa [hmd]) htm htd
    rwa [hmd] at this
  have J2 : ∃ u : ℤ_[p], ((p * (M + m)).choose (p * m) : ℤ_[p]) = ((M + m).choose m : ℤ_[p]) * u ∧
      (p : ℤ_[p]) ^ (3 + (r - 1) + t + t) ∣ u - 1 := by
    have := jac hp5 m M t t (r - 1) (by rwa [add_comm]) htm hrM
    rw [add_comm m M] at this
    rwa [show 3 + t + t + (r - 1) = 3 + (r - 1) + t + t by omega] at this
  obtain ⟨u1, e1, d1⟩ := J1
  obtain ⟨u2, e2, d2⟩ := J2
  have key : ∀ A B : ℕ, 0 < A → (A + B) * (A + B - 1).choose B = A * (A + B).choose B := by
    intro A B hA
    have := Nat.choose_mul_succ_eq (A + B - 1) B
    rw [show A + B - 1 + 1 = A + B by omega, show A + B - B = A by omega] at this
    rw [mul_comm, this, mul_comm]
  have k1 := key (p * M) (p * m) (Nat.mul_pos hpf.out.pos hM0)
  rw [← mul_add, mul_assoc, mul_assoc] at k1
  have k1' := Nat.eq_of_mul_eq_mul_left hpf.out.pos k1
  have k2 := key M m hM0
  have c1 := congrArg (Nat.cast : ℕ → ℤ_[p]) k1'
  have c2 := congrArg (Nat.cast : ℕ → ℤ_[p]) k2
  rw [Nat.cast_mul, Nat.cast_mul] at c1 c2
  have hT : (T (p * M) (p * m) : ℤ_[p]) = (T M m : ℤ_[p]) * (u1 * u2) := by
    have h0 : ((M + m : ℕ) : ℤ_[p]) ≠ 0 := by
      have : M + m ≠ 0 := by omega
      exact_mod_cast this
    apply mul_left_cancel₀ h0
    unfold T
    rw [show p * M + p * m - 1 = p * (M + m) - 1 by rw [mul_add], Nat.cast_mul, Nat.cast_mul]
    linear_combination ((p * M).choose (p * m) : ℤ_[p]) * c1
      + (M : ℤ_[p]) * ((p * (M + m)).choose (p * m) : ℤ_[p]) * e1
      + (M : ℤ_[p]) * (M.choose m : ℤ_[p]) * u1 * e2
      - (M.choose m : ℤ_[p]) * u1 * u2 * c2
  have hu : (p : ℤ_[p]) ^ (3 + (r - 1) + t + t) ∣ u1 * u2 - 1 := by
    have := dvd_add (d1.mul_right u2) d2
    rwa [show (u1 - 1) * u2 + (u2 - 1) = u1 * u2 - 1 by ring] at this
  have hTd : p ^ ((r - 1 - t) + (r - 1 - t)) ∣ T M m := by
    rcases le_or_gt (r - 1) s with h | h
    · rw [show r - 1 - t = 0 by omega]; simp
    · have hts' : t = s := by omega
      have hm'0 : Nat.Coprime (p ^ (r - 1 - t)) m' :=
        Nat.Coprime.pow_left _ ((hpf.out.coprime_iff_not_dvd).2 hm')
      have aux : ∀ X Y : ℕ, m * X = M * Y → p ^ (r - 1 - t) ∣ X := by
        intro X Y h
        have h1 : p ^ s * p ^ (r - 1 - t) ∣ p ^ s * (m' * X) := by
          rw [← pow_add, ← mul_assoc, ← hms, h, show s + (r - 1 - t) = r - 1 by omega]
          exact hrM.mul_right _
        exact hm'0.dvd_of_dvd_mul_left
          (Nat.dvd_of_mul_dvd_mul_left (pow_pos hpf.out.pos _) h1)
      obtain ⟨M1, hM1⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      obtain ⟨m1, hm1⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_add]
      refine mul_dvd_mul (aux _ (M1.choose m1) ?_) (aux _ ((M + m1).choose m1) ?_)
      · rw [hM1, hm1, mul_comm, ← Nat.add_one_mul_choose_eq]
      · have := Nat.choose_succ_right_eq (M + m1) m1
        rw [show M + m1 - m1 = M by omega] at this
        rw [show M + m - 1 = M + m1 by omega, hm1, mul_comm, this, mul_comm]
  rw [hT, show (T M m : ℤ_[p]) * (u1 * u2) - (T M m : ℤ_[p])
    = (T M m : ℤ_[p]) * (u1 * u2 - 1) by ring]
  refine dvd_trans (pow_dvd_pow _ (show 3 * r ≤ ((r - 1 - t) + (r - 1 - t))
    + (3 + (r - 1) + t + t) by omega)) ?_
  rw [pow_add]
  refine mul_dvd_mul ?_ hu
  exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hTd

lemma a_eq (N : ℕ) (hN : 0 < N) : OeisA241023.a N = 2 * ∑ j ∈ range (N + 1), (T N j : ℤ) := by
  have h1 : ∀ k ∈ range (N + 1),
      (-1) ^ (N - k) * 2 ^ k * ((2 * k).choose k : ℤ) * ((N + k - 1).choose (N - k) : ℤ)
      = 2 * ∑ j ∈ range (N + 1), (-1) ^ (N - k) * ((N.choose k * k.choose j : ℕ) : ℤ)
          * ((N + k - 1).choose N : ℤ) := by
    intro k hk
    have hk' : k ≤ N := by simp at hk; omega
    have hid : (2 * k).choose k * (N + k - 1).choose (N - k)
        = 2 * (N.choose k * (N + k - 1).choose N) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.choose_eq_zero_of_lt (show N + 0 - 1 < N - 0 by omega),
          Nat.choose_eq_zero_of_lt (show N + 0 - 1 < N by omega)]; simp
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have c1 : (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1).choose j := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ',
          ← Nat.choose_symm_of_eq_add (show 2 * j + 1 = j + (j + 1) by ring)]
        ring
      have c2 : (N + j).choose N = (N + j).choose j := (Nat.choose_symm_add).trans rfl
      have c3 : (N + j).choose (N - (j + 1)) = (N + j).choose (2 * j + 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have c4 := Nat.choose_mul (n := N + j) (k := 2 * j + 1) (s := j) (by omega)
      rw [show N + j - j = N by omega, show 2 * j + 1 - j = j + 1 by omega] at c4
      rw [show N + (j + 1) - 1 = N + j by omega, c1, c2, c3]
      linear_combination 2 * c4
    have hid' := congrArg (Nat.cast : ℕ → ℤ) hid
    push_cast at hid'
    have h2k : (2 : ℤ) ^ k = ∑ j ∈ range (N + 1), (k.choose j : ℤ) := by
      have : ∑ j ∈ range (k + 1), k.choose j = ∑ j ∈ range (N + 1), k.choose j := by
        refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
        exact Nat.choose_eq_zero_of_lt (by simp at hj; omega)
      rw [Nat.sum_range_choose] at this
      exact_mod_cast this
    have : ∑ j ∈ range (N + 1), (-1) ^ (N - k) * ((N.choose k * k.choose j : ℕ) : ℤ)
          * ((N + k - 1).choose N : ℤ)
        = (-1) ^ (N - k) * (N.choose k : ℤ) * ((N + k - 1).choose N : ℤ) * 2 ^ k := by
      rw [h2k, mul_sum]
      exact sum_congr rfl fun j _ => by push_cast; ring
    rw [this]
    linear_combination ((-1) ^ (N - k) * 2 ^ k : ℤ) * hid'
  unfold OeisA241023.a
  rw [sum_congr rfl h1, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := by simp at hj; omega
  rw [show N + 1 = j + (N - j + 1) by omega, sum_range_add]
  have z : ∑ k ∈ range j, (-1) ^ (N - k) * ((N.choose k * k.choose j : ℕ) : ℤ)
          * ((N + k - 1).choose N : ℤ) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [Nat.choose_eq_zero_of_lt (show k < j by simpa using hk)]; simp
  rw [z, zero_add]
  have fd := congrFun (fwdDiff_iter_choose j (N - j)) (N + j - 1)
  rw [show N - j + j = N by omega, fwdDiff_iter_eq_sum_shift] at fd
  have : ∀ i ∈ range (N - j + 1),
      (-1) ^ (N - (j + i)) * ((N.choose (j + i) * (j + i).choose j : ℕ) : ℤ)
          * ((N + (j + i) - 1).choose N : ℤ)
      = (N.choose j : ℤ) * (((-1) ^ (N - j - i) * ((N - j).choose i : ℤ)) •
          (((N + j - 1 + i • 1).choose N : ℕ) : ℤ)) := by
    intro i hi
    have hi' : i ≤ N - j := by simp at hi; omega
    have c := Nat.choose_mul (n := N) (k := j + i) (s := j) (by omega)
    rw [show j + i - j = i by omega] at c
    rw [c, show N - (j + i) = N - j - i by omega, smul_eq_mul, smul_eq_mul, mul_one,
      show N + (j + i) - 1 = N + j - 1 + i by omega]
    push_cast
    ring
  rw [sum_congr rfl this, ← mul_sum, fd]
  unfold T
  rw [show N + j - 1 = N + j - 1 from rfl]
  push_cast
  rfl

lemma main (hp5 : 5 ≤ p) (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (p : ℤ_[p]) ^ (3 * r) ∣
      ∑ k ∈ range (p * (n * p ^ (r - 1)) + 1), (T (p * (n * p ^ (r - 1))) k : ℤ_[p])
      - ∑ k ∈ range (n * p ^ (r - 1) + 1), (T (n * p ^ (r - 1)) k : ℤ_[p]) := by
  set M := n * p ^ (r - 1) with hM
  have hM0 : 0 < M := Nat.mul_pos hn (pow_pos hpf.out.pos _)
  have hp0 := hpf.out.pos
  have hodd : Odd p := hpf.out.odd_of_ne_two (by omega)
  have hpM : p * M = n * p ^ r := by
    rw [hM, show p ^ r = p ^ (r - 1) * p by rw [← pow_succ]; congr 1; omega]; ring
  have split : ∑ k ∈ range (p * M + 1), (T (p * M) k : ℤ_[p])
      = ∑ k ∈ range (p * M + 1), (if p ∣ k then 0 else (T (p * M) k : ℤ_[p]))
        + ∑ m ∈ range (M + 1), (T (p * M) (p * m) : ℤ_[p]) := by
    have : ∑ m ∈ range (M + 1), (T (p * M) (p * m) : ℤ_[p])
        = ∑ k ∈ range (p * M + 1), (if p ∣ k then (T (p * M) k : ℤ_[p]) else 0) := by
      rw [← sum_filter]
      refine sum_bij (fun m _ => p * m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        simp only [mem_filter, mem_range] at hm ⊢
        exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left p (by omega)), dvd_mul_right _ _⟩
      · intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hp0 h
      · intro k hk
        simp only [mem_filter, mem_range] at hk
        obtain ⟨hk1, m, rfl⟩ := hk
        refine ⟨m, ?_, rfl⟩
        have : m ≤ M := Nat.le_of_mul_le_mul_left (by omega) hp0
        simp; omega
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [split, add_sub_assoc, ← sum_sub_distrib]
  refine dvd_add ?_ (dvd_sum fun m hm => mult_term hp5 n r m hn hr (by
    rw [← hM]; simp at hm; omega))
  set N := p * M with hN
  have hprN : p ^ r ∣ N := by rw [hpM]; exact dvd_mul_left _ _
  have term : ∀ k, (if p ∣ k then 0 else (T N k : ℤ_[p]))
      = -(N : ℤ_[p]) ^ 2 * (w k * (G N (k - 1) : ℤ_[p])) := by
    intro k
    split_ifs with h
    · simp [w, v_zero k h]
    have hk0 : k ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hN0 : 0 < N := Nat.mul_pos hp0 hM0
    have a1 : (j + 1) * N.choose (j + 1) = N * (N - 1).choose j := by
      have := Nat.add_one_mul_choose_eq (N - 1) j
      rw [show N - 1 + 1 = N by omega] at this
      rw [this, mul_comm]
    have a2 : (j + 1) * (N + j).choose (j + 1) = N * (N + j).choose j := by
      have := Nat.choose_succ_right_eq (N + j) j
      rw [show N + j - j = N by omega] at this
      rw [mul_comm, this, mul_comm]
    have b1 := congrArg (Nat.cast : ℕ → ℤ_[p]) a1
    have b2 := congrArg (Nat.cast : ℕ → ℤ_[p]) a2
    rw [Nat.cast_mul, Nat.cast_mul] at b1 b2
    have e := v_mul _ h
    have key : ((j + 1 : ℕ) : ℤ_[p]) ^ 2 * (T N (j + 1) : ℤ_[p])
        = (N : ℤ_[p]) ^ 2 * (((N - 1).choose j : ℤ_[p]) * ((N + j).choose j : ℤ_[p])) := by
      unfold T
      rw [show N + (j + 1) - 1 = N + j by omega, Nat.cast_mul]
      linear_combination (((j + 1 : ℕ) : ℤ_[p]) * ((N + j).choose (j + 1) : ℤ_[p])) * b1
        + ((N : ℤ_[p]) * ((N - 1).choose j : ℤ_[p])) * b2
    have sign : (-1 : ℤ_[p]) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    rw [Nat.add_sub_cancel]
    unfold w G
    push_cast
    push_cast at key e
    rw [pow_succ]
    linear_combination (v (j + 1) : ℤ_[p]) ^ 2 * key
      - (T N (j + 1) : ℤ_[p]) * (((j : ℤ_[p]) + 1) * v (j + 1) + 1) * e
      - (N : ℤ_[p]) ^ 2 * (v (j + 1) : ℤ_[p]) ^ 2 * ((N - 1).choose j : ℤ_[p])
          * ((N + j).choose j : ℤ_[p]) * sign
  simp_rw [term]
  rw [← mul_sum, show 3 * r = 2 * r + r by ring, pow_add]
  refine mul_dvd_mul ?_ ?_
  · rw [dvd_neg, mul_comm 2, pow_mul]
    refine pow_dvd_pow_of_dvd ?_ 2
    exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hprN
  rw [sum_range_succ, show (w N : ℤ_[p]) = 0 by simp [w, v_zero N (dvd_mul_right _ _)],
    zero_mul, add_zero]
  have h1 := S_dvd (p := p) hodd n r hn hr
  rw [← hpM, ← hM] at h1
  have h2 : (p : ℤ_[p]) ^ r ∣ ∑ k ∈ range N,
      w k * ((G N (k - 1) : ℤ_[p]) - (G M (k / p) : ℤ_[p])) := by
    refine dvd_sum fun k _ => ?_
    by_cases h : p ∣ k
    · simp [w, v_zero k h]
    have hk0 : k ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
    have hq : (k - 1) / p = k / p := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_div, if_neg h, add_zero]
    refine Dvd.dvd.mul_left ?_ _
    rw [← hq]
    exact (pow_dvd_pow _ (show r ≤ 2 * r by omega)).trans (G_cong M (k - 1) r hM0 hprN)
  have := dvd_add h2 h1
  rw [← sum_add_distrib] at this
  convert this using 2 with k
  ring

end Sol

public theorem solution : type_of% @_root_.OeisA241023.supercongruence := by
  intro p hp hp3 n r hn hr
  have : Fact p.Prime := ⟨hp⟩
  have hpM : p * (n * p ^ (r - 1)) = n * p ^ r := by
    rw [show p ^ r = p ^ (r - 1) * p by rw [← pow_succ]; congr 1; omega]; ring
  have h1 := Sol.main (p := p) hp3 n r hn hr
  rw [hpM] at h1
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  rw [Sol.a_eq _ (Nat.mul_pos hn (pow_pos hp.pos _)),
    Sol.a_eq _ (Nat.mul_pos hn (pow_pos hp.pos _)), ← mul_sub]
  refine Dvd.dvd.mul_left ?_ _
  apply PadicInt.norm_int_le_pow_iff_dvd.1
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  push_cast
  exact h1
