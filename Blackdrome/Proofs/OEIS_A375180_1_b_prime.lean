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
public import Blackdrome.Statements.OEIS_A375180_1
import Blackdrome.Statements.OEIS_A375180_1

open Finset

lemma bd_sum_zmod (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (h0 : f 0 = 0) :
    ∑ k ∈ range (p - 1), f ((k : ZMod p) + 1) = ∑ x : ZMod p, f x := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  have h1 : ∑ x : ZMod (q+1), f x = ∑ k ∈ range (q+1), f (k : ZMod (q+1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => f (k : ZMod (q+1))) (q+1)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    exact (ZMod.natCast_zmod_val x).symm
  rw [h1, sum_range_succ']
  simp [h0]

lemma bd_power (p e : ℕ) [Fact p.Prime] (he : 0 < e) (he' : e < p - 1) :
    ∑ k ∈ range (p - 1), (((k : ZMod p) + 1)⁻¹) ^ e = 0 := by
  rw [bd_sum_zmod p (fun x => (x⁻¹) ^ e) (by simp [he.ne'])]
  have h1 : ∑ x : ZMod p, (x⁻¹) ^ e = ∑ x : ZMod p, x ^ e :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun x : ZMod p => x⁻¹) inv_inv) (fun x => x ^ e)
  rw [h1]
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) e (by rwa [ZMod.card])

lemma bd_sq {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : R) * hx

public theorem solution : type_of% @_root_.OeisA375180.b_prime := by
  intro m p hm hp h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * m + 1 := ⟨_, rfl⟩
  have hnodd : Odd n := ⟨m, hn⟩
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hN : 2 * m + 3 = n + 2 := by omega
  refine Int.ModEq.symm ?_
  rw [Int.modEq_iff_dvd, hN]

  have hb : OeisA375180.b m p - 1 =
      ∑ k ∈ range (p - 1), (-1 : ℤ) ^ (p + (k+1) + 1) * ((3 * p).choose (k+1) : ℤ) ^ n := by
    unfold OeisA375180.b
    rw [← hn]
    have : range p = range ((p - 1) + 1) := by congr 1; omega
    rw [this, sum_range_succ']
    have h1 : (-1 : ℤ) ^ (p + 0 + 1) = 1 := by
      apply Even.neg_one_pow
      simpa using hpodd.add_one
    rw [h1]
    simp
  rw [hb]
  set F : ℕ := (p - 1).factorial with hF
  set T : ℤ := ∑ k ∈ range (p - 1), (-1 : ℤ) ^ (p + (k+1) + 1) *
      ((3 * p - 1).choose k : ℤ) ^ n * ((F / (k+1) : ℕ) : ℤ) ^ n with hT
  have hdiv : ∀ k ∈ range (p - 1), (k+1) * (F / (k+1)) = F := by
    intro k hk
    rw [mem_range] at hk
    exact Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))
  have key : (F : ℤ) ^ n *
      (∑ k ∈ range (p - 1), (-1 : ℤ) ^ (p + (k+1) + 1) * ((3 * p).choose (k+1) : ℤ) ^ n)
      = (3 * (p:ℤ)) ^ n * T := by
    rw [hT, mul_sum, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have hc : (3 * p).choose (k+1) * (k+1) = (3 * p) * (3 * p - 1).choose k := by
      have := Nat.add_one_mul_choose_eq (3 * p - 1) k
      have e : 3 * p - 1 + 1 = 3 * p := by have := hp.pos; omega
      rw [e] at this
      exact this.symm
    have hc' : (3 * p).choose (k+1) * F = (3 * p) * (3 * p - 1).choose k * (F / (k+1)) := by
      rw [← hc, mul_assoc, hdiv k hk]
    have hc'' : ((3 * p).choose (k+1) : ℤ) * (F:ℤ)
        = (3 * (p:ℤ)) * ((3 * p - 1).choose k : ℤ) * ((F / (k+1) : ℕ) : ℤ) := by
      exact_mod_cast hc'
    have := congrArg (· ^ n) hc''
    simp only [mul_pow] at this
    linear_combination (-1 : ℤ) ^ (p + (k+1) + 1) * this

  have hT2 : ((p:ℤ))^2 ∣ T := by
    have : ((T : ℤ) : ZMod (p^2)) = 0 := by
      set u : ℕ → ZMod (p^2) := fun k => ((k+1 : ℕ) : ZMod (p^2))⁻¹ with hu
      have hunit : ∀ k < p - 1, ((k+1 : ℕ) : ZMod (p^2)) * u k = 1 := by
        intro k hk
        apply ZMod.coe_mul_inv_eq_one
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hp2 : (p : ZMod (p^2))^2 = 0 := by
        have := ZMod.natCast_self (p^2)
        push_cast at this
        exact this
      set φ : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) with hφ
      have hφu : ∀ k < p - 1, φ (u k) = ((k : ZMod p) + 1)⁻¹ := by
        intro k hk
        have := congrArg φ (hunit k hk)
        rw [map_mul, map_natCast, map_one] at this
        push_cast at this
        exact (inv_eq_of_mul_eq_one_right this).symm
      have hlift : ∀ x : ZMod (p^2), φ x = 0 → (p : ZMod (p^2)) * x = 0 := by
        intro x hx
        have hx' : x = (x.val : ZMod (p^2)) := (ZMod.natCast_zmod_val x).symm
        rw [hx', map_natCast, ZMod.natCast_eq_zero_iff] at hx
        obtain ⟨c, hc⟩ := hx
        rw [hx', hc]
        push_cast
        linear_combination (c : ZMod (p^2)) * hp2

      have hA : ∑ k ∈ range (p - 1), u k ^ n = 0 := by
        have hpow : (p : ZMod (p^2)) * ∑ k ∈ range (p - 1), u k ^ (n+1) = 0 := by
          apply hlift
          rw [map_sum]
          rw [← bd_power p (n+1) (by omega) (by omega)]
          refine sum_congr rfl (fun k hk => ?_)
          rw [map_pow, hφu k (mem_range.1 hk)]
        have hrefl : ∀ k ∈ range (p - 1), u (p - 1 - 1 - k) ^ n
            = - u k ^ n - n * ((p : ZMod (p^2)) * u k ^ (n+1)) := by
          intro k hk
          rw [mem_range] at hk
          have h1 := hunit k hk
          have h2 := hunit (p - 1 - 1 - k) (by omega)
          have e : p - 1 - 1 - k + 1 = p - (k+1) := by omega
          rw [e, Nat.cast_sub (by omega : k+1 ≤ p)] at h2
          have h3 : ((p : ZMod (p^2)) - ((k+1 : ℕ) : ZMod (p^2))) *
              (- u k * (1 + p * u k)) = 1 := by
            linear_combination (1 + (p : ZMod (p^2)) * u k) * h1 - (u k)^2 * hp2
          have h4 : u (p - 1 - 1 - k) = - u k * (1 + p * u k) := by
            linear_combination (- u (p - 1 - 1 - k)) * h3 + (- u k * (1 + p * u k)) * h2
          rw [h4, mul_pow, hnodd.neg_pow, bd_sq _ (by rw [mul_pow, hp2, zero_mul])]
          ring
        have hS : ∑ k ∈ range (p - 1), u k ^ n = - ∑ k ∈ range (p - 1), u k ^ n := by
          conv_lhs => rw [← sum_range_reflect]
          rw [sum_congr rfl hrefl, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum,
            hpow, mul_zero, sub_zero]
        have h2 : ((2 : ℕ) : ZMod (p^2)) * ((2:ℕ) : ZMod (p^2))⁻¹ = 1 := by
          apply ZMod.coe_mul_inv_eq_one
          apply Nat.Coprime.pow_right
          exact Nat.coprime_two_left.2 hpodd
        push_cast at h2
        linear_combination ((2 : ZMod (p^2))⁻¹) * hS - (∑ k ∈ range (p - 1), u k ^ n) * h2

      have hB : (p : ZMod (p^2)) * ∑ k ∈ range (p - 1), (∑ j ∈ range k, u j) * u k ^ n = 0 := by
        apply hlift
        set w : ℕ → ZMod p := fun k => ((k : ZMod p) + 1)⁻¹ with hw
        have : φ (∑ k ∈ range (p - 1), (∑ j ∈ range k, u j) * u k ^ n)
            = ∑ k ∈ range (p - 1), (∑ j ∈ range k, w j) * w k ^ n := by
          rw [map_sum]
          refine sum_congr rfl (fun k hk => ?_)
          rw [mem_range] at hk
          rw [map_mul, map_pow, map_sum, hφu k hk]
          congr 1
          refine sum_congr rfl (fun j hj => ?_)
          rw [mem_range] at hj
          exact hφu j (by omega)
        rw [this]
        have hwr : ∀ k < p - 1, w (p - 1 - 1 - k) = - w k := by
          intro k hk
          simp only [hw]
          have e : ((p - 1 - 1 - k : ℕ) : ZMod p) + 1 = -((k : ZMod p) + 1) := by
            have e1 : (p - 1 - 1 - k) + 1 + (k + 1) = p := by omega
            have := congrArg (fun t : ℕ => (t : ZMod p)) e1
            simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
            linear_combination this
          rw [e, inv_neg]
        have hW : ∑ k ∈ range (p - 1), w k = 0 := by
          have := bd_power p 1 (by omega) (by omega)
          simpa [hw] using this
        have hH : ∀ k < p - 1, ∑ j ∈ range (p - 1 - 1 - k), w j = (∑ j ∈ range k, w j) + w k := by
          intro k hk
          have e : p - 1 = (p - 1 - 1 - k) + (k+1) := by omega
          have h1 := sum_range_add w (p - 1 - 1 - k) (k+1)
          rw [← e, hW] at h1
          have h2 : ∑ i ∈ range (k+1), w (p - 1 - 1 - k + i)
              = - ∑ i ∈ range (k+1), w i := by
            rw [← sum_range_reflect, ← sum_neg_distrib]
            refine sum_congr rfl (fun i hi => ?_)
            rw [mem_range] at hi
            have e2 : p - 1 - 1 - k + (k + 1 - 1 - i) = p - 1 - 1 - i := by omega
            rw [e2, hwr i (by omega)]
          rw [h2, sum_range_succ w k] at h1
          linear_combination -h1
        set G := ∑ k ∈ range (p - 1), (∑ j ∈ range k, w j) * w k ^ n with hG
        have hG2 : G = - G := by
          have hpw : ∑ k ∈ range (p - 1), w k ^ (n+1) = 0 :=
            bd_power p (n+1) (by omega) (by omega)
          have : G = ∑ k ∈ range (p - 1),
              (-((∑ j ∈ range k, w j) * w k ^ n) - w k ^ (n+1)) := by
            rw [hG]
            conv_lhs => rw [← sum_range_reflect]
            refine sum_congr rfl (fun k hk => ?_)
            rw [mem_range] at hk
            rw [hH k hk, hwr k hk, hnodd.neg_pow]
            ring
          rw [sum_sub_distrib, sum_neg_distrib, hpw, sub_zero] at this
          exact this
        have h2 : (2 : ZMod p) ≠ 0 := by
          intro h0
          have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h0
          rw [ZMod.natCast_eq_zero_iff] at this
          have := Nat.le_of_dvd (by omega) this
          omega
        have : (2 : ZMod p) * G = 0 := by linear_combination hG2
        exact (mul_eq_zero.1 this).resolve_left h2

      have hC : ∀ k < p, (((3 * p - 1).choose k : ℕ) : ZMod (p^2))
          = (-1)^k * (1 + (-(3 * (p : ZMod (p^2)) * ∑ j ∈ range k, u j))) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro hk
          have ih' := ih (by omega)
          have h1 := hunit k (by omega)
          have hr := Nat.choose_succ_right_eq (3 * p - 1) k
          have := congrArg (fun t : ℕ => (t : ZMod (p^2))) hr
          simp only [Nat.cast_mul] at this
          have e : ((3 * p - 1 - k : ℕ) : ZMod (p^2))
              = 3 * (p : ZMod (p^2)) - ((k+1 : ℕ) : ZMod (p^2)) := by
            have e1 : (3 * p - 1 - k) + (k+1) = 3 * p := by omega
            have := congrArg (fun t : ℕ => (t : ZMod (p^2))) e1
            simp only [Nat.cast_add (3 * p - 1 - k), Nat.cast_mul 3 p, Nat.cast_ofNat] at this
            linear_combination this
          rw [e, ih'] at this
          have h5 : (((3 * p - 1).choose (k+1) : ℕ) : ZMod (p^2))
              = ((-1)^k * (1 + (-(3 * (p : ZMod (p^2)) * ∑ j ∈ range k, u j))))
                * (3 * (p : ZMod (p^2)) - ((k+1 : ℕ) : ZMod (p^2))) * u k := by
            linear_combination (u k) * this
              - (((3 * p - 1).choose (k+1) : ℕ) : ZMod (p^2)) * h1
          rw [h5, sum_range_succ, pow_succ (-1 : ZMod (p^2)) k]
          linear_combination
            (-((-1 : ZMod (p^2))^k * (1 + (-(3 * (p : ZMod (p^2)) * ∑ j ∈ range k, u j))))) * h1
            - (9 * (-1 : ZMod (p^2))^k * (∑ j ∈ range k, u j) * u k) * hp2
      have hterm : ∀ k ∈ range (p - 1),
          (((-1 : ℤ) ^ (p + (k+1) + 1) * ((3 * p - 1).choose k : ℤ) ^ n
              * ((F / (k+1) : ℕ) : ℤ) ^ n : ℤ) : ZMod (p^2))
          = (F : ZMod (p^2))^n * (- u k ^ n
              + 3 * n * ((p : ZMod (p^2)) * ((∑ j ∈ range k, u j) * u k ^ n))) := by
        intro k hk
        have hk' := mem_range.1 hk
        have hFk : ((F / (k+1) : ℕ) : ZMod (p^2)) = (F : ZMod (p^2)) * u k := by
          have := congrArg (fun t : ℕ => (t : ZMod (p^2))) (hdiv k hk)
          simp only [Nat.cast_mul (k+1)] at this
          linear_combination (u k) * this
            - ((F / (k+1) : ℕ) : ZMod (p^2)) * hunit k hk'
        rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_pow,
          Int.cast_natCast, Int.cast_natCast, hFk, hC k (by omega)]
        rw [mul_pow ((-1 : ZMod (p^2))^k), bd_sq _ (by
          linear_combination (9 * (∑ j ∈ range k, u j)^2) * hp2),
          ← pow_mul (-1 : ZMod (p^2)) k n, mul_comm k n, pow_mul (-1 : ZMod (p^2)) n k,
          hnodd.neg_one_pow]
        have hs : (((-1 : ℤ) : ZMod (p^2))) ^ (p + (k+1) + 1) * (-1)^k = -1 := by
          rw [Int.cast_neg, Int.cast_one, ← pow_add]
          apply Odd.neg_one_pow
          obtain ⟨t, ht⟩ := hpodd
          exact ⟨t + k + 1, by omega⟩
        rw [mul_pow (F : ZMod (p^2))]
        linear_combination ((1 + (n:ZMod (p^2)) * -(3 * (p:ZMod (p^2)) * ∑ j ∈ range k, u j))
          * (F : ZMod (p^2))^n * u k ^ n) * hs
      rw [hT, Int.cast_sum, sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_neg_distrib,
        ← mul_sum, ← mul_sum, hA, hB]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this

  have hcop : IsCoprime ((p:ℤ)^(n+2)) ((F:ℤ)^n) := by
    apply IsCoprime.pow
    rw [Nat.isCoprime_iff_coprime, hp.coprime_iff_not_dvd, hF, hp.dvd_factorial]
    have := hp.pos
    omega
  apply hcop.dvd_of_dvd_mul_left
  rw [key, pow_add, mul_pow]
  exact mul_dvd_mul (dvd_mul_left _ _) hT2
