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
import Blackdrome.Statements.OEIS_A375179_1

open Finset

namespace BdrAux

lemma refl_sum {M : Type*} [AddCommMonoid M] (p k : ℕ) (hk : k < p) (f : ℕ → M) :
    ∑ j ∈ Ico 1 (p - k), f j = ∑ j ∈ Ico (k+1) p, f (p - j) := by
  rw [Finset.sum_Ico_reflect f (k+1) (show p ≤ p + 1 by omega)]
  congr 1
  congr 1 <;> omega

lemma refl_all {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : 0 < p) (f : ℕ → M) :
    ∑ j ∈ Ico 1 p, f j = ∑ j ∈ Ico 1 p, f (p - j) := by
  simpa using refl_sum p 0 hp f

lemma power_sum (p e : ℕ) [Fact p.Prime] (he : 0 < e) (he' : e < p - 1) :
    ∑ k ∈ Ico 1 p, (((k : ZMod p))⁻¹) ^ e = 0 := by
  have hp : p.Prime := Fact.out
  have h1 : ∑ k ∈ range p, (((k : ZMod p))⁻¹) ^ e = ∑ x : ZMod p, (x⁻¹) ^ e := by
    refine Finset.sum_nbij' (fun k => (k : ZMod p)) ZMod.val ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro a _; simp [ZMod.val_lt]
    · intro a ha
      exact ZMod.val_cast_of_lt (by simpa using ha)
    · intro a _; simp
    · intro a _; rfl
  have h2 : ∑ x : ZMod p, (x⁻¹) ^ e = ∑ x : ZMod p, x ^ e :=
    Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ e)
  have h3 : ∑ x : ZMod p, x ^ e = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) e (by rwa [ZMod.card])
  rw [h2, h3, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos] at h1
  simpa [zero_pow he.ne'] using h1

lemma double_sum (p m : ℕ) [Fact p.Prime] (h : 2 * m + 5 ≤ p) :
    ∑ k ∈ Ico 1 p, (((k : ZMod p))⁻¹) ^ (2*m+1) * ∑ j ∈ Ico 1 k, ((j : ZMod p))⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  set v : ℕ → ZMod p := fun k => ((k : ZMod p))⁻¹ with hv
  change ∑ k ∈ Ico 1 p, v k ^ (2*m+1) * ∑ j ∈ Ico 1 k, v j = 0
  have hneg : ∀ k ≤ p, v (p - k) = - v k := by
    intro k hk
    simp only [hv]
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub, inv_neg]
  have hW : ∑ k ∈ Ico 1 p, v k ^ (2*m+1) * ∑ j ∈ Ico 1 k, v j
      = ∑ k ∈ Ico 1 p, v k ^ (2*m+1) * ∑ j ∈ Ico (k+1) p, v j := by
    rw [refl_all p hp.pos]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [hneg k (by omega), refl_sum p k hk.2]
    have : ∑ j ∈ Ico (k+1) p, v (p - j) = - ∑ j ∈ Ico (k+1) p, v j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact hneg j (by omega)
    rw [this, Odd.neg_pow ⟨m, rfl⟩, neg_mul_neg]
  have h1 : ∑ k ∈ Ico 1 p, v k = 0 := by
    have := power_sum p 1 one_pos (by omega)
    simpa [hv] using this
  have h2 : ∑ k ∈ Ico 1 p, v k ^ (2*m+2) = 0 :=
    power_sum p (2*m+2) (by omega) (by omega)
  have key : ∑ k ∈ Ico 1 p, v k ^ (2*m+1) * ∑ j ∈ Ico 1 k, v j
      + ∑ k ∈ Ico 1 p, v k ^ (2*m+1) * ∑ j ∈ Ico (k+1) p, v j
      + ∑ k ∈ Ico 1 p, v k ^ (2*m+2) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hs : ∑ j ∈ Ico 1 k, v j + (v k + ∑ j ∈ Ico (k+1) p, v j) = 0 := by
      rw [← Finset.sum_eq_sum_Ico_succ_bot hk.2,
        Finset.sum_Ico_consecutive v hk.1 hk.2.le, h1]
    rw [pow_succ (v k) (2*m+1)]
    linear_combination (v k ^ (2*m+1)) * hs
  rw [← hW, h2, add_zero, ← two_mul] at key
  have two : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd two_pos this
    omega
  exact (mul_eq_zero.mp key).resolve_left two

lemma prod_sq_zero {R : Type*} [CommRing R] (q : R) (hq : q * q = 0) (s : Finset ℕ) (f : ℕ → R) :
    ∏ j ∈ s, (1 - q * f j) = 1 - q * ∑ j ∈ s, f j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (f a * ∑ j ∈ s, f j) * hq

lemma pow_sq_zero {R : Type*} [CommRing R] (q x : R) (hq : q * q = 0) (n : ℕ) :
    (1 - q * x) ^ n = 1 - q * ((n : R) * x) := by
  have := prod_sq_zero q hq (range n) (fun _ => x)
  simpa using this

end BdrAux

open BdrAux

theorem solution : type_of% @_root_.OeisA375179.b_prime_supercongruence := by
  intro m p hm hp h
  haveI : Fact p.Prime := ⟨hp⟩
  set n := 2*m+1 with hn
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)

  set c : ℕ → ℕ := fun k => Nat.choose (2*p) k / p with hc
  have hdiv : ∀ k ∈ Ico 1 p, p * c k = Nat.choose (2*p) k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply Nat.mul_div_cancel'
    have e := Nat.add_one_mul_choose_eq (2*p-1) (k-1)
    rw [show 2*p-1+1 = 2*p by omega, show k-1+1 = k by omega] at e
    have : p ∣ Nat.choose (2*p) k * k := by
      rw [← e]; exact Dvd.dvd.mul_right (dvd_mul_left p 2) _
    rcases (Nat.Prime.dvd_mul hp).mp this with h' | h'
    · exact h'
    · have := Nat.le_of_dvd (by omega) h'; omega
  have hck : ∀ k ∈ Ico 1 p, c k * k = 2 * Nat.choose (2*p-1) (k-1) := by
    intro k hk
    have h1 := hdiv k hk
    rw [Finset.mem_Ico] at hk
    have e := Nat.add_one_mul_choose_eq (2*p-1) (k-1)
    rw [show 2*p-1+1 = 2*p by omega, show k-1+1 = k by omega, ← h1] at e
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc, ← e]; ring

  have main : ((p:ℤ)^2) ∣ ∑ k ∈ Ico 1 p, (-1 : ℤ)^k * (c k : ℤ)^n := by
    have : (((p^2 : ℕ)) : ℤ) ∣ ∑ k ∈ Ico 1 p, (-1 : ℤ)^k * (c k : ℤ)^n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      set u : ℕ → ZMod (p^2) := fun k => ((k : ZMod (p^2)))⁻¹ with hu
      have hunit : ∀ k, 0 < k → k < p → (k : ZMod (p^2)) * u k = 1 := by
        intro k h0 h1
        apply ZMod.coe_mul_inv_eq_one
        apply Nat.Coprime.pow_right
        exact (Nat.coprime_of_lt_prime h0.ne' h1 hp).symm
      have hqq : (p : ZMod (p^2)) * p = 0 := by
        have := ZMod.natCast_self (p^2)
        rw [pow_two] at this ⊢
        exact_mod_cast this
      have hq : (2 * (p : ZMod (p^2))) * (2 * p) = 0 := by
        linear_combination 4 * hqq
      have hchoose : ∀ t, t < p → ((Nat.choose (2*p-1) t : ℕ) : ZMod (p^2))
          = (-1)^t * ∏ j ∈ Ico 1 (t+1), (1 - 2 * (p:ZMod (p^2)) * u j) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          intro ht
          have e := Nat.choose_succ_right_eq (2*p-1) t
          have e' := congrArg (fun x : ℕ => (x : ZMod (p^2))) e
          simp only [Nat.cast_mul] at e'
          rw [Nat.cast_sub (show t ≤ 2*p-1 by omega), Nat.cast_sub (show 1 ≤ 2*p by omega),
            ih (by omega)] at e'
          have hu1 := hunit (t+1) (by omega) ht
          rw [Finset.prod_Ico_succ_top (show 1 ≤ t+1 by omega)]
          set P := ∏ j ∈ Ico 1 (t+1), (1 - 2 * (p:ZMod (p^2)) * u j)
          push_cast at e' hu1 ⊢
          rw [pow_succ (-1 : ZMod (p^2)) t]
          linear_combination (u (t+1)) * e'
            - ((Nat.choose (2*p-1) (t+1) : ℕ) : ZMod (p^2)) * hu1
            - (-1 : ZMod (p^2))^t * P * hu1
      have hterm : ∀ k ∈ Ico 1 p, (-1 : ZMod (p^2))^k * (c k : ZMod (p^2))^n
          = - 2^n * (u k ^ n - 2 * (p:ZMod (p^2)) * ((n:ZMod (p^2)) *
              (u k ^ n * ∑ j ∈ Ico 1 k, u j))) := by
        intro k hk
        have h2 := hck k hk
        rw [Finset.mem_Ico] at hk
        have hu1 := hunit k (by omega) hk.2
        have h3 := congrArg (fun x : ℕ => (x : ZMod (p^2))) h2
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h3
        rw [hchoose (k-1) (by omega), show k-1+1 = k by omega, prod_sq_zero _ hq] at h3
        have h4 : (c k : ZMod (p^2)) = 2 * u k * ((-1)^(k-1) *
            (1 - 2 * (p:ZMod (p^2)) * ∑ j ∈ Ico 1 k, u j)) := by
          linear_combination (u k) * h3 - (c k : ZMod (p^2)) * hu1
        have hsign : (-1 : ZMod (p^2))^k * ((-1)^(k-1))^n = -1 := by
          rw [← pow_mul, ← pow_add]
          apply Odd.neg_one_pow
          refine ⟨(k-1) * m + (k-1), ?_⟩
          have : k + (k-1) * n = 2 * ((k-1) * m + (k-1)) + 1 := by
            rw [hn]
            obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
            simp only [Nat.add_sub_cancel]; ring
          exact this
        rw [h4, mul_pow, mul_pow, mul_pow, pow_sq_zero _ _ hq]
        linear_combination (2^n * u k ^ n *
          (1 - 2 * (p:ZMod (p^2)) * ((n:ZMod (p^2)) * ∑ j ∈ Ico 1 k, u j))) * hsign
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]

      let φ : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      have hφu : ∀ k ∈ Ico 1 p, φ (u k) = ((k : ZMod p))⁻¹ := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have := congrArg φ (hunit k (by omega) hk.2)
        rw [map_mul, map_natCast, map_one] at this
        exact (inv_eq_of_mul_eq_one_right this).symm
      have hker : ∀ x : ZMod (p^2), φ x = 0 → (p : ZMod (p^2)) * x = 0 := by
        intro x hx
        have hx' : x = ((x.val : ℕ) : ZMod (p^2)) := (ZMod.natCast_zmod_val x).symm
        rw [hx', map_natCast, ZMod.natCast_eq_zero_iff] at hx
        obtain ⟨d, hd⟩ := hx
        rw [hx', hd, Nat.cast_mul, ← mul_assoc, hqq, zero_mul]
      have hW : (p : ZMod (p^2)) * ∑ k ∈ Ico 1 p, u k ^ n * ∑ j ∈ Ico 1 k, u j = 0 := by
        apply hker
        rw [map_sum, ← double_sum p m h]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_mul, map_pow, map_sum, hφu k hk]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        apply hφu
        rw [Finset.mem_Ico] at hj hk ⊢
        omega
      have hT : (p : ZMod (p^2)) * ∑ k ∈ Ico 1 p, u k ^ (n+1) = 0 := by
        apply hker
        rw [map_sum, ← power_sum p (n+1) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_pow, hφu k hk]
      have hS : ∑ k ∈ Ico 1 p, u k ^ n = 0 := by
        have hr : ∀ k ∈ Ico 1 p, u (p-k) ^ n
            = - u k ^ n - (n : ZMod (p^2)) * ((p : ZMod (p^2)) * u k ^ (n+1)) := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have a1 := hunit k (by omega) hk.2
          have a2 := hunit (p-k) (by omega) (by omega)
          rw [Nat.cast_sub hk.2.le] at a2
          have a3 : ((p : ZMod (p^2)) - k) * (-(u k * (1 - (p:ZMod (p^2)) * (-u k)))) = 1 := by
            linear_combination (1 + (p:ZMod (p^2)) * u k) * a1 - (u k)^2 * hqq
          have a4 : u (p-k) = -(u k * (1 - (p:ZMod (p^2)) * (-u k))) := by
            linear_combination (-(u (p-k))) * a3
              + (-(u k * (1 - (p:ZMod (p^2)) * (-u k)))) * a2
          rw [a4, Odd.neg_pow ⟨m, hn⟩, mul_pow, pow_sq_zero _ _ hqq]
          ring
        have e := refl_all p hp.pos (fun k => u k ^ n)
        rw [Finset.sum_congr rfl hr, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hT, mul_zero, sub_zero] at e
        have two : IsUnit ((2 : ℕ) : ZMod (p^2)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact (Nat.coprime_two_left.mpr hpodd).pow_right 2
        apply two.mul_right_eq_zero.mp
        push_cast
        linear_combination e
      rw [hS]
      linear_combination (2^n * 2 * (n : ZMod (p^2))) * hW
    simpa using this

  have hb : OeisA375179.b m p = 1 + (p:ℤ)^n * ∑ k ∈ Ico 1 p, (-1 : ℤ)^k * (c k : ℤ)^n := by
    unfold OeisA375179.b
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    congr 1
    · have : Even (p + 0 + 1) := by simpa using hpodd.add_one
      rw [this.neg_one_pow]; simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hs : (-1 : ℤ)^(p+k+1) = (-1)^k := by
        rw [show p+k+1 = k + (p+1) by omega, pow_add, hpodd.add_one.neg_one_pow, mul_one]
      rw [hs, ← hdiv k hk, ← hn]
      push_cast
      ring
  rw [Int.modEq_comm, Int.modEq_iff_dvd, hb, add_sub_cancel_left,
    show 2*m+3 = n + 2 by omega, pow_add]
  exact mul_dvd_mul_left _ main
