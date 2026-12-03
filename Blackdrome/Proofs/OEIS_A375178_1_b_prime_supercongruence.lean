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
import Blackdrome.Statements.OEIS_A375178_1

namespace BdrSol

open Finset

noncomputable def u (p j : ℕ) : ZMod (p ^ 2) := ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹

noncomputable def hh (p j : ℕ) : ZMod (p ^ 2) := ∑ i ∈ range j, u p i

lemma pp (p : ℕ) : ((p : ℕ) : ZMod (p ^ 2)) * p = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

lemma umul {p j : ℕ} (hp : p.Prime) (hj : j + 1 < p) :
    ((j + 1 : ℕ) : ZMod (p ^ 2)) * u p j = 1 := by
  unfold u
  apply ZMod.coe_mul_inv_eq_one
  exact Nat.Coprime.pow_right _ ((Nat.coprime_of_lt_prime (by omega) hj hp).symm)

lemma onepow (p : ℕ) (x : ZMod (p ^ 2)) (N : ℕ) :
    (1 + (p : ZMod (p ^ 2)) * x) ^ N = 1 + (N : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ (1 + (p : ZMod (p ^ 2)) * x) N]; push_cast
    linear_combination (1 + (p : ZMod (p ^ 2)) * x) * ih + ((N : ZMod (p ^ 2)) * x * x) * pp p

lemma urefl {p a b : ℕ} (hp : p.Prime) (hab : a + b + 2 = p) :
    u p a = -(u p b + p * u p b ^ 2) := by
  have ha := umul hp (show a + 1 < p by omega)
  have hb := umul hp (show b + 1 < p by omega)
  have hA : ((a + 1 : ℕ) : ZMod (p ^ 2)) + ((b + 1 : ℕ) : ZMod (p ^ 2)) = p := by
    rw [← Nat.cast_add]; congr 1; omega
  have key : ((a + 1 : ℕ) : ZMod (p ^ 2)) * (-(u p b + p * u p b ^ 2)) = 1 := by
    linear_combination (-(u p b + p * u p b ^ 2)) * hA + (1 + p * u p b) * hb - u p b ^ 2 * pp p
  linear_combination (-(u p b + p * u p b ^ 2)) * ha - u p a * key

lemma upow {p a b n : ℕ} (hp : p.Prime) (hab : a + b + 2 = p) (hn : Odd n) :
    u p a ^ n = -(u p b ^ n + n * p * u p b ^ (n + 1)) := by
  rw [urefl hp hab, hn.neg_pow]
  have : u p b + p * u p b ^ 2 = u p b * (1 + p * u p b) := by ring
  rw [this, mul_pow, onepow]; ring

lemma kill {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  rw [hc, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← mul_assoc, ← pow_two]
  exact dvd_mul_right _ _

lemma sum_zmod {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) :
    ∑ x : ZMod p, g x = ∑ k ∈ range p, g (k : ZMod p) := by
  apply Finset.sum_nbij' (fun x : ZMod p => x.val) (fun k : ℕ => (k : ZMod p))
  · intro x _; simpa using ZMod.val_lt x
  · intro k _; simp
  · intro x _; simp
  · intro k hk; exact ZMod.val_cast_of_lt (by simpa using hk)
  · intro x _; rw [ZMod.natCast_zmod_val]

lemma psum {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : r < p - 1) :
    (p : ZMod (p ^ 2)) * ∑ j ∈ range (p - 1), u p j ^ r = 0 := by
  haveI := Fact.mk hp
  apply kill hp
  rw [map_sum]
  have h1 : ∀ j ∈ range (p - 1), ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (u p j ^ r)
      = (((j + 1 : ℕ) : ZMod p)⁻¹) ^ r := by
    intro j hj
    simp only [mem_range] at hj
    rw [map_pow]; congr 1
    apply eq_inv_of_mul_eq_one_right
    have := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) (umul hp (show j + 1 < p by omega))
    rwa [map_mul, map_natCast, map_one] at this
  rw [sum_congr rfl h1]
  have h2 : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ r = ∑ j ∈ range (p - 1), (((j + 1 : ℕ) : ZMod p)⁻¹) ^ r := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [sum_range_succ']; simp [zero_pow hr0.ne']
  rw [← h2, ← sum_zmod (fun x => x⁻¹ ^ r)]
  rw [show ∑ x : ZMod p, x⁻¹ ^ r = ∑ x : ZMod p, x ^ r from
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun x => rfl)]
  apply FiniteField.sum_pow_lt_card_sub_one
  rwa [ZMod.card]

lemma two_cancel {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x : ZMod (p ^ 2)) (hx : 2 * x = 0) : x = 0 := by
  have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨c, hc⟩ := hodd
  have : (2 : ZMod (p ^ 2)) * (c + 1 : ℕ) = 1 := by
    have h0 : ((2 * c + 1 : ℕ) : ZMod (p ^ 2)) = 0 := by rw [← hc]; exact ZMod.natCast_self _
    push_cast at h0 ⊢; linear_combination h0
  linear_combination ((c + 1 : ℕ) : ZMod (p ^ 2)) * hx - x * this

lemma hrefl {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    ∀ b a, a + b + 2 = p → (p : ZMod (p ^ 2)) * hh p a = p * hh p (b + 1) := by
  have hs : ∀ k, hh p (k + 1) = hh p k + u p k := fun k => by unfold hh; rw [sum_range_succ]
  intro b
  induction b with
  | zero =>
    intro a hab
    have hps := psum hp (r := 1) one_pos (by omega)
    have hua := urefl (a := a) (b := 0) hp (by omega)
    have hu0 : u p 0 = 1 := by unfold u; simp
    simp only [pow_one] at hps
    rw [show (∑ j ∈ range (p - 1), u p j) = hh p (a + 1) by unfold hh; rw [show p - 1 = a + 1 by omega], hs a, hua, hu0] at hps
    rw [hs 0, hu0, show hh p 0 = 0 by simp [hh]]
    linear_combination hps + pp p
  | succ b ih =>
    intro a hab
    have h1 := ih (a + 1) (by omega)
    have hua := urefl (a := a) (b := b + 1) hp (by omega)
    rw [hs a, hua] at h1
    rw [hs (b + 1)]
    linear_combination h1 + u p (b + 1) ^ 2 * pp p

lemma Dval {p : ℕ} (hp : p.Prime) :
    ∀ j, j < p → (((p + j).choose j : ℕ) : ZMod (p ^ 2)) = 1 + p * hh p j := by
  intro j
  induction j with
  | zero => intro _; simp [hh]
  | succ j ih =>
    intro hj
    have hD := ih (by omega)
    have hb := umul hp hj
    have hrel := Nat.add_one_mul_choose_eq (p + j) j
    have hrel' : (((p + j + 1 : ℕ) : ZMod (p ^ 2))) * (((p + j).choose j : ℕ) : ZMod (p ^ 2)) =
        (((p + j + 1).choose (j + 1) : ℕ) : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2)) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hrel]
    rw [show p + (j + 1) = p + j + 1 by omega]
    unfold hh; rw [sum_range_succ]
    unfold hh at hD
    rw [hD] at hrel'
    push_cast at hrel' hb ⊢
    linear_combination (-(((p + j + 1).choose (j + 1) : ℕ) : ZMod (p ^ 2))) * hb - u p j * hrel'
      + (1 + p * ∑ i ∈ range j, u p i) * hb + (∑ i ∈ range j, u p i) * u p j * pp p

noncomputable def e' (p j : ℕ) : ℕ := (p + j).choose (j + 1) / p

lemma he {p j : ℕ} (hp : p.Prime) (hj : j + 1 < p) :
    (p + j).choose (j + 1) = p * e' p j ∧ e' p j * (j + 1) = (p + j).choose j := by
  have hrel := Nat.choose_succ_right_eq (p + j) j
  rw [show p + j - j = p by omega] at hrel
  have hdvd : p ∣ (p + j).choose (j + 1) := by
    have : p ∣ (p + j).choose (j + 1) * (j + 1) := ⟨(p + j).choose j, by rw [hrel]; ring⟩
    exact (Nat.coprime_of_lt_prime (by omega) hj hp).dvd_of_dvd_mul_right this
  have h1 : (p + j).choose (j + 1) = p * e' p j := (Nat.mul_div_cancel' hdvd).symm
  refine ⟨h1, ?_⟩
  rw [h1] at hrel
  have := hp.pos
  have : p * (e' p j * (j + 1)) = p * (p + j).choose j := by rw [← mul_assoc, hrel, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma main {p n : ℕ} (hp : p.Prime) (hn : Odd n) (hnp : n + 1 < p - 1) :
    ∑ j ∈ range (p - 1), ((e' p j : ℕ) : ZMod (p ^ 2)) ^ n = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hterm : ∀ j ∈ range (p - 1), ((e' p j : ℕ) : ZMod (p ^ 2)) ^ n
      = u p j ^ n + n * (p * (u p j ^ n * hh p j)) := by
    intro j hj
    simp only [mem_range] at hj
    have h2 := (he hp (show j + 1 < p by omega)).2
    have hD := Dval hp j (by omega)
    have hb := umul hp (show j + 1 < p by omega)
    have hc : ((e' p j : ℕ) : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2)) = 1 + p * hh p j := by
      rw [← Nat.cast_mul, h2, hD]
    have he1 : ((e' p j : ℕ) : ZMod (p ^ 2)) = u p j * (1 + p * hh p j) := by
      linear_combination (u p j) * hc - ((e' p j : ℕ) : ZMod (p ^ 2)) * hb
    rw [he1, mul_pow, onepow]; ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hn0 : 0 < n := hn.pos
  have hP := psum hp (r := n + 1) (by omega) hnp

  have hT : ∑ j ∈ range (p - 1), u p j ^ n = 0 := by
    apply two_cancel hp hp2
    have hr := Finset.sum_range_reflect (fun j => u p j ^ n) (p - 1)
    have hr2 : ∑ j ∈ range (p - 1), u p (p - 1 - 1 - j) ^ n
        = ∑ j ∈ range (p - 1), -(u p j ^ n + n * p * u p j ^ (n + 1)) := by
      apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
      exact upow hp (by omega) hn
    rw [hr2, sum_neg_distrib, sum_add_distrib, ← mul_sum] at hr
    linear_combination -hr - n * hP

  have hS : (p : ZMod (p ^ 2)) * ∑ j ∈ range (p - 1), u p j ^ n * hh p j = 0 := by
    apply two_cancel hp hp2
    have hr := Finset.sum_range_reflect (fun j => (p : ZMod (p ^ 2)) * (u p j ^ n * hh p j)) (p - 1)
    have hr2 : ∑ j ∈ range (p - 1), (p : ZMod (p ^ 2)) * (u p (p - 1 - 1 - j) ^ n * hh p (p - 1 - 1 - j))
        = ∑ j ∈ range (p - 1), -((p : ZMod (p ^ 2)) * (u p j ^ n * hh p j) + p * u p j ^ (n + 1)) := by
      apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
      have hab : p - 1 - 1 - j + j + 2 = p := by omega
      have h1 := hrefl hp (by omega) j _ hab
      rw [upow hp hab hn]
      have hsucc : hh p (j + 1) = hh p j + u p j := by unfold hh; rw [sum_range_succ]
      rw [hsucc] at h1
      linear_combination (-(u p j ^ n)) * h1 - (n * u p j ^ (n + 1) * hh p (p - 1 - 1 - j)) * pp p
    rw [hr2, sum_neg_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hr
    linear_combination -hr - hP
  rw [hT, hS]; simp

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA375178.b_prime_supercongruence := by
  intro m p hm hp h
  set n := 2 * m + 1 with hn
  have hodd : Odd n := ⟨m, by omega⟩
  have hmain := main hp hodd (by omega)
  have hp1 : p = (p - 1) + 1 := by omega
  have hb : OeisA375178.b m p = p ^ n * ∑ j ∈ Finset.range (p - 1), (e' p j) ^ n + 1 := by
    unfold OeisA375178.b
    rw [hp1, Finset.sum_range_succ', ← hp1, Finset.mul_sum]
    simp only [add_zero, Nat.choose_zero_right, one_pow, Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_range] at hj
    rw [show p + (j + 1) - 1 = p + j by omega, (he hp (show j + 1 < p by omega)).1, mul_pow]
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  replace hmain : ((∑ j ∈ Finset.range (p - 1), e' p j ^ n : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast; exact hmain
  rw [ZMod.natCast_eq_zero_iff] at hmain
  obtain ⟨c, hc⟩ := hmain
  rw [hb, hc]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (by omega)]
  refine ⟨c, ?_⟩
  rw [Nat.add_sub_cancel]; ring
