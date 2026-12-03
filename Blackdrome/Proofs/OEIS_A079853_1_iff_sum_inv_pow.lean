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
import Blackdrome.Statements.OEIS_A079853_1

open Finset

theorem solution : type_of% @_root_.OeisA079853.iff_sum_inv_pow := by
  intro p hp hodd
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h2 : 2 ≤ p := hp.two_le
  have hP : ((p : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  let f : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have ker : ∀ z : ZMod (p ^ 2), f z = 0 → ∃ c, z = (p : ZMod (p ^ 2)) * c := by
    intro z hz
    have hz' : z = ((z.val : ℕ) : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val z).symm
    rw [hz', map_natCast, ZMod.natCast_eq_zero_iff] at hz
    obtain ⟨c, hc⟩ := hz
    refine ⟨(c : ZMod (p ^ 2)), ?_⟩
    rw [hz', hc, Nat.cast_mul]
  have unit : ∀ k ∈ Ico 1 p, IsUnit (k : ZMod (p ^ 2)) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right 2 ?_
    refine (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_))
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  set x : ℕ → ZMod (p ^ 2) := fun k => ((k : ZMod (p ^ 2))⁻¹) ^ (p - 1) with hx
  have inv : ∀ k ∈ Ico 1 p, x k * (k : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    intro k hk
    simp only [hx]
    rw [← mul_pow, mul_comm, ZMod.mul_inv_of_unit _ (unit k hk), one_pow]
  have div : ∀ k ∈ Ico 1 p, ∃ c, x k - 1 = (p : ZMod (p ^ 2)) * c := by
    intro k hk
    apply ker
    have h := congrArg f (inv k hk)
    simp only [map_mul, map_pow, map_natCast, map_one] at h
    have hk0 : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      rw [mem_Ico] at hk
      have := Nat.le_of_dvd (by omega) h
      omega
    rw [ZMod.pow_card_sub_one_eq_one hk0, mul_one] at h
    rw [map_sub, h, map_one, sub_self]
  have prodlem : ∀ s : Finset ℕ, s ⊆ Ico 1 p →
      (∃ c, ∑ k ∈ s, (x k - 1) = (p : ZMod (p ^ 2)) * c) ∧
      ∏ k ∈ s, x k = 1 + ∑ k ∈ s, (x k - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨⟨0, by simp⟩, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨⟨c, hc⟩, hprod⟩ := ih (fun y hy => hs (mem_insert_of_mem hy))
      obtain ⟨d, hd⟩ := div a (hs (mem_insert_self a s))
      refine ⟨⟨d + c, ?_⟩, ?_⟩
      · rw [sum_insert ha, hc, hd, mul_add]
      · rw [prod_insert ha, sum_insert ha, hprod]
        have : (x a - 1) * (∑ k ∈ s, (x k - 1)) = 0 := by
          rw [hc, hd]
          linear_combination (c * d) * hP
        linear_combination this
  obtain ⟨⟨c, hc⟩, hprod⟩ := prodlem (Ico 1 p) (Subset.refl _)
  set F : ZMod (p ^ 2) := ((p - 1).factorial : ZMod (p ^ 2)) with hF
  have hFprod : ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) = F := by
    rw [hF, ← Nat.cast_prod]
    congr 1
    have := Finset.prod_Ico_id_eq_factorial (p - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at this
  have key : (∏ k ∈ Ico 1 p, x k) * F ^ (p - 1) = 1 := by
    rw [← hFprod, ← prod_pow, ← prod_mul_distrib]
    exact prod_eq_one inv
  obtain ⟨m, hm⟩ : ∃ m, F + 1 = (p : ZMod (p ^ 2)) * m := by
    apply ker
    rw [map_add, hF, map_natCast, map_one, ZMod.wilsons_lemma, neg_add_cancel]
  have binom : ∀ n : ℕ, (1 - (p : ZMod (p ^ 2)) * m) ^ n = 1 - n * ((p : ZMod (p ^ 2)) * m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1 - (p : ZMod (p ^ 2)) * m) n, Nat.cast_succ]
      linear_combination (1 - (p : ZMod (p ^ 2)) * m) * ih + ((n : ZMod (p ^ 2)) * m * m) * hP
  have hFpow : F ^ (p - 1) = 1 + (p : ZMod (p ^ 2)) * m := by
    have hev : Even (p - 1) := Nat.Odd.sub_odd hodd odd_one
    have : F = -(1 - (p : ZMod (p ^ 2)) * m) := by linear_combination hm
    rw [this, hev.neg_pow, binom, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    linear_combination (-m) * hP
  have hS : ∑ k ∈ Ico 1 p, (x k - 1) = -((p : ZMod (p ^ 2)) * m) := by
    rw [hprod, hFpow, hc] at key
    rw [hc]
    linear_combination key - (c * m) * hP
  have hsum : ∑ k ∈ Ico 1 p, x k = (p : ZMod (p ^ 2)) - 1 - (p : ZMod (p ^ 2)) * m := by
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hS
    linear_combination hS
  have hW : OeisA079853.W p ↔ ((p - 2).factorial : ZMod (p ^ 2)) = 1 := by
    unfold OeisA079853.W
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  have hFG : F = ((p : ZMod (p ^ 2)) - 1) * ((p - 2).factorial : ZMod (p ^ 2)) := by
    have : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      have := Nat.mul_factorial_pred (n := p - 1) (by omega)
      rw [show p - 1 - 1 = p - 2 by omega] at this
      exact this.symm
    rw [hF, this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hu : IsUnit ((p : ZMod (p ^ 2)) - 1) := by
    have := unit (p - 1) (by rw [mem_Ico]; omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
  change _ ↔ ∑ k ∈ Ico 1 p, x k = -1
  rw [hW, hsum]
  constructor
  · intro h
    rw [h, mul_one] at hFG
    linear_combination hm - hFG
  · intro h
    apply hu.mul_left_cancel
    rw [← hFG, mul_one]
    linear_combination hm - h
