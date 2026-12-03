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
import Blackdrome.Statements.OEIS_A212334_1

open Finset

lemma bd_D (p m : ℕ) (hp : p.Prime) (hm : m < p) :
    ((((p-1).choose m * (p+m).choose m : ℕ)) : ZMod (p^2)) = (-1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega)
    have h1 : (p-1).choose (m+1) * (m+1) = (p-1).choose m * (p-1-m) :=
      Nat.choose_succ_right_eq (p-1) m
    have h2 : (p+(m+1)).choose (m+1) * (m+1) = (p+m+1) * (p+m).choose m :=
      (Nat.add_one_mul_choose_eq (p+m) m).symm
    have h3 : ((p-1).choose (m+1) * (p+(m+1)).choose (m+1)) * (m+1)^2
        = ((p-1).choose m * (p+m).choose m) * ((p-1-m) * (p+m+1)) := by
      calc _ = ((p-1).choose (m+1) * (m+1)) * ((p+(m+1)).choose (m+1) * (m+1)) := by ring
        _ = _ := by rw [h1, h2]; ring
    have h4 := congrArg (fun n : ℕ => (n : ZMod (p^2))) h3
    have hsub : ((p-1-m : ℕ) : ZMod (p^2)) = (p : ZMod (p^2)) - (m+1) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    have hp2 : (p : ZMod (p^2))^2 = 0 := by
      have := ZMod.natCast_self (p^2)
      push_cast at this
      exact this
    have hu : IsUnit (((m+1 : ℕ) : ZMod (p^2))) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_of_lt_prime (by omega) hm hp).symm
    have hu2 := hu.pow 2
    apply hu2.mul_right_cancel
    rw [Nat.cast_mul, Nat.cast_pow] at h4
    rw [h4, Nat.cast_mul, ih', Nat.cast_mul, hsub]
    push_cast
    linear_combination (-1 : ZMod (p^2))^m * hp2

lemma bd_Q (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hk : k < p) :
    ((p:ℤ)^2) ∣ (k:ℤ) * (((p-1).choose (k-1) * (p-1).choose k * (p+k-1).choose (k-1)^2 : ℕ) : ℤ)
      - ((p:ℤ) - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  have e1 : m + 1 - 1 = m := by omega
  have e2 : p + (m+1) - 1 = p + m := by omega
  rw [e1, e2]
  have h1 : (p-1).choose (m+1) * (m+1) = (p-1).choose m * (p-1-m) :=
    Nat.choose_succ_right_eq (p-1) m
  have h3 : (m+1) * ((p-1).choose m * (p-1).choose (m+1) * (p+m).choose m ^ 2)
      = (p-1-m) * ((p-1).choose m * (p+m).choose m)^2 := by
    calc _ = (p-1).choose m * ((p-1).choose (m+1) * (m+1)) * (p+m).choose m ^ 2 := by ring
      _ = _ := by rw [h1]; ring
  have hD := bd_D p m hp (by omega)
  have : ((p^2 : ℕ) : ℤ) ∣ ((m+1 : ℕ):ℤ) * (((p-1).choose m * (p-1).choose (m+1) * (p+m).choose m ^ 2 : ℕ) : ℤ)
      - ((p:ℤ) - (m+1 : ℕ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4 := congrArg (fun n : ℕ => (n : ZMod (p^2))) h3
    simp only [Nat.cast_mul (m+1), Nat.cast_mul (p-1-m), Nat.cast_pow ((p-1).choose m * (p+m).choose m)] at h4
    rw [hD] at h4
    have hsq : ((-1 : ZMod (p^2))^m)^2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [hsq, mul_one, Nat.sub_sub, Nat.cast_sub (show 1 + m ≤ p by omega)] at h4
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, h4]
    push_cast; ring
  simpa using this

theorem solution : type_of% @_root_.OeisA212334.a_prime := by
  intro p hp hp5
  rw [← ZMod.natCast_eq_natCast_iff]
  have hp0 : p ≠ 0 := by omega
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p^5) := ⟨pow_ne_zero _ hp0⟩
  have hP : (p : ZMod (p^5))^5 = 0 := by
    have := ZMod.natCast_self (p^5)
    push_cast at this
    exact this
  set u : ℕ → ZMod (p^5) := fun k => (k : ZMod (p^5))⁻¹ with hu_def
  have hu : ∀ k, 1 ≤ k → k < p → (k : ZMod (p^5)) * u k = 1 := by
    intro k h1 h2
    apply ZMod.coe_mul_inv_eq_one
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_of_lt_prime (by omega) h2 hp).symm
  set T : ℕ → ℕ := fun k => p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2 with hT
  have hterm : ∀ k ∈ Ico 1 p, (T k : ZMod (p^5)) = (p:ZMod (p^5))^4 * u k ^4 - (p:ZMod (p^5))^3 * u k ^3 := by
    intro k hk
    rw [mem_Ico] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have c1 : k * p.choose k = p * (p-1).choose (k-1) := by
      have := Nat.add_one_mul_choose_eq (p-1) (k-1)
      rw [show p - 1 + 1 = p by omega, show k - 1 + 1 = k by omega] at this
      rw [mul_comm k]; exact this.symm
    have c2 : k * (p+k-1).choose k = p * (p+k-1).choose (k-1) := by
      have := Nat.choose_succ_right_eq (p+k-1) (k-1)
      rw [show k - 1 + 1 = k by omega, show p+k-1-(k-1) = p by omega] at this
      rw [mul_comm k, this, mul_comm]
    have c3 : k^3 * T k = p^3 * ((p-1).choose (k-1) * (p-1).choose k * (p+k-1).choose (k-1)^2) := by
      calc k^3 * T k = (k * p.choose k) * (p-1).choose k * (k * (p+k-1).choose k)^2 := by
            simp only [hT]; ring
        _ = _ := by rw [c1, c2]; ring
    obtain ⟨c, hc⟩ := bd_Q p k hp hk1 hk2
    set Q := (p-1).choose (k-1) * (p-1).choose k * (p+k-1).choose (k-1)^2 with hQ
    have c4 : (k:ℤ)^4 * (T k : ℤ) - ((p:ℤ)^4 - (p:ℤ)^3 * k) = (p:ℤ)^5 * c := by
      have c3' : (k:ℤ)^3 * (T k : ℤ) = (p:ℤ)^3 * (Q:ℤ) := by exact_mod_cast c3
      linear_combination (k:ℤ) * c3' + (p:ℤ)^3 * hc
    have c5 := congrArg (fun z : ℤ => (z : ZMod (p^5))) c4
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at c5
    rw [hP, zero_mul, sub_eq_zero] at c5
    have h1 := hu k hk1 hk2
    have h14 : (k : ZMod (p^5))^4 * u k ^4 = 1 := by rw [← mul_pow, h1, one_pow]
    linear_combination (u k)^4 * c5 - (T k : ZMod (p^5)) * h14 - (p:ZMod (p^5))^3 * u k ^3 * h1
  set S3 := ∑ k ∈ Ico 1 p, u k ^ 3 with hS3
  set S4 := ∑ k ∈ Ico 1 p, u k ^ 4 with hS4
  have hrefl : ∑ k ∈ Ico 1 p, u (p - k) ^ 3 = S3 := by
    apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
    · intro k hk; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hk ⊢; omega
    · intro k _; rfl
  have hpair : ∀ k ∈ Ico 1 p, (p:ZMod (p^5))^3 * (u (p-k)^3 + u k ^3) = -3 * (p:ZMod (p^5))^4 * u k ^4 := by
    intro k hk
    rw [mem_Ico] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have h1 := hu k hk1 hk2
    have h2 := hu (p-k) (by omega) (by omega)
    rw [Nat.cast_sub hk2.le] at h2
    set v := u (p-k)
    set w := u k
    set P := (p : ZMod (p^5))
    have hv : v = -w + P * w * (-w + P * w * v) := by
      have step : v = -w + P * w * v := by
        linear_combination (-w) * h2 - v * h1
      calc v = -w + P * w * v := step
        _ = -w + P * w * (-w + P * w * v) := congrArg (fun t => -w + P * w * t) step
    set e := w * v - w^2 with he
    have hv' : v = -w - P * w^2 + P^2 * (w^2 * v) := by
      linear_combination hv
    have : v^3 = (-w - P * w^2 + P^2 * (w^2 * v))^3 := by rw [← hv']
    rw [this]
    linear_combination (norm := ring_nf)
      (3 * (-w)^2 * (w^2*v) + 3 * (-w) * (- w^2 + P * (w^2 * v))^2 + P * (- w^2 + P * (w^2 * v))^3) * hP
  have h2S : 2 * ((p:ZMod (p^5))^3 * S3) = -3 * (p:ZMod (p^5))^4 * S4 := by
    have := Finset.sum_congr rfl hpair
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hrefl, ← Finset.mul_sum] at this
    rw [← hS3, ← hS4] at this
    linear_combination this
  have h5 : (p:ZMod (p^5))^4 * (5 * S4) = 0 := by
    have hdvd : p ∣ p^5 := dvd_pow_self p (by norm_num)
    let f := ZMod.castHom hdvd (ZMod p)
    have hf : f (5 * S4) = 0 := by
      rcases eq_or_lt_of_le hp5 with h | h
      · have : (5 : ZMod p) = 0 := by
          have : ((5 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by simp [← h])
          exact_mod_cast this
        rw [map_mul, map_ofNat, this, zero_mul]
      · have h7 : 4 < p - 1 := by
          have : p ≠ 6 := fun h6 => absurd (h6 ▸ hp) (by decide)
          omega
        have hfu : ∀ k ∈ Ico 1 p, f (u k ^ 4) = ((k : ZMod p)⁻¹)^4 := by
          intro k hk
          rw [mem_Ico] at hk
          have := congrArg f (hu k hk.1 hk.2)
          rw [map_mul, map_natCast, map_one] at this
          rw [map_pow, eq_inv_of_mul_eq_one_right this]
        have hsum : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹)^4 = ∑ x : ZMod p, (x⁻¹)^4 := by
          have e1 : ∑ k ∈ range p, ((k : ZMod p)⁻¹)^4 = ∑ x : ZMod p, (x⁻¹)^4 := by
            apply Finset.sum_nbij' (fun k : ℕ => (k : ZMod p)) (fun x : ZMod p => x.val)
            · intro k _; exact mem_univ _
            · intro x _; exact mem_range.mpr (ZMod.val_lt x)
            · intro k hk; exact ZMod.val_cast_of_lt (mem_range.mp hk)
            · intro x _; exact ZMod.natCast_zmod_val x
            · intro k _; rfl
          rw [← e1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
          simp
        have hinv : ∑ x : ZMod p, (x⁻¹)^4 = ∑ x : ZMod p, x^4 :=
          Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^4)
        have h0 : ∑ x : ZMod p, x^4 = 0 :=
          FiniteField.sum_pow_lt_card_sub_one (ZMod p) 4 (by rw [ZMod.card]; exact h7)
        rw [map_mul, hS4, map_sum, Finset.sum_congr rfl hfu, hsum, hinv, h0, mul_zero]
    have hx : (((5 * S4).val : ℕ) : ZMod p) = 0 := by
      have := congrArg f (ZMod.natCast_zmod_val (5 * S4))
      rw [map_natCast] at this
      rw [this, hf]
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx
    rw [← ZMod.natCast_zmod_val (5 * S4), hm, Nat.cast_mul]
    linear_combination (m : ZMod (p^5)) * hP
  have hsum0 : ∑ k ∈ Ico 1 p, (T k : ZMod (p^5)) = 0 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← hS3, ← hS4]
    have h2 : IsUnit ((2 : ℕ) : ZMod (p^5)) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_of_lt_prime (by norm_num) (by omega) hp).symm
    apply h2.mul_right_eq_zero.mp
    push_cast
    linear_combination h5 - h2S
  have ha : OeisA212334.a p = 1 + ∑ k ∈ Ico 1 p, T k := by
    unfold OeisA212334.a
    rw [if_neg hp0, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [hT]
  rw [ha, Nat.cast_add, Nat.cast_sum, hsum0, add_zero]
