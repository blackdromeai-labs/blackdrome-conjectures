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
import Blackdrome.Statements.OEIS_A375180_1

open Finset

namespace BdrA375180

lemma cop (p n k : ℕ) (hp : p.Prime) (h1 : 1 ≤ k) (h2 : k < p) : Nat.Coprime k (p ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma mulinv (p n k : ℕ) (hp : p.Prime) (h1 : 1 ≤ k) (h2 : k < p) :
    (k : ZMod (p ^ n)) * (k : ZMod (p ^ n))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one k (cop p n k hp h1 h2)

lemma sum_reflect' {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → M) :
    ∑ k ∈ Ico 1 p, f (p - k) = ∑ k ∈ Ico 1 p, f k := by
  refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_Ico] at ha ⊢; omega
  · intro a _; rfl

lemma powsum (p i : ℕ) [Fact p.Prime] (hi : 0 < i) (h : i < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ i = 0 := by
  have hp : p.Prime := Fact.out
  have h0 : ∑ x : ZMod p, x ^ i = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) i (by rwa [ZMod.card])
  have h1 : ∑ x : ZMod p, (x⁻¹) ^ i = 0 := by
    rw [← h0]
    exact Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun x => rfl)
  have h2 : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ i = ∑ x : ZMod p, (x⁻¹) ^ i := by
    refine Finset.sum_bij' (fun k _ => (k : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact mem_univ _
    · intro a _; exact mem_range.mpr (ZMod.val_lt a)
    · intro a ha; exact ZMod.val_cast_of_lt (mem_range.mp ha)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro a _; rfl
  rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos] at h2
  simpa [zero_pow hi.ne'] using h2

lemma neg_inv' (p k : ℕ) [Fact p.Prime] (h2 : k ≤ p) :
    (((p - k : ℕ)) : ZMod p)⁻¹ = -((k : ZMod p)⁻¹) := by
  rw [Nat.cast_sub h2, ZMod.natCast_self, zero_sub, inv_neg]

lemma double (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 3 * ∑ j ∈ Ico 1 k, (j : ZMod p)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  set u : ℕ → ZMod p := fun k => (k : ZMod p)⁻¹ with hu
  change ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j = 0
  set S := ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j with hS
  have e1 : S = ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 p, if j < k then u k ^ 3 * u j else 0 := by
    rw [hS]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [mem_Ico] at hk
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [mem_filter, mem_Ico]; omega
  have e2 : S = ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 p, if k < j then u k ^ 3 * u j else 0 := by
    rw [e1, ← sum_reflect' p]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [← sum_reflect' p]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [mem_Ico] at hk hj
    have hiff : (p - j < p - k) ↔ k < j := by omega
    have a1 : u (p - k) = - u k := neg_inv' p k (by omega)
    have a2 : u (p - j) = - u j := neg_inv' p j (by omega)
    simp only [hiff, a1, a2]
    split_ifs
    · ring
    · rfl
  have e3 : S + S = ∑ k ∈ Ico 1 p, ((u k ^ 3 * ∑ j ∈ Ico 1 p, u j) - u k ^ 4) := by
    nth_rewrite 1 [e1]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have : u k ^ 4 = ∑ j ∈ Ico 1 p, if j = k then u k ^ 3 * u j else 0 := by
      rw [Finset.sum_ite_eq' (Ico 1 p) k (fun j => u k ^ 3 * u j), if_pos hk]
      ring
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy j k with h | h | h
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_pos h, if_neg (by omega)]; ring
  have h3 : ∑ k ∈ Ico 1 p, u k ^ 3 = 0 := powsum p 3 (by omega) (by omega)
  have h4 : ∑ k ∈ Ico 1 p, u k ^ 4 = 0 := powsum p 4 (by omega) (by omega)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h3, h4, zero_mul, sub_zero] at e3
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  have : (2 : ZMod p) * S = 0 := by rw [two_mul]; exact e3
  exact (mul_eq_zero.mp this).resolve_left h2

lemma map_inv' (p n m k : ℕ) (hp : p.Prime) (h1 : 1 ≤ k) (h2 : k < p)
    (φ : ZMod (p ^ n) →+* ZMod (p ^ m)) :
    φ ((k : ZMod (p ^ n))⁻¹) = (k : ZMod (p ^ m))⁻¹ := by
  have a : (k : ZMod (p ^ m)) * φ ((k : ZMod (p ^ n))⁻¹) = 1 := by
    have := congrArg φ (mulinv p n k hp h1 h2)
    simpa only [map_mul, map_natCast, map_one] using this
  have b := mulinv p m k hp h1 h2
  calc φ ((k : ZMod (p ^ n))⁻¹)
      = ((k : ZMod (p ^ m)) * (k : ZMod (p ^ m))⁻¹) * φ ((k : ZMod (p ^ n))⁻¹) := by
        rw [b, one_mul]
    _ = (k : ZMod (p ^ m))⁻¹ * ((k : ZMod (p ^ m)) * φ ((k : ZMod (p ^ n))⁻¹)) := by ring
    _ = _ := by rw [a, mul_one]

lemma lift0 (p n m j : ℕ) (hp : p.Prime) (hmn : m ≤ n) (hj : n ≤ j + m) (y : ZMod (p ^ n))
    (h : ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) y = 0) :
    (p : ZMod (p ^ n)) ^ j * y = 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨t, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (pow_dvd_pow p hj).trans (by rw [pow_add]; exact mul_dvd_mul_left _ h)

lemma H3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 3 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set u : ℕ → ZMod (p ^ 2) := fun k => (k : ZMod (p ^ 2))⁻¹ with hu
  change ∑ k ∈ Ico 1 p, u k ^ 3 = 0
  set x : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) with hx
  have hx2 : x ^ 2 = 0 := by
    rw [hx, ← Nat.cast_pow, ZMod.natCast_self]
  have pair : ∀ k ∈ Ico 1 p, u k ^ 3 + u (p - k) ^ 3 = (-3) * (x ^ 1 * u k ^ 4) := by
    intro k hk
    rw [mem_Ico] at hk
    have a : (k : ZMod (p ^ 2)) * u k = 1 := mulinv p 2 k hp hk.1 hk.2
    have b : ((p - k : ℕ) : ZMod (p ^ 2)) * u (p - k) = 1 :=
      mulinv p 2 (p - k) hp (by omega) (by omega)
    rw [Nat.cast_sub (by omega), ← hx] at b
    have c : u (p - k) = - u k - x * u k ^ 2 := by
      have d : (x - k) * (- u k - x * u k ^ 2) = 1 := by
        linear_combination (1 + x * u k) * a - u k ^ 2 * hx2
      linear_combination (- u k - x * u k ^ 2) * b - u (p - k) * d
    rw [c]
    linear_combination (-3 * u k ^ 5 - x * u k ^ 6) * hx2
  have h4 : x ^ 1 * ∑ k ∈ Ico 1 p, u k ^ 4 = 0 := by
    refine lift0 p 2 1 1 hp (by omega) (by omega) _ ?_
    rw [map_sum]
    have : Fact (p ^ 1).Prime := ⟨by rwa [pow_one]⟩
    have e : ∀ k ∈ Ico 1 p, (ZMod.castHom (pow_dvd_pow p (by omega : 1 ≤ 2)) (ZMod (p ^ 1))) (u k ^ 4)
        = ((k : ZMod (p ^ 1))⁻¹) ^ 4 := by
      intro k hk
      rw [mem_Ico] at hk
      rw [map_pow, map_inv' p 2 1 k hp hk.1 hk.2]
    rw [Finset.sum_congr rfl e]
    have key : ∀ q : ℕ, q = p → ∑ k ∈ Ico 1 p, ((k : ZMod q)⁻¹) ^ 4 = 0 := by
      intro q hq
      subst hq
      exact powsum q 4 (by omega) (by omega)
    exact key _ (pow_one p)
  have tot : ∑ k ∈ Ico 1 p, (u k ^ 3 + u (p - k) ^ 3) = 0 := by
    rw [Finset.sum_congr rfl pair, ← Finset.mul_sum, ← Finset.mul_sum, h4, mul_zero]
  rw [Finset.sum_add_distrib, sum_reflect' p (fun k => u k ^ 3), ← two_mul] at tot
  have t2 : ((2 : ℕ) : ZMod (p ^ 2)) * ((2 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
    mulinv p 2 2 hp (by omega) (by omega)
  rw [Nat.cast_ofNat] at t2
  linear_combination ((2 : ZMod (p ^ 2))⁻¹) * tot - (∑ k ∈ Ico 1 p, u k ^ 3) * t2

end BdrA375180

open BdrA375180

theorem solution : type_of% @_root_.OeisA375180.a_prime := by
  intro p hp h7
  have : Fact p.Prime := ⟨hp⟩
  have key : ((OeisA375180.a p : ℤ) : ZMod (p ^ 5)) = ((1 : ℤ) : ZMod (p ^ 5)) := by
    set x : ZMod (p ^ 5) := (p : ZMod (p ^ 5)) with hx
    set u : ℕ → ZMod (p ^ 5) := fun k => (k : ZMod (p ^ 5))⁻¹ with hu
    have hx5 : x ^ 5 = 0 := by rw [hx, ← Nat.cast_pow, ZMod.natCast_self]

    have prod : ∀ m, m < p → ∃ R : ZMod (p ^ 5),
        (((3 * p - 1).choose m : ℕ) : ZMod (p ^ 5))
          = (-1) ^ m * (1 - 3 * x * (∑ j ∈ Ico 1 (m + 1), u j) + x ^ 2 * R) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0, by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨R, hR⟩ := ih (by omega)
        have a : ((m + 1 : ℕ) : ZMod (p ^ 5)) * u (m + 1) = 1 :=
          mulinv p 5 (m + 1) hp (by omega) hm
        have rec0 := Nat.choose_succ_right_eq (3 * p - 1) m
        have rec1 := congrArg (fun t : ℕ => (t : ZMod (p ^ 5))) rec0
        have es : 3 * p - 1 - m = 3 * p - (m + 1) := by omega
        simp only [es, Nat.cast_mul] at rec1
        rw [Nat.cast_sub (by omega : m + 1 ≤ 3 * p), Nat.cast_mul, ← hx, Nat.cast_ofNat, hR] at rec1
        set H := ∑ j ∈ Ico 1 (m + 1), u j with hH
        refine ⟨R * (1 - 3 * x * u (m + 1)) + 9 * H * u (m + 1), ?_⟩
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ← hH, pow_succ (-1 : ZMod (p ^ 5))]
        set c := (((3 * p - 1).choose (m + 1) : ℕ) : ZMod (p ^ 5))
        set v := u (m + 1)
        set w := ((m + 1 : ℕ) : ZMod (p ^ 5))
        linear_combination v * rec1 +
          (-c - (-1) ^ m * (1 - 3 * x * H + x ^ 2 * R)) * a
    have term : ∀ k ∈ Ico 1 p, (-1 : ZMod (p ^ 5)) ^ (p + k + 1) * (((3 * p).choose k : ℕ) : ZMod (p ^ 5)) ^ 3
        = (-27) * (x ^ 3 * u k ^ 3) + 243 * (x ^ 4 * (u k ^ 3 * ∑ j ∈ Ico 1 k, u j)) := by
      intro k hk
      rw [mem_Ico] at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨R, hR⟩ := prod m (by omega)
      have a : ((m + 1 : ℕ) : ZMod (p ^ 5)) * u (m + 1) = 1 :=
        mulinv p 5 (m + 1) hp (by omega) hk.2
      have id0 := Nat.add_one_mul_choose_eq (3 * p - 1) m
      have e3 : 3 * p - 1 + 1 = 3 * p := by omega
      rw [e3] at id0
      have id1 := congrArg (fun t : ℕ => (t : ZMod (p ^ 5))) id0
      simp only [Nat.cast_mul (α := ZMod (p ^ 5)) (3 * p)] at id1
      rw [Nat.cast_mul, Nat.cast_mul, ← hx, Nat.cast_ofNat, hR] at id1
      set H := ∑ j ∈ Ico 1 (m + 1), u j with hH
      set c := (((3 * p).choose (m + 1) : ℕ) : ZMod (p ^ 5))
      set v := u (m + 1)
      set w := ((m + 1 : ℕ) : ZMod (p ^ 5))
      have hc : c = 3 * x * v * ((-1) ^ m * (1 - 3 * x * H + x ^ 2 * R)) := by
        linear_combination (-v) * id1 - c * a
      have sign : (-1 : ZMod (p ^ 5)) ^ (p + (m + 1) + 1) * ((-1) ^ m) ^ 3 = -1 := by
        have hodd : Odd p := hp.odd_of_ne_two (by omega)
        rw [← pow_mul, ← pow_add]
        apply Odd.neg_one_pow
        obtain ⟨t, ht⟩ := hodd
        exact ⟨t + 2 * m + 1, by omega⟩
      have expand : (-1 : ZMod (p ^ 5)) ^ (p + (m + 1) + 1) * c ^ 3
          = ((-1 : ZMod (p ^ 5)) ^ (p + (m + 1) + 1) * ((-1) ^ m) ^ 3)
            * (27 * x ^ 3 * v ^ 3 * (1 - 3 * x * H + x ^ 2 * R) ^ 3) := by
        rw [hc]; ring
      rw [expand, sign]
      linear_combination (-27 * v ^ 3 *
        (3 * R + 27 * H ^ 2 - 27 * x * H ^ 3 - 18 * x * H * R + 27 * x ^ 2 * H ^ 2 * R
          + 3 * x ^ 2 * R ^ 2 - 9 * x ^ 3 * H * R ^ 2 + x ^ 4 * R ^ 3)) * hx5
    have s3 : x ^ 3 * ∑ k ∈ Ico 1 p, u k ^ 3 = 0 := by
      refine lift0 p 5 2 3 hp (by omega) (by omega) _ ?_
      rw [map_sum, ← H3 p hp h7]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [mem_Ico] at hk
      rw [map_pow, map_inv' p 5 2 k hp hk.1 hk.2]
    have s4 : x ^ 4 * ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j = 0 := by
      refine lift0 p 5 1 4 hp (by omega) (by omega) _ ?_
      have key : ∀ q : ℕ, q = p → ∀ φ : ZMod (p ^ 5) →+* ZMod q,
          (∀ k, 1 ≤ k → k < p → φ (u k) = (k : ZMod q)⁻¹) →
          φ (∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j) = 0 := by
        intro q hq φ hφ
        subst hq
        rw [map_sum, ← double q h7]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [mem_Ico] at hk
        rw [map_mul, map_pow, map_sum, hφ k hk.1 hk.2]
        congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [mem_Ico] at hj
        exact hφ j hj.1 (by omega)
      exact key _ (pow_one p) _ (fun k h1 h2 => map_inv' p 5 1 k hp h1 h2 _)
    unfold OeisA375180.a OeisA375180.b
    push_cast
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [zero_add, mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.choose_zero_right, Nat.cast_one,
      one_pow, add_zero]
    rw [Finset.sum_congr rfl term, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, s3, s4]
    have : Even (p + 1) := (hp.odd_of_ne_two (by omega)).add_one
    rw [this.neg_one_pow]
    ring
  rw [ZMod.intCast_eq_intCast_iff] at key
  exact_mod_cast key
