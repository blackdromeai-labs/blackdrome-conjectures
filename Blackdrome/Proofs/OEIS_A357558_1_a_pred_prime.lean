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
import Blackdrome.Statements.OEIS_A357558_1

open Finset

theorem solution : type_of% @_root_.OeisA357558.a_pred_prime := by
  intro p hp hp5

  have h1 : ((p : ℤ) - 1) ∣ OeisA357558.a (p - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    have e1 : p - 1 = m + 1 := by omega
    have e2 : ((p : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by
      subst hm; push_cast; ring
    rw [e1, e2, OeisA357558.a]
    apply Finset.dvd_sum
    intro k _
    have : ((m + 1 : ℕ) : ℤ) ∣ (k : ℤ) * ((m+1).choose k : ℤ) := by
      cases k with
      | zero => simp
      | succ j =>
        refine ⟨(m.choose j : ℤ), ?_⟩
        have := Nat.add_one_mul_choose_eq m j
        rw [mul_comm ((j+1 : ℕ) : ℤ)]
        exact_mod_cast this.symm
    have := (this.mul_left ((-1 : ℤ) ^ (m + 1 + k))).mul_right (((m + 1 + k).choose k : ℤ) ^ 2)
    simpa only [mul_assoc] using this

  have h4 : (p : ℤ) ^ 4 ∣ OeisA357558.a (p - 1) := by
    obtain ⟨N, hN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by omega⟩
    have eN : p - 1 = N := by omega
    have hNeven : Even N := by
      rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩
      exact ⟨t, by omega⟩

    have hdvd : ∀ k ∈ range N, p ∣ (N + (k+1)).choose (k+1) := by
      intro k hk
      rw [mem_range] at hk
      exact hp.dvd_choose (by omega) (by omega) (by omega)
    let c : ℕ → ℕ := fun k => (N + (k+1)).choose (k+1) / p
    let T : ℤ := ∑ k ∈ range N, (-1) ^ (k+1) * ((k+1 : ℕ) : ℤ) * (N.choose (k+1) : ℤ) * (c k : ℤ) ^ 2
    have haT : OeisA357558.a (p - 1) = (p : ℤ)^2 * T := by
      rw [eN, OeisA357558.a, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, T]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hc : (N + (k+1)).choose (k+1) = p * c k := (Nat.mul_div_cancel' (hdvd k hk)).symm
      rw [hc, pow_add, hNeven.neg_one_pow]
      push_cast
      ring
    have hT : ((p^2 : ℕ) : ℤ) ∣ T := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      set x : ZMod (p^2) := (p : ZMod (p^2)) with hx
      have hx2 : x^2 = 0 := by
        rw [hx, ← Nat.cast_pow, ZMod.natCast_self]
      let u : ℕ → ZMod (p^2) := fun j => ((j : ZMod (p^2)))⁻¹
      have hu : ∀ j, 0 < j → j < p → (j : ZMod (p^2)) * u j = 1 := by
        intro j hj hjp
        apply ZMod.coe_mul_inv_eq_one
        apply Nat.Coprime.pow_right
        exact (Nat.coprime_of_lt_prime (by omega) hjp hp).symm
      let H : ℕ → ZMod (p^2) := fun k => ∑ j ∈ range k, u (j+1)
      have hHs : ∀ k, H (k+1) = H k + u (k+1) := fun k => Finset.sum_range_succ _ _
      have hA : ∀ k, k ≤ N → (N.choose k : ZMod (p^2)) = (-1)^k * (1 - x * H k) := by
        intro k
        induction k with
        | zero => intro _; simp [H]
        | succ k ih =>
          intro hk
          have ih' := ih (by omega)
          have e := Nat.choose_succ_right_eq N k
          have e' : (N.choose (k+1) : ZMod (p^2)) * ((k+1 : ℕ) : ZMod (p^2))
              = (N.choose k : ZMod (p^2)) * (x - ((k+1 : ℕ) : ZMod (p^2))) := by
            have : x - ((k+1 : ℕ) : ZMod (p^2)) = ((N - k : ℕ) : ZMod (p^2)) := by
              have h : (p : ZMod (p^2)) = ((N - k : ℕ) : ZMod (p^2)) + ((k+1 : ℕ) : ZMod (p^2)) := by
                rw [← Nat.cast_add]; exact congrArg _ (by omega)
              linear_combination h + hx
            rw [this]
            exact_mod_cast congrArg (fun t : ℕ => (t : ZMod (p^2))) e
          have hk1 := hu (k+1) (by omega) (by omega)
          have : (N.choose (k+1) : ZMod (p^2))
              = (N.choose k : ZMod (p^2)) * (x * u (k+1) - 1) := by
            linear_combination (u (k+1)) * e' - (N.choose (k+1) : ZMod (p^2)) * hk1
              - (N.choose k : ZMod (p^2)) * hk1
          rw [this, ih', hHs, pow_succ (-1 : ZMod (p^2)) k]
          linear_combination (-(-1 : ZMod (p^2))^k * H k * u (k+1)) * hx2
      have hB : ∀ k, k < N → ((N + (k+1)).choose k : ZMod (p^2)) = 1 + x * H k := by
        intro k
        induction k with
        | zero => intro _; simp [H]
        | succ k ih =>
          intro hk
          have ih' := ih (by omega)
          have e := Nat.add_one_mul_choose_eq (N + (k+1)) k
          have e' : (x + ((k+1 : ℕ) : ZMod (p^2))) * ((N + (k+1)).choose k : ZMod (p^2))
              = ((N + (k+1+1)).choose (k+1) : ZMod (p^2)) * ((k+1 : ℕ) : ZMod (p^2)) := by
            have : x + ((k+1 : ℕ) : ZMod (p^2)) = ((N + (k+1) + 1 : ℕ) : ZMod (p^2)) := by
              have h : (p : ZMod (p^2)) = ((N + 1 : ℕ) : ZMod (p^2)) := congrArg _ hN
              push_cast at h hx ⊢
              linear_combination h + hx
            rw [this]
            exact_mod_cast congrArg (fun t : ℕ => (t : ZMod (p^2))) e
          have hk1 := hu (k+1) (by omega) (by omega)
          have : ((N + (k+1+1)).choose (k+1) : ZMod (p^2))
              = ((N + (k+1)).choose k : ZMod (p^2)) * (1 + x * u (k+1)) := by
            linear_combination (-(u (k+1))) * e'
              + (((N + (k+1)).choose k : ZMod (p^2))
                 - ((N + (k+1+1)).choose (k+1) : ZMod (p^2))) * hk1
          rw [this, ih', hHs]
          linear_combination (H k * u (k+1)) * hx2
      have hC : ∀ k, k < N → (c k : ZMod (p^2)) = u (k+1) * (1 + x * H k) := by
        intro k hk
        have hc : (N + (k+1)).choose (k+1) = p * c k :=
          (Nat.mul_div_cancel' (hdvd k (mem_range.2 hk))).symm
        have e := Nat.choose_succ_right_eq (N + (k+1)) k
        have e2 : N + (k+1) - k = p := by omega
        rw [e2, hc] at e
        have e3 : c k * (k+1) = (N + (k+1)).choose k := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [← mul_assoc, e, mul_comm]
        have e4 : (c k : ZMod (p^2)) * ((k+1 : ℕ) : ZMod (p^2)) = 1 + x * H k := by
          rw [← hB k hk]
          exact_mod_cast congrArg (fun t : ℕ => (t : ZMod (p^2))) e3
        have hk1 := hu (k+1) (by omega) (by omega)
        linear_combination (u (k+1)) * e4 - (c k : ZMod (p^2)) * hk1
      have hterm : ((T : ℤ) : ZMod (p^2))
          = H N + x * (∑ k ∈ range N, u (k+1) * H k - ∑ k ∈ range N, u (k+1)^2) := by
        have : ((T : ℤ) : ZMod (p^2))
            = ∑ k ∈ range N, (u (k+1) + x * (u (k+1) * H k - u (k+1)^2)) := by
          simp only [T, Int.cast_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [mem_range] at hk
          have a1 := hA (k+1) (by omega)
          have a2 := hC k hk
          have hk1 := hu (k+1) (by omega) (by omega)
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
          rw [a1, a2, hHs]
          have hs : ((-1 : ZMod (p^2))^(k+1)) * (-1)^(k+1) = 1 := by
            rw [← mul_pow]; simp
          generalize (-1 : ZMod (p^2))^(k+1) = s at hs ⊢
          generalize ((k+1 : ℕ) : ZMod (p^2)) = m at hk1 ⊢
          generalize u (k+1) = v at hk1 ⊢
          generalize H k = h
          linear_combination (m * (1 - x * (h + v)) * (v * (1 + x * h))^2) * hs
            + (v * (1 - x * (h+v)) * (1 + x*h)^2) * hk1
            + (v * (-(x * h^3) - x * h^2 * v - h^2 * 1 - 2 * h * v)) * hx2
        rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

      have hpp : p ∣ p^2 := dvd_pow_self p two_ne_zero
      haveI : Fact p.Prime := ⟨hp⟩
      let φ := ZMod.castHom hpp (ZMod p)
      have hxy : ∀ y : ZMod (p^2), φ y = 0 → x * y = 0 := by
        intro y hy
        haveI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hyv : ((y.val : ℕ) : ZMod (p^2)) = y := ZMod.natCast_zmod_val y
        rw [← hyv, map_natCast, ZMod.natCast_eq_zero_iff] at hy
        obtain ⟨m, hm⟩ := hy
        rw [← hyv, hm, Nat.cast_mul, ← hx, ← mul_assoc, ← pow_two, hx2, zero_mul]
      have hsq : x * (∑ k ∈ range N, u (k+1)^2) = 0 := by
        apply hxy
        rw [map_sum]
        have hφ : ∀ k ∈ range N, φ (u (k+1)^2) = (((k+1 : ℕ) : ZMod p)⁻¹)^2 := by
          intro k hk
          rw [mem_range] at hk
          rw [map_pow]
          congr 1
          apply eq_inv_of_mul_eq_one_right
          have := congrArg φ (hu (k+1) (by omega) (by omega))
          rwa [map_mul, map_natCast, map_one] at this
        rw [Finset.sum_congr rfl hφ]
        have hall : ∑ z : ZMod p, (z⁻¹)^2 = 0 := by
          rw [Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun z => (z⁻¹)^2) (fun z => z^2)
            (fun z => by simp)]
          apply FiniteField.sum_pow_lt_card_sub_one
          rw [ZMod.card]; omega
        have hr : ∑ z : ZMod p, (z⁻¹)^2 = ∑ i ∈ range p, (((i : ℕ) : ZMod p)⁻¹)^2 := by
          symm
          refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro i hi j hj h
            rw [mem_range] at hi hj
            have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
          · intro z _
            exact ⟨z.val, mem_range.2 (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
        rw [hr] at hall
        have hsplit : range p = range (N+1) := by rw [← hN]
        rw [hsplit, Finset.sum_range_succ'] at hall
        simpa using hall
      have h2 : ∀ y : ZMod (p^2), 2 * y = 0 → y = 0 := by
        intro y hy
        have : IsUnit ((2 : ℕ) : ZMod (p^2)) := by
          rw [ZMod.isUnit_iff_coprime]
          apply Nat.Coprime.pow_right
          exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
        exact this.mul_right_eq_zero.1 (by exact_mod_cast hy)
      have hH : H N = 0 := by
        apply h2
        have hrefl : ∑ k ∈ range N, u (N - 1 - k + 1) = H N :=
          Finset.sum_range_reflect (fun j => u (j+1)) N
        have : 2 * H N = ∑ k ∈ range N, (-(x * u (k+1)^2)) := by
          rw [two_mul]
          nth_rewrite 2 [← hrefl]
          simp only [H]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [mem_range] at hk
          have e : N - 1 - k + 1 = N - k := by omega
          rw [e]
          have a1 := hu (k+1) (by omega) (by omega)
          have a2 := hu (N-k) (by omega) (by omega)
          have hs : ((k+1 : ℕ) : ZMod (p^2)) + ((N-k : ℕ) : ZMod (p^2)) = x := by
            rw [hx, ← Nat.cast_add]; congr 1; omega
          generalize ((k+1 : ℕ) : ZMod (p^2)) = m at a1 hs
          generalize ((N-k : ℕ) : ZMod (p^2)) = m' at a2 hs
          generalize u (k+1) = v at a1 ⊢
          generalize u (N-k) = w at a2 ⊢
          have s1 : v + w = x * v * w := by
            linear_combination (v * w) * hs - w * a1 - v * a2
          have s2 : x * w = - (x * v) := by
            linear_combination x * s1 + (v * w) * hx2
          linear_combination s1 + v * s2
        rw [this, Finset.sum_neg_distrib, ← Finset.mul_sum, hsq, neg_zero]
      have hsum : ∀ n, (H n)^2 = 2 * (∑ k ∈ range n, u (k+1) * H k) + ∑ k ∈ range n, u (k+1)^2 := by
        intro n
        induction n with
        | zero => simp [H]
        | succ n ih =>
          rw [hHs, Finset.sum_range_succ, Finset.sum_range_succ]
          linear_combination ih
      rw [hterm, hH, zero_add]
      apply h2
      have := hsum N
      rw [hH] at this
      linear_combination (-x) * this - 3 * hsq
    rw [haT]
    have : (p : ℤ)^4 = (p:ℤ)^2 * (p:ℤ)^2 := by ring
    rw [this]
    apply mul_dvd_mul_left
    exact_mod_cast hT
  have hco : IsCoprime ((p : ℤ) - 1) ((p : ℤ)^4) :=
    IsCoprime.pow_right ⟨-1, 1, by ring⟩
  exact hco.mul_dvd h1 h4
