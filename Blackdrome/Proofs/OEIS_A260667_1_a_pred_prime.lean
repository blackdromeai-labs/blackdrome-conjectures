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
import Blackdrome.Statements.OEIS_A260667_1

open Finset OeisA260667

namespace BdrA

def c (x j : ℕ) : ℕ := x.choose j * (x + j).choose j

lemma S_ext (k x N : ℕ) (h : k + 1 ≤ N) : S k x = ∑ j ∈ range N, k.choose j * c x j := by
  unfold S c
  simp only [← mul_assoc]
  apply sum_subset (range_mono h)
  intro j _ hj
  rw [mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega : k < j)]
  simp

lemma c_rec (x j : ℕ) :
    ((j:ℤ)+1)^2 * c x (j+1) = ((x:ℤ) - j) * (x + j + 1) * c x j := by
  have h1 : (x.choose (j+1) : ℤ) * (j+1) = x.choose j * ((x:ℤ) - j) := by
    rcases le_or_gt j x with h | h
    · have := Nat.choose_succ_right_eq x j
      have := congrArg (fun n : ℕ => (n:ℤ)) this
      push_cast [Nat.cast_sub h] at this
      exact this
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : x < j+1)]
      simp
  have h2 : ((x+(j+1)).choose (j+1) : ℤ) * (j+1) = ((x:ℤ)+j+1) * (x+j).choose j := by
    have := Nat.add_one_mul_choose_eq (x+j) j
    have := congrArg (fun n : ℕ => (n:ℤ)) this
    push_cast at this
    rw [← add_assoc]
    linarith
  unfold c
  push_cast
  linear_combination ((x+(j+1)).choose (j+1) : ℤ) * (j+1) * h1 + (x.choose j : ℤ) * ((x:ℤ)-j) * h2

lemma D_eq (k x : ℕ) : (S (k+1) x : ℤ) - S k x = ∑ j ∈ range (k+1), (k.choose j : ℤ) * c x (j+1) := by
  rw [S_ext (k+1) x (k+2) le_rfl, S_ext k x (k+2) (by omega)]
  push_cast
  rw [← sum_sub_distrib, sum_range_succ' _ (k+1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, sub_self, add_zero]
  apply sum_congr rfl
  intro j _
  rw [Nat.choose_succ_succ']
  push_cast
  ring

lemma T_eq (k x : ℕ) : ∑ m ∈ range (k+1), (S m x : ℤ)
    = ∑ j ∈ range (k+1), ((k+1).choose (j+1) : ℤ) * c x j := by
  have : ∀ m ∈ range (k+1), (S m x : ℤ) = ∑ j ∈ range (k+1), (m.choose j : ℤ) * c x j := by
    intro m hm
    rw [mem_range] at hm
    rw [S_ext m x (k+1) (by omega)]
    push_cast; rfl
  rw [sum_congr rfl this, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  congr 1
  have h := Nat.sum_range_add_choose
  have : ∀ n, ∑ m ∈ range n, m.choose j = n.choose (j+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' n j, add_comm]
  exact_mod_cast this (k+1)

lemma recur (k x : ℕ) : ((k:ℤ)+1)^2 * ((S (k+1) x : ℤ) - S k x)
    = (x:ℤ) * (x+1) * ∑ m ∈ range (k+1), (S m x : ℤ) := by
  rw [D_eq, T_eq, mul_sum, mul_sum]
  have e : ∀ j ∈ range (k+1), (x:ℤ) * (x+1) * (((k+1).choose (j+1) : ℤ) * c x j)
      = ((k:ℤ)+1) * ((j+1) * k.choose j * c x (j+1))
        + ((k:ℤ)+1) * ((j:ℤ) * k.choose j * c x j) := by
    intro j _
    have h1 : ((k+1).choose (j+1) : ℤ) * (j+1) = ((k:ℤ)+1) * k.choose j := by
      have := congrArg (fun n : ℕ => (n:ℤ)) (Nat.add_one_mul_choose_eq k j)
      push_cast at this
      linarith
    have h2 := c_rec x j
    linear_combination (-((k+1).choose (j+1) : ℤ)) * h2
      + (((j:ℤ)+1) * c x (j+1) + j * c x j) * h1
  rw [sum_congr rfl e, sum_add_distrib]
  have shift : ∑ j ∈ range (k+1), ((k:ℤ)+1) * ((j:ℤ) * k.choose j * c x j)
      = ∑ j ∈ range (k+1), ((k:ℤ)+1) * (((k:ℤ) - j) * k.choose j * c x (j+1)) := by
    rw [sum_range_succ' _ k, sum_range_succ _ k]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_self]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq k j)
    push_cast [Nat.cast_sub hj.le] at this
    push_cast
    linear_combination ((k:ℤ)+1) * (c x (j+1) : ℤ) * this
  rw [shift, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma main_id (x m : ℕ) : ∑ k ∈ range (m+1), (2*(k:ℤ)+1) * (S k x : ℤ)^2
    + (x:ℤ)*(x+1) * (∑ k ∈ range (m+1), (S k x : ℤ)) * (∑ k ∈ range m, (S k x : ℤ))
    = ((m:ℤ)+1)^2 * (S m x : ℤ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have r := recur m x
    rw [sum_range_succ _ (m+1)]
    rw [sum_range_succ (fun k => (S k x : ℤ)) (m+1)]
    have hT : ∑ k ∈ range (m+1), (S k x : ℤ)
        = ∑ k ∈ range m, (S k x : ℤ) + S m x := sum_range_succ _ _
    push_cast
    linear_combination ih
      - ((S (m+1) x : ℤ) + S m x) * r
      + ((x:ℤ)*(x+1) * ∑ k ∈ range (m+1), (S k x : ℤ)) * hT

section
variable (p : ℕ)

def v (i : ℕ) : ZMod (p^3) := (i : ZMod (p^3))⁻¹
def H (i : ℕ) : ZMod (p^3) := ∑ m ∈ range i, v p (m+1)

lemma p3 : (p : ZMod (p^3))^3 = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _

variable {p}

lemma hv (hp : p.Prime) {i : ℕ} (h0 : 0 < i) (h : i < p) : (i : ZMod (p^3)) * v p i = 1 := by
  apply ZMod.coe_mul_inv_eq_one
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

lemma binom (hp : p.Prime) (i : ℕ) (h : i < p) :
    (p : ZMod (p^3)) * ((-1)^i * ((p-1).choose i : ZMod (p^3)))
      = p - (p : ZMod (p^3))^2 * H p i := by
  induction i with
  | zero => simp [H]
  | succ i ih =>
    have ih := ih (by omega)
    have hi := hv hp (Nat.succ_pos i) h
    have := congrArg (fun n : ℕ => (n : ZMod (p^3))) (Nat.choose_succ_right_eq (p-1) i)
    have e : p - 1 - i = p - (i+1) := by omega
    simp only [e, Nat.cast_mul, Nat.cast_sub h.le] at this
    have key : ((p-1).choose (i+1) : ZMod (p^3))
        = (p-1).choose i * ((p : ZMod (p^3)) * v p (i+1) - 1) := by
      linear_combination (v p (i+1)) * this - ((p-1).choose (i+1) : ZMod (p^3)) * hi
        - ((p-1).choose i : ZMod (p^3)) * hi
    have hH : H p (i+1) = H p i + v p (i+1) := sum_range_succ _ _
    rw [key, hH, pow_succ (-1 : ZMod (p^3)) i]
    linear_combination (1 - (p : ZMod (p^3)) * v p (i+1)) * ih + H p i * v p (i+1) * p3 p

lemma cval (hp : p.Prime) (j : ℕ) (h : j + 1 < p) :
    (c (p-1) (j+1) : ZMod (p^3))
      = (-1)^(j+1) * p * (v p (j+1) - p * v p (j+1)^2) := by
  have step : ∀ j, j + 1 < p → (c (p-1) (j+1) : ZMod (p^3))
      = v p (j+1)^2 * (((p : ZMod (p^3)) - (j+1)) * (p + j) * c (p-1) j) := by
    intro j h
    have hi := hv hp (Nat.succ_pos j) h
    have := congrArg (fun z : ℤ => (z : ZMod (p^3))) (c_rec (p-1) j)
    have hp1 : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub hp1] at this
    push_cast at hi
    linear_combination (v p (j+1))^2 * this
      - (c (p-1) (j+1) : ZMod (p^3)) * (((j:ZMod (p^3))+1) * v p (j+1) + 1) * hi
  induction j with
  | zero =>
    have h1 : v p 1 = 1 := by
      have := hv hp (i := 1) one_pos (by omega)
      simpa using this
    rw [step 0 h]
    simp [c, h1]
    ring
  | succ j ih =>
    have ih := ih (by omega)
    have hj := hv hp (Nat.succ_pos j) (by omega : j+1 < p)
    have hk := hv hp (Nat.succ_pos (j+1)) h
    have A : ((p : ZMod (p^3)) + (j+1 : ℕ)) * c (p-1) (j+1) = (-1)^(j+1) * p := by
      rw [ih]
      linear_combination ((-1)^(j+1) * (p : ZMod (p^3)) * (1 - p * v p (j+1))) * hj
        - (-1)^(j+1) * v p (j+1)^2 * p3 p
    rw [step (j+1) h]
    rw [mul_assoc ((p : ZMod (p^3)) - _), A, pow_succ (-1 : ZMod (p^3)) (j+1)]
    push_cast at hk ⊢
    linear_combination (-(v p (j+1+1)) * (-1)^(j+1) * (p : ZMod (p^3))) * hk

lemma sq_sum (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ZMod (p^3))^2 * ∑ m ∈ range (p-1), v p (m+1)^2 = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p^3 := dvd_pow_self p (by norm_num)
  set s := ∑ m ∈ range (p-1), v p (m+1)^2 with hs
  have h0 : ZMod.castHom hd (ZMod p) s = 0 := by
    rw [hs, map_sum]
    have e : ∀ m ∈ range (p-1), ZMod.castHom hd (ZMod p) (v p (m+1)^2)
        = (((m+1 : ℕ) : ZMod p)⁻¹)^2 := by
      intro m hm
      rw [mem_range] at hm
      have := congrArg (ZMod.castHom hd (ZMod p))
        (hv hp (Nat.succ_pos m) (by omega : m+1 < p))
      rw [map_mul, map_natCast, map_one] at this
      rw [map_pow, eq_inv_of_mul_eq_one_right this]
    rw [sum_congr rfl e]
    have full : ∑ x : ZMod p, (x⁻¹)^2 = 0 := by
      have : ∑ x : ZMod p, (x⁻¹)^2 = ∑ x : ZMod p, x^2 :=
        Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun x => by simp)
      rw [this]
      apply FiniteField.sum_pow_lt_card_sub_one
      rw [ZMod.card]; omega
    have conv : ∑ x : ZMod p, (x⁻¹)^2 = ∑ i ∈ range p, (((i : ℕ) : ZMod p)⁻¹)^2 := by
      symm
      refine sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt (mem_range.1 ha),
          ZMod.val_natCast_of_lt (mem_range.1 hb)] at this
      · intro b _
        exact ⟨b.val, mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    rw [conv] at full
    have ep : p = (p-1)+1 := by omega
    have := sum_range_succ' (fun i : ℕ => (((i : ℕ) : ZMod p)⁻¹)^2) (p-1)
    rw [← ep, full] at this
    simpa using this.symm
  have : p ∣ s.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← map_natCast (ZMod.castHom hd (ZMod p)), ZMod.natCast_zmod_val]
    exact h0
  obtain ⟨t, ht⟩ := this
  have : s = (p : ZMod (p^3)) * t := by
    haveI : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
  rw [this]
  linear_combination (t : ZMod (p^3)) * p3 p

lemma two_unit (hp : p.Prime) (h5 : 5 ≤ p) {z : ZMod (p^3)} (h : 2 * z = 0) : z = 0 := by
  have := hv hp (i := 2) (by norm_num) (by omega)
  push_cast at this
  linear_combination v p 2 * h - z * this

lemma wolst (hp : p.Prime) (h5 : 5 ≤ p) : (p : ZMod (p^3)) * H p (p-1) = 0 := by
  apply two_unit hp h5
  have refl : H p (p-1) = ∑ m ∈ range (p-1), v p (p - (m+1)) := by
    unfold H
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro m hm
    rw [mem_range] at hm
    congr 1; omega
  have pair : ∀ m ∈ range (p-1), (p : ZMod (p^3)) * (v p (m+1) + v p (p - (m+1)))
      = -((p : ZMod (p^3))^2 * v p (m+1)^2) := by
    intro m hm
    rw [mem_range] at hm
    have h1 := hv hp (Nat.succ_pos m) (by omega : m+1 < p)
    have h2 := hv hp (i := p - (m+1)) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : m+1 ≤ p)] at h2
    set a := v p (m+1)
    set b := v p (p - (m+1))
    set k : ZMod (p^3) := ((m+1 : ℕ) : ZMod (p^3))
    have e1 : a + b = p * a * b := by
      linear_combination (-b) * h1 - a * h2
    have e2 : (p : ZMod (p^3)) * b = -(p * a) + p^2 * a * b := by
      linear_combination (p : ZMod (p^3)) * e1
    linear_combination (p : ZMod (p^3)) * e1 + ((p : ZMod (p^3)) * a) * e2
      + a^2 * b * p3 p
  have := sum_congr rfl pair
  rw [← mul_sum, sum_add_distrib, ← refl, sum_neg_distrib, ← mul_sum, sq_sum hp h5, neg_zero] at this
  unfold H at this ⊢
  linear_combination this

lemma harm (n : ℕ) : 2 * ∑ m ∈ range n, H p (m+1) * v p (m+1)
    = H p n ^ 2 + ∑ m ∈ range n, v p (m+1)^2 := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have hH : H p (n+1) = H p n + v p (n+1) := sum_range_succ _ _
    rw [sum_range_succ, sum_range_succ (fun m => v p (m+1)^2), mul_add, ih, hH]
    ring

lemma S_top (hp : p.Prime) (h5 : 5 ≤ p) : (S (p-1) (p-1) : ZMod (p^3)) = 1 := by
  rw [S_ext (p-1) (p-1) ((p-1)+1) le_rfl]
  push_cast
  rw [sum_range_succ']
  have e : ∀ m ∈ range (p-1),
      ((p-1).choose (m+1) : ZMod (p^3)) * (c (p-1) (m+1) : ZMod (p^3))
      = (p : ZMod (p^3)) * v p (m+1) - (p : ZMod (p^3))^2 * v p (m+1)^2
        - (p : ZMod (p^3))^2 * (H p (m+1) * v p (m+1)) := by
    intro m hm
    rw [mem_range] at hm
    have hb := binom hp (m+1) (by omega)
    rw [cval hp m (by omega)]
    linear_combination (v p (m+1) - p * v p (m+1)^2) * hb
      + H p (m+1) * v p (m+1)^2 * p3 p
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have w := wolst hp h5
  have s2 := sq_sum hp h5
  have hs : (p : ZMod (p^3))^2 * ∑ m ∈ range (p-1), H p (m+1) * v p (m+1) = 0 := by
    apply two_unit hp h5
    linear_combination (p : ZMod (p^3))^2 * harm (p := p) (p-1) + s2
      + (p : ZMod (p^3)) * H p (p-1) * w
  have w' : (p : ZMod (p^3)) * ∑ m ∈ range (p-1), v p (m+1) = 0 := w
  rw [w', s2, hs]
  simp [c]

lemma D_val (hp : p.Prime) (h5 : 5 ≤ p) :
    ((p : ZMod (p^3)) - 1) * ∑ j ∈ range (p-1), ((p-2).choose j : ZMod (p^3)) * c (p-1) (j+1)
      = -(p : ZMod (p^3)) := by
  rw [mul_sum]
  have e : ∀ j ∈ range (p-1),
      ((p : ZMod (p^3)) - 1) * (((p-2).choose j : ZMod (p^3)) * c (p-1) (j+1))
      = (p : ZMod (p^3)) * ((-1)^(j+1) * ((p-1).choose (j+1) : ZMod (p^3)))
        - (p : ZMod (p^3))^2 * v p (j+1) := by
    intro j hj
    rw [mem_range] at hj
    have hb := binom hp (j+1) (by omega)
    have hi := hv hp (Nat.succ_pos j) (by omega : j+1 < p)
    have h1 := congrArg (fun n : ℕ => (n : ZMod (p^3))) (Nat.add_one_mul_choose_eq (p-2) j)
    have e1 : p - 2 + 1 = p - 1 := by omega
    simp only [e1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
    rw [cval hp j (by omega)]
    have hb2 : (p : ZMod (p^3))^2 * ((-1)^(j+1) * ((p-1).choose (j+1) : ZMod (p^3)))
        = (p : ZMod (p^3))^2 := by
      linear_combination (p : ZMod (p^3)) * hb - H p (j+1) * p3 p
    set s : ZMod (p^3) := (-1)^(j+1)
    set a := v p (j+1)
    set B : ZMod (p^3) := ((p-1).choose (j+1) : ZMod (p^3))
    linear_combination (s * p * (a - p * a^2)) * h1
      + ((p : ZMod (p^3)) * (s * B) * (1 - p * a)) * hi - a * hb2
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have w : (p : ZMod (p^3)) * ∑ m ∈ range (p-1), v p (m+1) = 0 := wolst hp h5
  have alt : ∑ j ∈ range (p-1), (-1 : ZMod (p^3))^(j+1) * ((p-1).choose (j+1) : ZMod (p^3))
      = -1 := by
    have h := Int.alternating_sum_range_choose_of_ne (n := p-1) (by omega)
    have h := congrArg (fun z : ℤ => (z : ZMod (p^3))) h
    push_cast at h
    rw [sum_range_succ'] at h
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    linear_combination h
  rw [alt]
  linear_combination (-(p : ZMod (p^3))) * w

end

end BdrA

open BdrA in
theorem solution : type_of% @_root_.OeisA260667.a_pred_prime := by
  intro p hp h5
  set n := p - 1 with hn
  set m := p - 2 with hm
  have hnm : n = m + 1 := by omega
  have hpn : (p:ℤ) = (n:ℤ) + 1 := by omega
  have r := recur m n
  have id := main_id n m
  rw [← hnm] at r id
  have hnm' : (m:ℤ) + 1 = n := by omega
  rw [hnm'] at r id
  rw [← hpn] at r id
  set T : ℤ := ∑ k ∈ range n, (S k n : ℤ) with hT
  set D : ℤ := (S n n : ℤ) - S m n with hD
  have hn0 : (n:ℤ) ≠ 0 := by omega
  have r' : (n:ℤ) * D = p * T := by
    apply mul_left_cancel₀ hn0
    linear_combination r
  have hdvd : (p:ℤ) ∣ D := by
    have : (p:ℤ) ∣ (n:ℤ) * D := ⟨T, r'⟩
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this with h | h
    · have := Int.le_of_dvd (by omega) h
      omega
    · exact h
  obtain ⟨U, hU⟩ := hdvd
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hTU : T = n * U := by
    apply mul_left_cancel₀ hp0
    rw [← r', hU]; ring
  have hTm : ∑ k ∈ range m, (S k n : ℤ) = T - S m n := by
    rw [hT, hnm, sum_range_succ]; ring
  rw [hTm] at id
  set Q : ℤ := (S m n : ℤ)^2 + p * U * S m n - p * n * U^2 with hQ
  have hsum : ∑ k ∈ range n, (2*(k:ℤ)+1) * (S k n : ℤ)^2 = (n:ℤ)^2 * Q := by
    rw [hTU] at id
    rw [hQ]
    linear_combination id
  have haQ : (a n : ℤ) = Q := by
    unfold a
    rw [Int.natCast_ediv]
    push_cast
    rw [hsum]
    exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ hn0)
  have hQ1 : (Q : ZMod (p^3)) = 1 := by
    have s1 : (S n n : ZMod (p^3)) = 1 := S_top hp h5
    have dv : ((p : ZMod (p^3)) - 1) * (D : ZMod (p^3)) = -(p : ZMod (p^3)) := by
      have h := D_eq m n
      rw [← hnm, ← hD] at h
      rw [h]
      push_cast
      have := D_val hp h5
      rw [← hn, ← hm, ← hnm] at *
      exact this
    have hS : (S m n : ZMod (p^3)) = 1 - (D : ZMod (p^3)) := by
      rw [hD]; push_cast; rw [s1]; ring
    have hU' : (D : ZMod (p^3)) = p * (U : ZMod (p^3)) := by
      rw [hU]; push_cast; ring
    have hnc : (n : ZMod (p^3)) = p - 1 := by
      rw [hn, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hQ]
    push_cast
    rw [hS, hnc]
    linear_combination (-(1 - (D:ZMod (p^3))) + ((p:ZMod (p^3))-1) * U - 1) * hU'
      - (U : ZMod (p^3)) * dv
  rw [← ZMod.natCast_eq_natCast_iff]
  have : ((a n : ℤ) : ZMod (p^3)) = 1 := by rw [haQ]; exact hQ1
  simpa using this
