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
import Blackdrome.Statements.OEIS_A222013_1

namespace OeisA222013Sol

open OeisA222013 PowerSeries

noncomputable def P (L : List ℤ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun i => ((L.getD i 0 : ℤ) : ZMod 2)

def EqN (N : ℕ) (f g : PowerSeries (ZMod 2)) : Prop := ∀ k < N, coeff k f = coeff k g

lemma EqN.rfl' {N : ℕ} {f : PowerSeries (ZMod 2)} : EqN N f f := fun _ _ => rfl

lemma EqN.symm' {N : ℕ} {f g : PowerSeries (ZMod 2)} (h : EqN N f g) : EqN N g f :=
  fun k hk => (h k hk).symm

lemma EqN.trans' {N : ℕ} {f g h : PowerSeries (ZMod 2)} (h1 : EqN N f g) (h2 : EqN N g h) :
    EqN N f h := fun k hk => (h1 k hk).trans (h2 k hk)

lemma EqN.mono {N j : ℕ} {f g : PowerSeries (ZMod 2)} (h : EqN N f g) (hj : j ≤ N) :
    EqN j f g := fun k hk => h k (by omega)

lemma EqN.mul' {N : ℕ} {f f' g g' : PowerSeries (ZMod 2)} (hf : EqN N f f') (hg : EqN N g g') :
    EqN N (f * g) (f' * g') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

lemma EqN.add' {N : ℕ} {f f' g g' : PowerSeries (ZMod 2)} (hf : EqN N f f') (hg : EqN N g g') :
    EqN N (f + g) (f' + g') := by
  intro k hk
  rw [map_add, map_add, hf k hk, hg k hk]

lemma EqN.X_mul {j : ℕ} {f g : PowerSeries (ZMod 2)} (h : EqN j f g) :
    EqN (j + 1) (X * f) (X * g) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_succ_X_mul]; exact h k (by omega)

lemma getD_map_range (N k : ℕ) (f : ℕ → ℤ) (hk : k < N) :
    ((List.range N).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

lemma cP (L : List ℤ) (j : ℕ) : ((L.getD j 0 : ℤ) : ZMod 2) = coeff j (P L) := by
  simp [P]

lemma mulcoeff (a b : List ℤ) (k : ℕ) :
    coeff k (P a * P b) =
      ((∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0 : ℤ) : ZMod 2) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  simp [P]

def e (N : ℕ) : List ℤ := (List.range N).map fun k => if k = 0 then 1 else 0

lemma P_e (N : ℕ) : EqN N (P (e N)) 1 := by
  intro k hk
  rw [← cP, e, getD_map_range _ _ _ hk, coeff_one]
  split_ifs <;> simp

lemma P_smul (N : ℕ) (a b : List ℤ) : EqN N (P (smul N a b)) (P a * P b) := by
  intro k hk
  rw [mulcoeff, ← cP, smul, getD_map_range _ _ _ hk]

lemma P_spow (N : ℕ) (A : List ℤ) (n : ℕ) : EqN N (P (spow N A n)) (P A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P_e N
  | succ n ih =>
    rw [pow_succ]
    exact (P_smul N _ _).trans' (ih.mul' EqN.rfl')

def sinvF (d : List ℤ) (r : List ℤ) (k : ℕ) : List ℤ :=
  r ++ [if k = 0 then 1 else -(∑ j ∈ Finset.range k, d.getD (j + 1) 0 * r.getD (k - 1 - j) 0)]

lemma sinv_aux (d : List ℤ) (hd : d.getD 0 0 = 1) : ∀ k,
    ((List.range k).foldl (sinvF d) []).length = k ∧
    ∀ i < k, ∑ j ∈ Finset.range (i + 1),
      ((List.range k).foldl (sinvF d) []).getD j 0 * d.getD (i - j) 0 = if i = 0 then 1 else 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize hr : (List.range k).foldl (sinvF d) [] = r at ih ⊢
    obtain ⟨hl, hs⟩ := ih
    have g1 : ∀ j < k, (sinvF d r k).getD j 0 = r.getD j 0 := by
      intro j hj
      unfold sinvF
      rw [List.getD_append _ _ _ _ (by omega)]
    have g2 : (sinvF d r k).getD k 0 =
        if k = 0 then 1 else -(∑ j ∈ Finset.range k, d.getD (j + 1) 0 * r.getD (k - 1 - j) 0) := by
      unfold sinvF
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]
    refine ⟨by simp [sinvF, hl], ?_⟩
    intro i hi
    rcases Nat.lt_or_ge i k with h | h
    · rw [← hs i h]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [g1 j (by omega)]
    · have hik : i = k := by omega
      subst hik
      rw [Finset.sum_range_succ, g2, Nat.sub_self, hd]
      have hsum : ∑ x ∈ Finset.range i, (sinvF d r i).getD x 0 * d.getD (i - x) 0 =
          ∑ j ∈ Finset.range i, d.getD (j + 1) 0 * r.getD (i - 1 - j) 0 := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [g1 _ (by omega), mul_comm]
        congr 2
        omega
      rw [hsum]
      split_ifs with h0
      · subst h0; simp
      · ring

lemma sinv_eq (N : ℕ) (d : List ℤ) (hd : d.getD 0 0 = 1) :
    EqN N (P (sinv N d) * P d) 1 := by
  intro i hi
  rw [mulcoeff]
  have := (sinv_aux d hd N).2 i hi
  unfold sinv
  rw [show (fun (r : List ℤ) k => r ++ [if k = 0 then 1 else
      -(∑ j ∈ Finset.range k, d.getD (j + 1) 0 * r.getD (k - 1 - j) 0)]) = sinvF d from rfl]
  rw [this, coeff_one]
  split_ifs <;> simp

def den (N : ℕ) (A : List ℤ) (n : ℕ) : List ℤ :=
  (List.range n).foldl (fun (d : List ℤ) k0 =>
      smul N d ((List.range N).map fun i =>
        if i = 0 then 1 else ((k0 + 1 : ℕ) : ℤ) * (spow N A (k0 + 1)).getD (i - 1) 0))
    ((List.range N).map fun i => if i = 0 then 1 else 0)

lemma step_getD (N : ℕ) (A : List ℤ) (m : ℕ) (hm : m < N) :
    (step N A).getD m 0 = ∑ n ∈ Finset.range (m + 1),
      (n.factorial : ℤ) * (smul N (spow N A (n * (n + 1) / 2)) (sinv N (den N A n))).getD (m - n) 0 := by
  unfold step
  rw [getD_map_range _ _ _ hm]
  rfl

lemma den0 (N : ℕ) (A : List ℤ) : den N A 0 = e N := rfl

lemma den1_P (N : ℕ) (A : List ℤ) : EqN N (P (den N A 1)) (1 + X * P A) := by
  have hden : den N A 1 = smul N (e N) ((List.range N).map fun i =>
        if i = 0 then 1 else ((0 + 1 : ℕ) : ℤ) * (spow N A (0 + 1)).getD (i - 1) 0) := rfl
  rw [hden]
  refine (P_smul N _ _).trans' ?_
  rw [show (1 + X * P A) = 1 * (1 + X * P A) by ring]
  refine (P_e N).mul' ?_
  intro i hi
  rw [← cP, getD_map_range _ _ _ hi]
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.cast_one, one_mul,
      Nat.add_sub_cancel, zero_add, map_add, coeff_one, coeff_succ_X_mul]
    rw [cP, P_spow N A 1 i (by omega), pow_one]

lemma den1_getD (N : ℕ) (A : List ℤ) (hN : 0 < N) : (den N A 1).getD 0 0 = 1 := by
  have hden : den N A 1 = smul N (e N) ((List.range N).map fun i =>
        if i = 0 then 1 else ((0 + 1 : ℕ) : ℤ) * (spow N A (0 + 1)).getD (i - 1) 0) := rfl
  rw [hden, smul, getD_map_range _ _ _ hN]
  simp [e, hN]

lemma e_getD (N : ℕ) (hN : 0 < N) : (e N).getD 0 0 = 1 := by
  rw [e, getD_map_range _ _ _ hN]; simp

lemma u_inv (N : ℕ) (A : List ℤ) (hN : 0 < N) :
    EqN N (P (sinv N (den N A 1)) * (1 + X * P A)) 1 :=
  (EqN.rfl'.mul' (den1_P N A).symm').trans' (sinv_eq N _ (den1_getD N A hN))

lemma u0 (N : ℕ) (hN : 0 < N) : EqN N (P (sinv N (e N))) 1 := by
  have h := sinv_eq N (e N) (e_getD N hN)
  have h2 : EqN N (P (sinv N (e N)) * P (e N)) (P (sinv N (e N)) * 1) :=
    EqN.rfl'.mul' (P_e N)
  rw [mul_one] at h2
  exact h2.symm'.trans' h

lemma fact_cast (n : ℕ) : (((n + 2).factorial : ℕ) : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_factorial (by norm_num) (by omega)

lemma P_step (N : ℕ) (A : List ℤ) :
    EqN N (P (step N A)) (1 + X * (P A * P (sinv N (den N A 1)))) := by
  intro m hm
  have hN : 0 < N := by omega
  rw [← cP, step_getD N A m hm]
  push_cast
  cases m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.sub_self, map_add, coeff_one, if_true, coeff_zero_X_mul, add_zero]
    rw [cP, P_smul N _ _ 0 hm, den0]
    have := (((P_spow N A 0).mul' (u0 N hN))) 0 hm
    rw [this]
    simp
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [Finset.sum_eq_zero (fun n _ => by
      rw [show n + 1 + 1 = n + 2 by ring]; push_cast; rw [fact_cast, zero_mul])]
    simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.add_sub_cancel, map_add, coeff_one, coeff_succ_X_mul,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    rw [cP, cP, P_smul N _ _ k (by omega), P_smul N _ _ (k + 1) hm, den0]
    have h0 := (((P_spow N A 0).mul' (u0 N hN))) (k + 1) hm
    have h1 := (((P_spow N A (1 * (1 + 1) / 2)).mul' (EqN.rfl' (f := P (sinv N (den N A 1)))))) k (by omega)
    rw [h0]
    norm_num at h1 ⊢
    rw [h1]

open Classical in
noncomputable def b (m : ℕ) : ZMod 2 := if ∃ k, m + 1 = 2 ^ k then 1 else 0

noncomputable def c : PowerSeries (ZMod 2) := PowerSeries.mk b

lemma b_sq (m : ℕ) : b m * b m = b m := by
  unfold b; split_ifs <;> simp

lemma pair_even (g : ℕ → ZMod 2) (q : ℕ) (hg : ∀ i < 2 * q, g i = g (2 * q - 1 - i)) :
    ∑ i ∈ Finset.range (2 * q), g i = 0 := by
  rw [show 2 * q = q + q by ring, Finset.sum_range_add]
  have : ∑ i ∈ Finset.range q, g (q + i) = ∑ i ∈ Finset.range q, g i := by
    refine (Finset.sum_range_reflect (fun i => g (q + i)) q).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_range] at hi
    rw [hg i (by omega)]; congr 1; omega
  rw [this]
  generalize ∑ i ∈ Finset.range q, g i = x
  revert x; decide

lemma pair_odd (g : ℕ → ZMod 2) (q : ℕ) (hg : ∀ i < 2 * q + 1, g i = g (2 * q - i)) :
    ∑ i ∈ Finset.range (2 * q + 1), g i = g q := by
  rw [show 2 * q + 1 = q + (q + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have : ∑ i ∈ Finset.range q, g (q + (i + 1)) = ∑ i ∈ Finset.range q, g i := by
    refine (Finset.sum_range_reflect (fun i => g (q + (i + 1))) q).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_range] at hi
    rw [hg i (by omega)]; congr 1; omega
  rw [this, add_zero]
  generalize ∑ i ∈ Finset.range q, g i = x
  generalize g q = y
  revert x y; decide

lemma b_odd (q : ℕ) : b (2 * q + 1) = b q := by
  unfold b
  have : (∃ k, 2 * q + 1 + 1 = 2 ^ k) ↔ (∃ k, q + 1 = 2 ^ k) := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [pow_succ]; omega⟩
  by_cases h : ∃ k, q + 1 = 2 ^ k
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

lemma b_even (q : ℕ) : b (2 * q + 2) = 0 := by
  unfold b
  rw [if_neg]
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk
  | succ k => rw [pow_succ] at hk; omega

lemma c_eq : 1 + X * (c * c) = c := by
  ext m
  cases m with
  | zero =>
    simp [c, b]
    exact ⟨0, rfl⟩
  | succ k =>
    rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [c, coeff_mk]
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hp := pair_odd (fun i => b i * b (2 * q - i)) q (by
        intro i hi; beta_reduce; rw [mul_comm]; congr 2; omega)
      beta_reduce at hp
      rw [Nat.succ_eq_add_one, hp, show 2 * q - q = q by omega, b_sq, b_odd]
    · have hp := pair_even (fun i => b i * b (2 * q + 1 - i)) (q + 1) (by
        intro i hi; beta_reduce; rw [mul_comm]; congr 2 <;> omega)
      beta_reduce at hp
      rw [Nat.succ_eq_add_one, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, hp,
        show 2 * (q + 1) = 2 * q + 2 by ring, b_even]

lemma c_inv : c * (1 + X * c) = 1 := by
  have h2 : ∀ y : PowerSeries (ZMod 2), y + y = 0 := by
    intro y; ext n; rw [map_add, map_zero]
    generalize coeff n y = x; revert x; decide
  calc c * (1 + X * c) = c + X * (c * c) := by ring
    _ = (1 + X * (c * c)) + X * (c * c) := by rw [c_eq]
    _ = 1 := by rw [add_assoc, h2, add_zero]

lemma step_fix (N j : ℕ) (A : List ℤ) (hj : j < N) (h : EqN j (P A) c) :
    EqN (j + 1) (P (step N A)) c := by
  have hN : 0 < N := by omega
  set u := P (sinv N (den N A 1))
  have hu := u_inv N A hN
  have h1 : EqN (j + 1) (1 + X * P A) (1 + X * c) := EqN.rfl'.add' h.X_mul
  have hu' : EqN (j + 1) (u * (1 + X * c)) 1 :=
    (EqN.rfl'.mul' h1).symm'.trans' (hu.mono (by omega))
  have hueq : u = c * (u * (1 + X * c)) := by
    calc u = u * (c * (1 + X * c)) := by rw [c_inv, mul_one]
      _ = c * (u * (1 + X * c)) := by ring
  have huc : EqN (j + 1) u c := by
    rw [hueq]
    have := (EqN.rfl' (f := c)).mul' hu'
    rw [mul_one] at this
    exact this
  refine ((P_step N A).mono (by omega)).trans' ?_
  rw [← c_eq]
  exact EqN.rfl'.add' (h.mul' (huc.mono (by omega))).X_mul

lemma iter (N : ℕ) : ∀ j ≤ N, EqN j (P ((step N)^[j] (e N))) c := by
  intro j
  induction j with
  | zero => intro _ k hk; omega
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    exact step_fix N j _ (by omega) (ih (by omega))

lemma main (n : ℕ) : ((a n : ℤ) : ZMod 2) = b n := by
  have h := iter (n + 1) (n + 1) le_rfl n (by omega)
  have : a n = ((step (n + 1))^[n + 1] (e (n + 1))).getD n 0 := rfl
  rw [this, cP, h, c, coeff_mk]

end OeisA222013Sol

open OeisA222013Sol in
theorem solution : type_of% @_root_.OeisA222013.odd_iff := by
  intro n
  have h := main n
  have key : OeisA222013.a n % 2 = 1 ↔ ((OeisA222013.a n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
    rw [ZMod.intCast_eq_intCast_iff']
    norm_num
  rw [key, h]
  unfold b
  split_ifs with hh
  · simp [hh]
  · simp only [Int.cast_one]
    constructor
    · intro h0; exact absurd h0 (by decide)
    · intro h1; exact absurd h1 hh
