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
import FormalConjecturesUtil
import Blackdrome.Statements.OEIS_A015134_4

open Function Finset OeisA015134

namespace Sol

def f (m : ℕ) (p : ZMod m × ZMod m) : ZMod m × ZMod m := (p.2, p.1 + p.2)

lemma f_inj (m : ℕ) : Injective (f m) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  rw [add_right_cancel h2]

theorem count {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (hf : Injective f)
    (key : α → ℕ) (hk : Injective key) (N : ℕ) (hN : Fintype.card α ≤ N) :
    ((univ.filter fun x => ∀ k < N, key x ≤ key (f^[k] x)).card : ℚ)
      = ∑ x, (1 : ℚ) / minimalPeriod f x := by
  classical
  have hper : ∀ x, x ∈ periodicPts f := fun x => hf.mem_periodicPts x
  have hpos : ∀ x, 0 < minimalPeriod f x := fun x => minimalPeriod_pos_of_mem_periodicPts (hper x)
  set O : α → Finset α := fun x => (range (minimalPeriod f x)).image (fun k => f^[k] x) with hO
  have memO : ∀ x y, y ∈ O x ↔ ∃ k, f^[k] x = y := by
    intro x y
    simp only [hO, mem_image, mem_range]
    constructor
    · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      refine ⟨k % minimalPeriod f x, Nat.mod_lt _ (hpos x), ?_⟩
      rw [iterate_mod_minimalPeriod_eq]; exact h
  have cardO : ∀ x, (O x).card = minimalPeriod f x := by
    intro x
    simp only [hO]
    rw [card_image_of_injOn, card_range]
    rw [coe_range]
    exact iterate_injOn_Iio_minimalPeriod
  have symm : ∀ x y, y ∈ O x → x ∈ O y := by
    intro x y h
    obtain ⟨k, rfl⟩ := (memO _ _).1 h
    rw [memO]
    refine ⟨minimalPeriod f x * (k+1) - k, ?_⟩
    rw [← iterate_add_apply]
    have h1 : k ≤ minimalPeriod f x * (k+1) := by
      have := Nat.le_mul_of_pos_left (k+1) (hpos x)
      omega
    rw [Nat.sub_add_cancel h1]
    exact (isPeriodicPt_minimalPeriod f x).mul_const (k+1)
  have trans : ∀ x y z, y ∈ O x → z ∈ O y → z ∈ O x := by
    intro x y z h1 h2
    obtain ⟨k, rfl⟩ := (memO _ _).1 h1
    obtain ⟨l, rfl⟩ := (memO _ _).1 h2
    rw [memO]
    exact ⟨l + k, iterate_add_apply _ _ _ _⟩
  have self : ∀ x, x ∈ O x := fun x => (memO _ _).2 ⟨0, rfl⟩
  have same : ∀ x y, y ∈ O x → O y = O x := by
    intro x y h
    ext z
    exact ⟨fun hz => trans _ _ _ h hz, fun hz => trans _ _ _ (symm _ _ h) hz⟩
  set M := univ.filter fun x => ∀ k < N, key x ≤ key (f^[k] x) with hM
  have minM : ∀ m ∈ M, ∀ y ∈ O m, key m ≤ key y := by
    intro m hm y hy
    simp only [hO, mem_image, mem_range] at hy
    obtain ⟨k, hk', rfl⟩ := hy
    have : minimalPeriod f m ≤ N := by
      rw [← cardO]; exact le_trans (card_le_univ _) hN
    exact (mem_filter.1 hm).2 k (lt_of_lt_of_le hk' this)
  have cover : (univ : Finset α) = M.biUnion O := by
    ext x
    simp only [mem_univ, mem_biUnion, true_iff]
    obtain ⟨m, hm, hmin⟩ := exists_min_image (O x) key ⟨x, self x⟩
    refine ⟨m, ?_, symm _ _ hm⟩
    rw [hM, mem_filter]
    refine ⟨mem_univ _, fun k _ => hmin _ ?_⟩
    exact trans _ _ _ hm ((memO _ _).2 ⟨k, rfl⟩)
  have disj : (M : Set α).PairwiseDisjoint O := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro z hza hzb
    apply hab
    have e : O a = O b := (same _ _ hza).symm.trans (same _ _ hzb)
    apply hk
    apply le_antisymm
    · exact minM a ha b (e ▸ self b)
    · exact minM b hb a (e ▸ self a)
  rw [cover, sum_biUnion disj]
  have : ∀ m ∈ M, ∑ x ∈ O m, (1 : ℚ) / minimalPeriod f x = 1 := by
    intro m _
    have : ∀ x ∈ O m, (1 : ℚ) / minimalPeriod f x = 1 / minimalPeriod f m := by
      intro x hx
      obtain ⟨k, rfl⟩ := (memO _ _).1 hx
      rw [minimalPeriod_apply_iterate (hper m)]
    rw [sum_congr rfl this, sum_const, cardO, nsmul_eq_mul]
    have : (minimalPeriod f m : ℚ) ≠ 0 := by
      exact_mod_cast (hpos m).ne'
    field_simp
  rw [sum_congr rfl this]
  simp

lemma step_iter (m : ℕ) [NeZero m] (p : ZMod m × ZMod m) (k : ℕ) :
    (step m)^[k] (p.1.val, p.2.val) = (((f m)^[k] p).1.val, ((f m)^[k] p).2.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp [step, f, ZMod.val_add]

lemma sum_val (m : ℕ) [NeZero m] (g : ℕ → ℕ) :
    ∑ x ∈ range m, g x = ∑ u : ZMod m, g u.val := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact (Fin.sum_univ_eq_sum_range g (m+1)).symm

lemma a_eq (m : ℕ) [NeZero m] : (a m : ℚ) = ∑ p, (1 : ℚ) / minimalPeriod (f m) p := by
  have key_inj : Injective (fun p : ZMod m × ZMod m => p.1.val * m + p.2.val) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only at h
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h2 : b.val = d.val := by
      have := congrArg (· % m) h
      simpa [Nat.mul_add_mod', Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h1 : a.val = c.val := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)
    rw [ZMod.val_injective m h1, ZMod.val_injective m h2]
  rw [← count (f m) (f_inj m) _ key_inj (m*m) (by simp)]
  congr 1
  have e1 : a m = ∑ x ∈ range m, ∑ y ∈ range m,
      if (∀ k < m * m, x * m + y ≤ ((step m)^[k] (x, y)).1 * m + ((step m)^[k] (x, y)).2)
      then 1 else 0 := by
    unfold a
    rw [List.length_flatMap]
    change ∑ x ∈ range m, _ = _
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter]
    rfl
  rw [e1, card_filter, Fintype.sum_prod_type, sum_val]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_val]
  refine sum_congr rfl fun v _ => ?_
  have := step_iter m (u, v)
  simp only at this
  simp only [this]

abbrev M (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0,1;1,1]

lemma M_sq (R : Type*) [CommRing R] : M R * M R = M R + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

lemma M_pow (k : ℕ) : ∃ c d : ℤ, ∀ (R : Type) [CommRing R],
    M R ^ k = (c : R) • 1 + (d : R) • M R := by
  induction k with
  | zero => exact ⟨1, 0, fun R _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, d, h⟩ := ih
    refine ⟨d, c + d, fun R _ => ?_⟩
    rw [pow_succ, h R, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, M_sq]
    push_cast
    module

lemma f_iter (m : ℕ) (p : ZMod m × ZMod m) (k : ℕ) :
    ![((f m)^[k] p).1, ((f m)^[k] p).2] = (M (ZMod m) ^ k).mulVec ![p.1, p.2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    ext i
    fin_cases i <;> simp [f, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mod3 : ∀ a b x y : ZMod 3, a * x + b * y = 0 → b * x + (a + b) * y = 0 →
    (x ≠ 0 ∨ y ≠ 0) → a = 0 ∧ b = 0 := by decide

lemma prim (x y : ℤ) (hxy : ¬ ((3:ℤ) ∣ x ∧ (3:ℤ) ∣ y)) (N : ℕ) :
    ∀ a b : ℤ, (3:ℤ)^N ∣ a * x + b * y → (3:ℤ)^N ∣ b * x + (a+b) * y →
      (3:ℤ)^N ∣ a ∧ (3:ℤ)^N ∣ b := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro a b h1 h2
    have d3 : ∀ z : ℤ, (z : ZMod 3) = 0 ↔ (3:ℤ) ∣ z := fun z =>
      ZMod.intCast_zmod_eq_zero_iff_dvd z 3
    have h3 : (3:ℤ) ∣ (3:ℤ)^(N+1) := dvd_pow_self _ (by omega)
    have e1 := (d3 _).2 (h3.trans h1)
    have e2 := (d3 _).2 (h3.trans h2)
    push_cast at e1 e2
    have := mod3 _ _ _ _ e1 e2 (by
      rw [Ne, Ne, d3, d3]; tauto)
    rw [d3, d3] at this
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := this
    have k1 : (3:ℤ)^N ∣ a' * x + b' * y := by
      rw [pow_succ'] at h1
      refine (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).1 ?_
      have q : 3 * (a' * x + b' * y) = 3 * a' * x + 3 * b' * y := by ring
      rw [q]; exact h1
    have k2 : (3:ℤ)^N ∣ b' * x + (a'+b') * y := by
      rw [pow_succ'] at h2
      refine (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).1 ?_
      have q : 3 * (b' * x + (a'+b') * y) = 3 * b' * x + (3 * a' + 3 * b') * y := by ring
      rw [q]; exact h2
    obtain ⟨r1, r2⟩ := ih a' b' k1 k2
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ r1, mul_dvd_mul_left _ r2⟩

lemma lift (j : ℕ) : ∃ B C : Matrix (Fin 2) (Fin 2) ℤ,
    M ℤ ^ (8 * 3^j) = 1 + (3:ℤ)^(j+1) • B ∧ B = !![4,7;7,11] + (3:ℤ) • C := by
  induction j with
  | zero =>
    refine ⟨!![4,7;7,11], 0, ?_, by simp⟩
    decide
  | succ j ih =>
    obtain ⟨B, C, h, hB⟩ := ih
    refine ⟨B + (3:ℤ)^(j+1) • B^2 + (3:ℤ)^(2*j+1) • B^3,
      C + (3:ℤ)^j • B^2 + (3:ℤ)^(2*j) • B^3, ?_, ?_⟩
    · have : 8 * 3^(j+1) = (8 * 3^j) * 3 := by ring
      rw [this, pow_mul, h]
      have expand : ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
          (1 + X)^3 = 1 + (3:ℤ) • X + (3:ℤ) • X^2 + X^3 := by
        intro X
        simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_one]
        module
      have e1 : (3:ℤ) * 3^(j+1) = 3^(j+1+1) := by ring
      have e2 : (3:ℤ) * (3^(j+1))^2 = 3^(j+1+1) * 3^(j+1) := by ring
      have e3 : ((3:ℤ)^(j+1))^3 = 3^(j+1+1) * 3^(2*j+1) := by ring
      rw [expand, smul_pow, smul_pow]
      simp only [smul_add, smul_smul, add_assoc]
      rw [e1, e2, e3]
      rfl
    · conv_lhs => arg 1; arg 1; rw [hB]
      rw [← hB]
      have e : B = !![4,7;7,11] + (3:ℤ) • C := hB
      have p1 : (3:ℤ)^(j+1) = 3 * 3^j := by ring
      have p2 : (3:ℤ)^(2*j+1) = 3 * 3^(2*j) := by ring
      rw [p1, p2, mul_smul, mul_smul]
      conv_lhs => arg 1; arg 1; rw [e]
      module

lemma M_map (R : Type) [CommRing R] (k : ℕ) :
    (Int.castRingHom R).mapMatrix (M ℤ ^ k) = M R ^ k := by
  rw [map_pow]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M]

lemma order (n : ℕ) : orderOf (M (ZMod (3^(n+1)))) = 8 * 3^n := by
  have cast0 : ((3 : ℤ)^(n+1) : ZMod (3^(n+1))) = 0 := by
    have := ZMod.natCast_self (3^(n+1))
    push_cast at this ⊢; exact this
  have h1 : M (ZMod (3^(n+1))) ^ (8 * 3^n) = 1 := by
    obtain ⟨B, C, h, _⟩ := lift n
    rw [← M_map, h, map_add, map_one]
    have : (Int.castRingHom (ZMod (3^(n+1)))).mapMatrix ((3:ℤ)^(n+1) • B) = 0 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, map_pow, Matrix.zero_apply]
      rw [show (Int.castRingHom (ZMod (3^(n+1)))) 3 = ((3:ℤ) : ZMod (3^(n+1))) from rfl, cast0,
        zero_mul]
    rw [this, add_zero]
  have h8 : 8 ∣ orderOf (M (ZMod (3^(n+1)))) := by
    have hd : 3 ∣ 3^(n+1) := dvd_pow_self _ (by omega)
    let φ := (ZMod.castHom hd (ZMod 3)).mapMatrix (m := Fin 2)
    have hφ : φ (M (ZMod (3^(n+1)))) = M (ZMod 3) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [φ, M, ZMod.cast_one hd]
    have h3 : orderOf (M (ZMod 3)) = 2^3 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply orderOf_eq_prime_pow
      · decide
      · decide
    have := orderOf_map_dvd φ.toMonoidHom (M (ZMod (3^(n+1))))
    change orderOf (φ _) ∣ _ at this
    rw [hφ, h3] at this
    exact this
  have hdvd := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨t, ht⟩ := h8
  rw [ht] at hdvd ⊢
  have htd : t ∣ 3^n := (Nat.mul_dvd_mul_iff_left (by norm_num)).1 hdvd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 htd
  rcases Nat.lt_or_ge i n with hlt | hge
  swap
  · rw [le_antisymm hi hge]
  exfalso
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  have h2 : M (ZMod (3^(j+1+1))) ^ (8 * 3^j) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [ht]
    exact Nat.mul_dvd_mul_left 8 (pow_dvd_pow 3 (by omega))
  obtain ⟨B, C, h, hB⟩ := lift j
  rw [← M_map, h, map_add, map_one, add_eq_left] at h2
  have h00 := congrFun (congrFun h2 0) 0
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, eq_intCast] at h00
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h00
  push_cast at h00
  rw [pow_succ (3:ℤ) (j+1)] at h00
  have h4 := (mul_dvd_mul_iff_left (pow_ne_zero (j+1) (by norm_num : (3:ℤ) ≠ 0))).1 h00
  rw [hB] at h4
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h4
  have h5 : (!![4,7;7,11] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 4 := rfl
  rw [h5] at h4
  omega

lemma period_prim (n : ℕ) (v : ZMod (3^(n+1)) × ZMod (3^(n+1)))
    (hv : ¬ (3 ∣ v.1.val ∧ 3 ∣ v.2.val)) : minimalPeriod (f (3^(n+1))) v = 8 * 3^n := by
  rw [← order n, orderOf]
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  rw [isPeriodicPt_mul_iff_pow_eq_one]
  constructor
  · intro h
    obtain ⟨c, d, hcd⟩ := M_pow k
    have hi := f_iter (3^(n+1)) v k
    rw [h.eq, hcd] at hi
    have e0 := congrFun hi 0
    have e1 := congrFun hi 1
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply] at e0 e1
    have hz : ∀ z : ℤ, (z : ZMod (3^(n+1))) = 0 ↔ (3:ℤ)^(n+1) ∣ z := by
      intro z
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
    have hx : (((v.1.val : ℤ)) : ZMod (3^(n+1))) = v.1 := by simp
    have hy : (((v.2.val : ℤ)) : ZMod (3^(n+1))) = v.2 := by simp
    have := prim (v.1.val) (v.2.val) (by exact_mod_cast hv) (n+1) (c-1) d (by
      rw [← hz]; push_cast [-ZMod.natCast_val]; simp only [Int.cast_natCast] at hx hy
      rw [hx, hy]; linear_combination -e0) (by
      rw [← hz]; push_cast [-ZMod.natCast_val]; simp only [Int.cast_natCast] at hx hy
      rw [hx, hy]; linear_combination -e1)
    rw [← hz, ← hz] at this
    obtain ⟨t1, t2⟩ := this
    push_cast at t1
    rw [sub_eq_zero] at t1
    rw [hcd, t1, t2]
    simp
  · intro h
    have hi := f_iter (3^(n+1)) v k
    rw [h, Matrix.one_mulVec] at hi
    have e0 := congrFun hi 0
    have e1 := congrFun hi 1
    simp at e0 e1
    exact Prod.ext e0 e1

def ι (n : ℕ) (x : ZMod (3^n)) : ZMod (3^(n+1)) := ((3 * x.val : ℕ) : ZMod (3^(n+1)))

lemma ι_val (n : ℕ) (x : ZMod (3^n)) : (ι n x).val = 3 * x.val := by
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt x
  rw [pow_succ']; omega

lemma ι_inj (n : ℕ) : Injective (ι n) := by
  intro a b h
  have := congrArg ZMod.val h
  rw [ι_val, ι_val] at this
  exact ZMod.val_injective _ (by omega)

lemma ι_add (n : ℕ) (x y : ZMod (3^n)) : ι n (x + y) = ι n x + ι n y := by
  unfold ι
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, ← mul_add, pow_succ',
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

lemma sum3 (g : ℕ → ℚ) (n : ℕ) :
    ∑ v : ZMod (3^n) × ZMod (3^n), g (minimalPeriod (f (3^n)) v)
      = g 1 + ∑ j ∈ range n, 8 * 9^j * g (8 * 3^j) := by
  induction n with
  | zero =>
    have : Subsingleton (ZMod (3^0)) := by
      rw [pow_zero]; infer_instance
    rw [Fintype.sum_subsingleton _ (0 : ZMod (3^0) × ZMod (3^0))]
    have : minimalPeriod (f (3^0)) 0 = 1 :=
      minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
    exact (congrArg g this).trans (by simp)
  | succ n ih =>
    let J : ZMod (3^n) × ZMod (3^n) → ZMod (3^(n+1)) × ZMod (3^(n+1)) := Prod.map (ι n) (ι n)
    have Jinj : Injective J := (ι_inj n).prodMap (ι_inj n)
    have semi : Semiconj J (f (3^n)) (f (3^(n+1))) := by
      intro p
      simp [J, f, Prod.map, ι_add]
    have per : ∀ p, minimalPeriod (f (3^(n+1))) (J p) = minimalPeriod (f (3^n)) p := by
      intro p
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro k
      unfold IsPeriodicPt IsFixedPt
      rw [← (semi.iterate_right k) p]
      exact Jinj.eq_iff
    set S := univ.image J with hS
    have notin : ∀ v ∈ Sᶜ, ¬ (3 ∣ v.1.val ∧ 3 ∣ v.2.val) := by
      rintro v hv ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      apply mem_compl.1 hv
      have l1 := ZMod.val_lt v.1
      have l2 := ZMod.val_lt v.2
      have p3 : 3^(n+1) = 3 * 3^n := pow_succ' 3 n
      have hx' : x < 3^n := by omega
      have hy' : y < 3^n := by omega
      refine mem_image.2 ⟨((x : ZMod (3^n)), (y : ZMod (3^n))), mem_univ _, ?_⟩
      refine Prod.ext (ZMod.val_injective _ ?_) (ZMod.val_injective _ ?_)
      · simp only [J, Prod.map]
        rw [ι_val, ZMod.val_natCast_of_lt hx', hx]
      · simp only [J, Prod.map]
        rw [ι_val, ZMod.val_natCast_of_lt hy', hy]
    have cardS : S.card = 9^n := by
      rw [hS, card_image_of_injective _ Jinj, card_univ, Fintype.card_prod, ZMod.card,
        ← mul_pow]
      norm_num
    have cardC : (Sᶜ.card : ℚ) = 8 * 9^n := by
      have h := card_add_card_compl S
      rw [cardS, Fintype.card_prod, ZMod.card, ← mul_pow] at h
      have h' : 9^n + Sᶜ.card = 9^(n+1) := by simpa using h
      have h'' : Sᶜ.card = 8 * 9^n := by have := pow_succ 9 n; omega
      rw [h'']; push_cast; ring
    rw [← sum_add_sum_compl S, sum_range_succ, ← add_assoc, ← ih]
    congr 1
    · rw [hS, sum_image (fun a _ b _ h => Jinj h)]
      exact sum_congr rfl fun p _ => by rw [per]
    · rw [sum_congr rfl (fun v hv => by rw [period_prim n v (notin v hv)]),
        sum_const, nsmul_eq_mul, cardC]

lemma per2 : ∀ u : ZMod 2 × ZMod 2, minimalPeriod (f 2) u = if u = 0 then 1 else 3 := by
  intro u
  split_ifs with h
  · apply minimalPeriod_eq_one_iff_isFixedPt.2
    subst h
    show f 2 0 = 0
    decide
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply minimalPeriod_eq_prime
    · show (f 2)^[3] u = u
      revert u; decide
    · show ¬ f 2 u = u
      revert u; decide

noncomputable def g (L : ℕ) : ℚ := 1 / (Nat.lcm 1 L : ℕ) + 3 / (Nat.lcm 3 L : ℕ)

lemma total (n : ℕ) :
    g 1 + ∑ j ∈ range (n+1), 8 * 9^j * g (8 * 3^j) = 2 * (3^(n+1) - 1) := by
  induction n with
  | zero =>
    have a : Nat.lcm 3 8 = 24 := by decide
    norm_num [g, a]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    have a : Nat.lcm 1 (8 * 3^(n+1)) = 8 * 3^(n+1) := Nat.lcm_one_left _
    have b : Nat.lcm 3 (8 * 3^(n+1)) = 8 * 3^(n+1) :=
      Nat.lcm_eq_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) 8)
    unfold g
    rw [a, b]
    have h9 : (9:ℚ)^(n+1) = 3^(n+1) * 3^(n+1) := by rw [← mul_pow]; norm_num
    have h3 : (3:ℚ)^(n+1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h9]
    push_cast
    field_simp
    ring

end Sol

open Sol in
theorem solution : type_of% @_root_.OeisA015134.a015134_two_three_pow := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have key : (a (2 * 3^(k+1)) : ℚ) = 2 * (3^(k+1) - 1) := by
    rw [a_eq]
    have co : Nat.Coprime 2 (3^(k+1)) := Nat.Coprime.pow_right _ (by decide)
    let e := ZMod.chineseRemainder co
    let E : ZMod (2 * 3^(k+1)) × ZMod (2 * 3^(k+1)) ≃
        (ZMod 2 × ZMod 2) × (ZMod (3^(k+1)) × ZMod (3^(k+1))) :=
      (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
    have semi : Semiconj E (f (2 * 3^(k+1))) (Prod.map (f 2) (f (3^(k+1)))) := by
      rintro ⟨x, y⟩
      show ((( e y).1, (e (x+y)).1), ((e y).2, (e (x+y)).2)) = _
      rw [map_add]
      rfl
    have per : ∀ p, minimalPeriod (f (2 * 3^(k+1))) p
        = Nat.lcm (minimalPeriod (f 2) (E p).1) (minimalPeriod (f (3^(k+1))) (E p).2) := by
      intro p
      rw [← minimalPeriod_prodMap, minimalPeriod_eq_minimalPeriod_iff]
      intro j
      unfold IsPeriodicPt IsFixedPt
      rw [← (semi.iterate_right j) p]
      exact E.injective.eq_iff.symm
    simp_rw [per]
    rw [Equiv.sum_comp E (fun q => (1:ℚ) / (Nat.lcm (minimalPeriod (f 2) q.1)
      (minimalPeriod (f (3^(k+1))) q.2) : ℕ)), Fintype.sum_prod_type, sum_comm]
    have inner : ∀ v : ZMod (3^(k+1)) × ZMod (3^(k+1)),
        ∑ u : ZMod 2 × ZMod 2, (1:ℚ) / (Nat.lcm (minimalPeriod (f 2) u)
          (minimalPeriod (f (3^(k+1))) v) : ℕ) = g (minimalPeriod (f (3^(k+1))) v) := by
      intro v
      simp_rw [per2]
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod 2 × ZMod 2))]
      rw [sum_congr rfl (fun u hu => by rw [if_neg (ne_of_mem_erase hu)]), sum_const,
        card_erase_of_mem (mem_univ _), if_pos rfl]
      have : (univ : Finset (ZMod 2 × ZMod 2)).card = 4 := by decide
      rw [this, g, nsmul_eq_mul]
      push_cast
      ring
    rw [sum_congr rfl (fun v _ => inner v), sum3]
    exact total k
  have h1 : 1 ≤ 3^(k+1) := Nat.one_le_pow _ _ (by norm_num)
  have : (a (2 * 3^(k+1)) : ℚ) = ((2 * (3^(k+1) - 1) : ℕ) : ℚ) := by
    rw [key]; push_cast [Nat.cast_sub h1]; ring
  exact_mod_cast this
