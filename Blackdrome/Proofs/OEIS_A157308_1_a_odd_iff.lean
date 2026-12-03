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
public import Blackdrome.Statements.OEIS_A157308_1
import Blackdrome.Statements.OEIS_A157308_1

open PowerSeries OeisA157308

namespace Sol

lemma getD_map_range (f : ℕ → ℤ) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

lemma recip (P R : ℤ⟦X⟧) (h : P * R = 1) (h0 : coeff 0 P = 1) (d : ℕ) :
    coeff (d + 1) R = -∑ i ∈ Finset.Icc 1 (d + 1), coeff i P * coeff (d + 1 - i) R := by
  have h1 := congrArg (coeff (d + 1)) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i P * coeff j R), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h1
  have e : Finset.Ico (0 + 1) (d + 1).succ = Finset.Icc 1 (d + 1) := by
    ext x; simp
  rw [e, h0] at h1
  simp at h1
  omega

noncomputable def J : ℤ⟦X⟧ := mk F
noncomputable def I : ℤ⟦X⟧ := J.invOfUnit 1

lemma J0 : constantCoeff J = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [J, F]

lemma JI : J * I = 1 := mul_invOfUnit J 1 (by simp [J0])

lemma I0 : constantCoeff I = 1 := by
  simp [I, constantCoeff_invOfUnit]

lemma P1 : coeff 1 (X * J) = 1 := by
  rw [show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, J0]

noncomputable instance : Invertible (coeff 1 (X * J)) := invertibleOne.copy _ P1

noncomputable def w : ℤ⟦X⟧ := substInv (X * J)

lemma w0 : constantCoeff w = 0 := constantCoeff_substInv _

lemma hw : HasSubst w := HasSubst.of_constantCoeff_zero' w0

lemma wJ : w * J.subst w = X := by
  have h : (X * J).subst w = X := subst_substInv_right (X * J) (by simp)
  rwa [subst_mul hw, subst_X hw] at h

lemma IwJw : I.subst w * J.subst w = 1 := by
  rw [← subst_mul hw, mul_comm, JI, ← map_one (C (R := ℤ)), subst_C]
  simp

lemma wI : w = X * I.subst w := by
  calc w = w * (I.subst w * J.subst w) := by rw [IwJw, mul_one]
    _ = (w * J.subst w) * I.subst w := by ring
    _ = _ := by rw [wJ]

noncomputable def L (H : ℤ⟦X⟧) : ℤ⟦X⟧ := mk fun n => coeff n (H * I ^ n)

noncomputable def M (H : ℤ⟦X⟧) : ℤ⟦X⟧ := L H - H.subst w * L 1

lemma L_add (A B : ℤ⟦X⟧) : L (A + B) = L A + L B := by
  ext n; simp [L, add_mul]

lemma L_X (H : ℤ⟦X⟧) : L (X * H) = X * L (I * H) := by
  ext n
  cases n with
  | zero => simp [L]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [L, coeff_mk]
    rw [mul_assoc, coeff_succ_X_mul]
    congr 1; ring

lemma L_C (c : ℤ) : L (C c) = C c * L 1 := by
  ext n
  rw [coeff_C_mul]
  simp only [L, coeff_mk]
  rw [coeff_C_mul, one_mul]

lemma M_add (A B : ℤ⟦X⟧) : M (A + B) = M A + M B := by
  simp only [M, L_add, subst_add hw]; ring

lemma M_C (c : ℤ) : M (C c) = 0 := by
  have : (C c : ℤ⟦X⟧).subst w = C c := by
    rw [subst_C]; rfl
  unfold M
  rw [L_C c, this, sub_self]

lemma M_X (H : ℤ⟦X⟧) : M (X * H) = X * M (I * H) := by
  have : w * H.subst w = X * (I.subst w * H.subst w) := by
    conv_lhs => rw [wI]
    rw [← wI]
    conv_lhs => arg 1; rw [wI]
    ring
  simp only [M, L_X, subst_mul hw, subst_X hw, this]
  ring

lemma M_zero (n : ℕ) : ∀ H, coeff n (M H) = 0 := by
  induction n with
  | zero =>
    intro H
    rw [eq_X_mul_shift_add_const H, M_add, M_C, add_zero, M_X]
    simp
  | succ n ih =>
    intro H
    rw [eq_X_mul_shift_add_const H, M_add, M_C, add_zero, M_X, coeff_succ_X_mul, ih]

lemma L_mul (H : ℤ⟦X⟧) : L H = H.subst w * L 1 := by
  have : M H = 0 := by
    ext n; simp [M_zero n H]
  exact sub_eq_zero.mp this

lemma L_G : L (1 - X * (derivative ℤ I * J)) = 1 := by
  ext n
  cases n with
  | zero => simp [L]
  | succ n =>
    simp only [L, coeff_mk]
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_succ_X_mul]
    have e : derivative ℤ I * J * I ^ (n + 1) = I ^ n * derivative ℤ I := by
      calc derivative ℤ I * J * I ^ (n + 1) = (J * I) * (I ^ n * derivative ℤ I) := by ring
        _ = _ := by rw [JI, one_mul]
    rw [e]
    have h := coeff_derivative (I ^ (n + 1)) n
    rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, ← map_natCast (C (R := ℤ)),
      coeff_C_mul] at h
    have h2 : coeff (n + 1) (I ^ (n + 1)) = coeff n (I ^ n * derivative ℤ I) := by
      have hne : ((n : ℤ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      rw [← h]; push_cast; ring
    rw [h2]; simp

lemma lagrange (n : ℕ) : coeff n (I ^ (n + 1)) = coeff (n + 1) w * (n + 1) := by
  set D : ℤ⟦X⟧ := 1 - X * (derivative ℤ I).subst w with hD
  have h1 : D * L 1 = 1 := by
    have h := L_mul (1 - X * (derivative ℤ I * J))
    rw [L_G] at h
    have e : (1 - X * (derivative ℤ I * J)).subst w = D := by
      rw [← coe_substAlgHom hw, map_sub, map_one, map_mul, map_mul, substAlgHom_X,
        coe_substAlgHom hw, hD]
      linear_combination (-(derivative ℤ I).subst w) * wJ
    rw [e] at h; exact h.symm
  have h2 : derivative ℤ w * D = I.subst w := by
    have h := congrArg (derivative ℤ) wI
    rw [Derivation.leibniz, derivative_subst hw, derivative_X] at h
    simp only [smul_eq_mul, mul_one] at h
    rw [hD]
    linear_combination h
  have h3 : derivative ℤ w = L I := by
    rw [L_mul I, ← h2]
    linear_combination (-(derivative ℤ w)) * h1
  have h4 := congrArg (coeff n) h3
  rw [coeff_derivative] at h4
  rw [h4]
  simp only [L, coeff_mk]
  rw [pow_succ']

noncomputable def Q : ℤ⟦X⟧ := I.subst w
noncomputable def A : ℤ⟦X⟧ := J.subst w

lemma invF_eq (d : ℕ) : invF d = (List.range (d + 1)).map (fun i => coeff i I) := by
  induction d with
  | zero => simp [invF, I0]
  | succ d ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp only [invF, List.map_cons, List.map_nil]
    congr 2
    rw [recip J I JI (by simp [J0])]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [ih, getD_map_range _ (by omega)]
    simp [J]

lemma miller (e k : ℕ) :
    coeff (k + 1) (I ^ e) * ((k + 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i I * coeff (k + 1 - i) (I ^ e) := by
  have key : I * derivative ℤ (I ^ e) = C (e : ℤ) * (derivative ℤ I * I ^ e) := by
    rw [derivative_pow, map_natCast]
    cases e with
    | zero => simp
    | succ e => rw [Nat.add_sub_cancel, pow_succ]; ring
  have h := congrArg (coeff k) key
  rw [coeff_C_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i I * coeff j (derivative ℤ (I ^ e))),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (derivative ℤ I) * coeff j (I ^ e))] at h
  have eI : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 (k + 1), f i
      = ∑ i ∈ Finset.range (k + 1), f (i + 1) := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (k + 1) 1]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp
  have split : ∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i I * coeff (k + 1 - i) (I ^ e)
      = (e : ℤ) * ∑ i ∈ Finset.Icc 1 (k + 1),
            (i : ℤ) * coeff i I * coeff (k + 1 - i) (I ^ e)
        - ∑ i ∈ Finset.Icc 1 (k + 1),
            ((k + 1 - i : ℕ) : ℤ) * coeff i I * coeff (k + 1 - i) (I ^ e) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast; ring
  have s1 : ∑ i ∈ Finset.Icc 1 (k + 1), (i : ℤ) * coeff i I * coeff (k + 1 - i) (I ^ e)
      = ∑ i ∈ Finset.range k.succ, coeff i (derivative ℤ I) * coeff (k - i) (I ^ e) := by
    rw [eI]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_derivative, Nat.add_sub_add_right]
    push_cast; ring
  have s2 : ∑ i ∈ Finset.Icc 1 (k + 1),
        ((k + 1 - i : ℕ) : ℤ) * coeff i I * coeff (k + 1 - i) (I ^ e)
      = (∑ i ∈ Finset.range k.succ, coeff i I * coeff (k - i) (derivative ℤ (I ^ e)))
        - coeff (k + 1) (I ^ e) * ((k + 1 : ℕ) : ℤ) := by
    have full : ∑ i ∈ Finset.range (k + 2),
          ((k + 1 - i : ℕ) : ℤ) * coeff i I * coeff (k + 1 - i) (I ^ e)
        = ∑ i ∈ Finset.range k.succ, coeff i I * coeff (k - i) (derivative ℤ (I ^ e)) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [coeff_derivative, show k + 1 - i = (k - i) + 1 by omega]
      push_cast; ring
    rw [← full, Finset.sum_range_succ' _ (k + 1), eI]
    have : coeff 0 I = 1 := by simp [I0]
    rw [this, Nat.sub_zero]
    ring
  rw [split, s1, s2, ← h]
  ring

lemma powCoeff_eq (B : List ℤ) (e d : ℕ) (hB : ∀ i ≤ d, B.getD i 0 = coeff i I) :
    powCoeff B e d = coeff d (I ^ e) := by
  have main : ∀ m ≤ d, (List.range m).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]
      = (List.range (m + 1)).map (fun i => coeff i (I ^ e)) := by
    intro m
    induction m with
    | zero => intro _; simp [I0]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega), List.range_succ (n := m + 1),
        List.map_append]
      simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
      congr 2
      have hs : (∑ i ∈ Finset.Icc 1 (m + 1),
          (((e * i : ℕ) : ℤ) - ((m + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (m + 1)).map (fun i => coeff i (I ^ e))).getD (m + 1 - i) 0)
          = coeff (m + 1) (I ^ e) * ((m + 1 : ℕ) : ℤ) := by
        rw [miller]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        rw [hB i (by omega), getD_map_range _ (by omega)]
      rw [hs]
      exact Int.mul_ediv_cancel _ (by omega)
  unfold powCoeff
  rw [main d le_rfl, getD_map_range _ (by omega)]

lemma qList_eq (d : ℕ) : qList d = (List.range d).map (fun i => coeff i Q) := by
  unfold qList
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [powCoeff_eq _ _ _ (fun i hi => by rw [invF_eq, getD_map_range _ (by omega)]),
    lagrange]
  have : coeff (j + 1) w = coeff j Q := by
    conv_lhs => rw [wI]
    rw [coeff_succ_X_mul]; rfl
  rw [this]
  push_cast
  exact Int.mul_ediv_cancel _ (by omega)

lemma AQ : Q * A = 1 := IwJw

lemma Q0 : coeff 0 Q = 1 := by
  have h : coeff 1 w = coeff 0 Q := by
    conv_lhs => rw [wI]
    rw [show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]; rfl
  have := lagrange 0
  simp [I0] at this
  rw [← h]; omega

lemma a_eq (n : ℕ) : a n = coeff n A := by
  have main : ∀ m ≤ n, (List.range m).foldl (fun (R : List ℤ) (k : ℕ) =>
      R ++ [-∑ i ∈ Finset.Icc 1 (k + 1), (qList (n + 1)).getD i 0 * R.getD (k + 1 - i) 0]) [1]
      = (List.range (m + 1)).map (fun i => coeff i A) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : coeff 0 A = 1 := by
        have h := congrArg (coeff 0) AQ
        simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_one] at h ⊢
        have q := Q0
        rw [coeff_zero_eq_constantCoeff_apply] at q
        rwa [q, one_mul] at h
      simp [this]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega), List.range_succ (n := m + 1),
        List.map_append]
      simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
      congr 2
      rw [recip Q A AQ Q0]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [qList_eq, getD_map_range _ (by omega), getD_map_range _ (by omega)]
  unfold a aList
  simp only []
  rw [main n le_rfl, getD_map_range _ (by omega)]

def t (i : ℕ) : ℤ := (tanhList i).getD i 0

lemma len (n : ℕ) : (tanhList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tanhList, ih]

lemma stab (n i : ℕ) (h : i ≤ n) : (tanhList n).getD i 0 = t i := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [← ih (by omega)]
      simp only [tanhList]
      rw [List.getD_append _ _ _ _ (by rw [len]; omega)]
    · obtain rfl : i = n + 1 := by omega
      rfl

lemma t_rec (n : ℕ) : t (n + 1) = (if n = 0 then 1 else 0)
    - ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * t k * t (n - k) := by
  have : t (n + 1) = (if n = 0 then 1 else 0)
    - ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * (tanhList n).getD k 0
        * (tanhList n).getD (n - k) 0 := by
    unfold t
    simp only [tanhList]
    rw [List.getD_append_right _ _ _ _ (by rw [len])]
    simp [len]
  rw [this]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [stab n k (by omega), stab n (n - k) (by omega)]

lemma sum_even (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (((Nat.choose n k : ℤ) * t k * t (n - k) : ℤ) : ZMod 2) = 0 := by
  refine Finset.sum_involution (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    have e : (Nat.choose n (n - k) : ℤ) * t (n - k) * t (n - (n - k))
        = (Nat.choose n k : ℤ) * t k * t (n - k) := by
      rw [Nat.choose_symm (by omega), show n - (n - k) = k by omega]; ring
    rw [e]
    exact CharTwo.add_self_eq_zero _
  · intro k hk hne heq
    apply hne
    rw [Finset.mem_range] at hk
    have h2 : n = 2 * k := by omega
    have : 2 ∣ Nat.choose n k := by
      rw [h2]
      exact Nat.two_dvd_centralBinom_of_one_le (by omega)
    have : ((Nat.choose n k : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr this
    push_cast
    rw [this]; ring
  · intro k hk
    simp only [Finset.mem_range]; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    show n - (n - k) = k
    omega

abbrev φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

lemma J_mod : J.map φ = 1 + X := by
  ext n
  rw [coeff_map]
  match n with
  | 0 => simp [J, F]
  | 1 =>
    have : t 1 = 1 := by decide
    have : F 1 = 1 := this
    simp [J, this, coeff_one]
  | m + 2 =>
    have h : ((t (m + 2) : ℤ) : ZMod 2) = 0 := by
      rw [t_rec (m + 1), if_neg (by omega), zero_sub, Int.cast_neg, Int.cast_sum,
        sum_even (m + 1) (by omega), neg_zero]
    have : F (m + 2) = t (m + 2) := by simp [F, t]
    simp [J, this, h, coeff_one, coeff_X]

noncomputable def v : (ZMod 2)⟦X⟧ := w.map φ

lemma v0 : constantCoeff v = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, v, coeff_map, coeff_zero_eq_constantCoeff_apply, w0,
    map_zero]

lemma hv : HasSubst v := HasSubst.of_constantCoeff_zero' v0

lemma A_mod : A.map φ = 1 + v := by
  have h : A.map φ = (J.map φ).subst v := map_subst hw J
  rw [h, J_mod, subst_add hv, subst_X hv, ← map_one (C (R := ZMod 2)), subst_C]
  simp

lemma v_eq : v + v * v = X := by
  have h := congrArg (PowerSeries.map φ) wJ
  rw [map_mul, map_X] at h
  change v * A.map φ = X at h
  rw [A_mod] at h
  rw [← h]; ring

lemma zsq (x : ZMod 2) : x * x = x := by revert x; decide

lemma sq_coeff (f : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (f * f) = if n % 2 = 0 then coeff (n / 2) f else 0 := by
  rw [coeff_mul, ← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal n)
    (fun p => p.1 = p.2)]
  have off : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      coeff p.1 f * coeff p.2 f = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (coeff p.2 f)]
      exact CharTwo.add_self_eq_zero _
    · intro p hp _ heq
      rw [Finset.mem_filter] at hp
      exact hp.2 (congrArg Prod.snd heq)
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      omega
    · intro p _; simp
  rw [off, add_zero]
  split_ifs with h
  · have : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [this, Finset.sum_singleton, zsq]
  · have : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      omega
    rw [this, Finset.sum_empty]

lemma v_coeff (n : ℕ) : coeff n v = 1 ↔ ∃ k, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := congrArg (coeff n) v_eq
    rw [map_add, sq_coeff, coeff_X] at h
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [coeff_zero_eq_constantCoeff_apply, v0]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨k, hk⟩
          have := Nat.two_pow_pos k; omega
      · simp at h
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h⟩
    · rw [if_neg (show n ≠ 1 by omega)] at h
      have h' : coeff n v = if n % 2 = 0 then coeff (n / 2) v else 0 := by
        rw [CharTwo.add_eq_zero] at h; exact h
      rw [h']
      split_ifs with he
      · rw [ih (n / 2) (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k => rw [pow_succ] at hk; omega

end Sol

public theorem solution : type_of% @_root_.OeisA157308.a_odd_iff := by
  intro m
  have h1 : a m % 2 = 1 ↔ ((a m : ℤ) : ZMod 2) = 1 := by
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  have h2 : ((a m : ℤ) : ZMod 2) = coeff m (1 + Sol.v) := by
    rw [← Sol.A_mod, coeff_map, Sol.a_eq]
    rfl
  rw [h1, h2, map_add, coeff_one]
  by_cases hm : m = 0
  · subst hm
    simp [Sol.v0]
  · rw [if_neg hm, zero_add, Sol.v_coeff]
    simp [hm]
