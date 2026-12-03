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
public import Blackdrome.Statements.OEIS_A397591_1
import Blackdrome.Statements.OEIS_A397591_1

open PowerSeries Finset OeisA397591

namespace Sol
noncomputable section

lemma low {R : Type*} [CommRing R] (k : ℕ) (D U : PowerSeries R) (h : X ^ k ∣ D) :
    coeff k (D * U) = coeff k D * constantCoeff U := by
  obtain ⟨E, rfl⟩ := h
  have h1 := coeff_X_pow_mul (E * U) k 0
  have h2 := coeff_X_pow_mul E k 0
  rw [zero_add] at h1 h2
  rw [mul_assoc, h1, h2]
  simp

lemma powdiff (k m : ℕ) (hk : 0 < k) (U V : PowerSeries ℤ) (hU : constantCoeff U = 1)
    (hV : constantCoeff V = 1) (h : X ^ k ∣ U - V) :
    coeff k (U ^ m) - coeff k (V ^ m) = (m : ℤ) * (coeff k U - coeff k V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : U ^ (m+1) - V ^ (m+1) = (U ^ m - V ^ m) * U + (U - V) * V ^ m := by ring
    have hd : X ^ k ∣ U ^ m - V ^ m := h.trans (sub_dvd_pow_sub_pow U V m)
    have := congrArg (coeff k) e
    rw [map_sub, map_add, low k _ _ hd, low k _ _ h] at this
    rw [this, map_sub, map_sub, ih, hU, map_pow, hV]
    push_cast; ring

lemma deriv_id (F : PowerSeries ℤ) (m k : ℕ) :
    coeff (k+1) (F^m) * ((k:ℤ)+1) = (m:ℤ) * coeff k (F^(m-1) * d⁄dX ℤ F) := by
  have h := coeff_derivative (F^m) k
  rw [derivative_pow, mul_assoc] at h
  rw [← h, ← map_natCast (C (R := ℤ)) m, coeff_C_mul]

lemma miller (B : PowerSeries ℤ) (e k : ℕ) (hB : constantCoeff B = 1) :
    (∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i B * coeff (k + 1 - i) (B^e))
      = ((k+1 : ℕ) : ℤ) * coeff (k+1) (B^e) := by
  set Q := B^e with hQ
  have key : B * d⁄dX ℤ Q = (e : PowerSeries ℤ) * (d⁄dX ℤ B * Q) := by
    rw [hQ, derivative_pow]
    rcases e with _ | e
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have h := congrArg (coeff k) key
  rw [← map_natCast (C (R := ℤ)) e, coeff_C_mul, coeff_mul, mul_comm (d⁄dX ℤ B), coeff_mul] at h
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i B * coeff j (d⁄dX ℤ Q)),
    ← Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff (Prod.swap (i,j)).1 Q * coeff (Prod.swap (i,j)).2 (d⁄dX ℤ B))] at h
  simp only [Prod.swap_prod_mk, coeff_derivative] at h
  have hIcc : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 (k+1), f i = ∑ i ∈ range (k+1), f (i+1) := by
    intro f
    rw [range_eq_Ico, Finset.sum_Ico_add' f 0 (k+1) 1]
    rfl
  have split : (∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i B * coeff (k + 1 - i) Q)
      = (∑ i ∈ Finset.Icc 1 (k + 1), (e:ℤ) * (i * coeff i B * coeff (k+1-i) Q))
        - ∑ i ∈ Finset.Icc 1 (k + 1), ((k+1-i : ℕ):ℤ) * coeff i B * coeff (k+1-i) Q := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  have s1 : (∑ i ∈ Finset.Icc 1 (k + 1), (e:ℤ) * (i * coeff i B * coeff (k+1-i) Q))
      = (e:ℤ) * ∑ x ∈ range (k+1), coeff (k - x) Q * (coeff (x + 1) B * ((x:ℤ) + 1)) := by
    rw [hIcc, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]; push_cast; ring
  have s2 : (∑ i ∈ Finset.Icc 1 (k + 1), ((k+1-i : ℕ):ℤ) * coeff i B * coeff (k+1-i) Q)
      + ((k+1 : ℕ):ℤ) * coeff (k+1) Q
      = ∑ x ∈ range (k+1), coeff x B * (coeff (k - x + 1) Q * (((k - x : ℕ):ℤ) + 1)) := by
    have t : ∑ x ∈ range (k+1), coeff x B * (coeff (k - x + 1) Q * (((k - x : ℕ):ℤ) + 1))
        = ∑ x ∈ range (k+2), ((k+1-x : ℕ):ℤ) * coeff x B * coeff (k+1-x) Q := by
      rw [sum_range_succ _ (k+1), Nat.sub_self]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have : k + 1 - i = k - i + 1 := by have := mem_range.1 hi; omega
      rw [this]; push_cast; ring
    rw [t, sum_range_succ' _ (k+1), hIcc]
    simp [hB]
  rw [split, s1, ← h, ← s2]; ring

def S (L : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => L.getD i 0

lemma powList_eq (B : List ℤ) (e : ℕ) (hB : B.getD 0 0 = 1) (d : ℕ) :
    powList B e d = (List.range (d+1)).map (fun j => coeff j (S B ^ e)) := by
  have h0 : constantCoeff (S B) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp only [S, coeff_mk]; exact hB
  induction d with
  | zero => simp [powList, h0]
  | succ d ih =>
    have hs : powList B e (d+1) = powList B e d ++ [(∑ i ∈ Finset.Icc 1 (d + 1),
      (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0 * (powList B e d).getD (d + 1 - i) 0)
      / ((d + 1 : ℕ) : ℤ)] := by
      unfold powList
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hs, ih, List.range_succ (n := d+1), List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have : (∑ i ∈ Finset.Icc 1 (d + 1),
      (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
        ((List.range (d+1)).map (fun j => coeff j (S B ^ e))).getD (d + 1 - i) 0)
        = ((d+1 : ℕ) : ℤ) * coeff (d+1) (S B ^ e) := by
      rw [← miller (S B) e d h0]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.1 hi
      have hlt : d + 1 - i < d + 1 := by omega
      congr 1
      · simp [S]
      · simp [List.getD_eq_getElem?_getD, hlt]
    rw [this, Int.mul_ediv_cancel_left]
    positivity

def L (n : ℕ) : List ℤ := (step^[n - 1]) [0, 1]

lemma L_succ (n : ℕ) (hn : 1 ≤ n) : L (n+1) = step (L n) := by
  unfold L
  have : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [this, Function.iterate_succ_apply']

lemma step_form (M : List ℤ) : ∃ v, step M = M ++ [v] := ⟨_, rfl⟩

lemma L_len (n : ℕ) (hn : 1 ≤ n) : (L n).length = n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨v, hv⟩ := step_form (L n)
    rw [L_succ n hn, hv]; simp [ih]

lemma L_get (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j ≤ n) : (L n).getD j 0 = a j := by
  induction n, hn using Nat.le_induction with
  | base =>
    interval_cases j
    · decide +kernel
    · exact a_1.symm ▸ rfl
  | succ n hn ih =>
    rcases Nat.lt_or_ge j (n+1) with h | h
    · obtain ⟨v, hv⟩ := step_form (L n)
      rw [L_succ n hn, hv, List.getD_append _ _ _ _ (by rw [L_len n hn]; omega)]
      exact ih (by omega)
    · have : j = n+1 := by omega
      subst this; rfl

def F : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else -a n

lemma F0 : constantCoeff F = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [F]

lemma cond (k : ℕ) (hk : 2 ≤ k) :
    ∑ j ∈ range (k+1), ((k+1 : ℕ):ℤ) ^ (k - j) * coeff j (F ^ (k+1)) = 0 := by
  set M := L (k-1) with hM
  have hlen : M.length = k := by rw [hM, L_len _ (by omega)]; omega
  set B : List ℤ := 1 :: ((M.drop 1).map (fun x => -x) ++ [0]) with hBdef
  have hB0 : B.getD 0 0 = 1 := rfl
  have hV : constantCoeff (S B) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp only [S, coeff_mk]; exact hB0
  have hlow : ∀ i < k, coeff i F = coeff i (S B) := by
    intro i hi
    rcases i with _ | i
    · simp only [F, S, coeff_mk, if_true]; exact hB0.symm
    · have h1 : i < ((M.drop 1).map (fun x => -x)).length := by simp [hlen]; omega
      have h2 := L_get (k-1) (by omega) (i+1) (by omega)
      rw [← hM, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h2
      simp only [Option.getD_some] at h2
      simp only [F, S, coeff_mk, Nat.succ_ne_zero, if_false, hBdef, List.getD_cons_succ]
      rw [List.getD_append _ _ _ _ h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      simp [← h2, Nat.add_comm]
  have hBk : coeff k (S B) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, k = i + 1 := ⟨k-1, by omega⟩
    have h1 : ((M.drop 1).map (fun x => -x)).length = i := by simp [hlen]; omega
    simp only [S, coeff_mk, hBdef]
    rw [hi, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), h1]
    simp
  have hdvd : X ^ k ∣ F - S B := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, hlow i hi, sub_self]
  have hpl : ∀ j < k, coeff j (F ^ (k+1)) = coeff j (S B ^ (k+1)) := by
    intro j hj
    have : X ^ k ∣ F ^ (k+1) - S B ^ (k+1) := hdvd.trans (sub_dvd_pow_sub_pow _ _ _)
    have := X_pow_dvd_iff.1 this j hj
    rwa [map_sub, sub_eq_zero] at this
  have htop := powdiff k (k+1) (by omega) F (S B) F0 hV hdvd
  have hak : coeff k F = - a k := by
    simp [F, show k ≠ 0 by omega]
  rw [hBk, hak, sub_zero] at htop
  set c := ∑ j ∈ range (k+1), ((k+1 : ℕ):ℤ) ^ (k - j) * coeff j (S B ^ (k+1)) with hc
  have hstep : a k = c / ((k+1 : ℕ):ℤ) := by
    have e1 : a k = (step M).getD k 0 := by
      have : L k = step M := by
        have h := L_succ (k-1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at h
      rw [← this, L_get k (by omega) k le_rfl]
    rw [e1]
    unfold step
    simp only [hlen]
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [← hBdef, powList_eq B (k+1) hB0 k]
    have := mem_range.1 hj
    simp [List.getD_eq_getElem?_getD, this]
  have hdiv : ((k+1 : ℕ):ℤ) ∣ c := by
    rw [hc]
    refine Finset.dvd_sum fun j hj => ?_
    rcases Nat.lt_or_ge j k with h | h
    · exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    · have : j = k := by have := mem_range.1 hj; omega
      subst this
      rw [Nat.sub_self, pow_zero, one_mul]
      have d := deriv_id (S B) (j+1) (j-1)
      rw [show j - 1 + 1 = j by omega] at d
      have e : (((j-1 : ℕ)):ℤ) + 1 = j := by omega
      rw [e] at d
      have : ((j+1 : ℕ):ℤ) ∣ coeff j (S B ^ (j+1)) * (j:ℤ) := ⟨_, d⟩
      refine IsCoprime.dvd_of_dvd_mul_right ?_ this
      exact ⟨1, -1, by push_cast; ring⟩
  have hsum : ∑ j ∈ range (k+1), ((k+1 : ℕ):ℤ) ^ (k - j) * coeff j (F ^ (k+1))
      = c - ((k+1 : ℕ):ℤ) * a k := by
    rw [hc, sum_range_succ, sum_range_succ, Nat.sub_self, pow_zero, one_mul, one_mul]
    rw [sum_congr rfl (fun j hj => by rw [hpl j (mem_range.1 hj)])]
    have : coeff k (F^(k+1)) = coeff k (S B ^ (k+1)) - ((k+1 : ℕ):ℤ) * a k := by
      linear_combination htop
    rw [this]; ring
  rw [hsum, hstep, Int.mul_ediv_cancel' hdiv, sub_self]

abbrev φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
def G : PowerSeries (ZMod 2) := PowerSeries.map φ F
def P : PowerSeries (ZMod 2) := PowerSeries.mk fun n => coeff (2*n) G
def Q : PowerSeries (ZMod 2) := PowerSeries.mk fun n => coeff (2*n+1) G

lemma sqc (f : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff m (f^2) = if 2 ∣ m then coeff (m/2) f else 0 := by
  set p := trunc (m+1) f with hp
  have hd : X ^ (m+1) ∣ f - (p : PowerSeries (ZMod 2)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, Polynomial.coeff_coe, hp, coeff_trunc, if_pos hi, sub_self]
  have h := X_pow_dvd_iff.1 (hd.trans (sub_dvd_pow_sub_pow _ _ 2)) m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [h, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand two_pos]
  split
  · rw [hp, coeff_trunc, if_pos (by omega)]
  · rfl

lemma c_even (f : PowerSeries (ZMod 2)) (n : ℕ) : coeff (2*n) (f^2) = coeff n f := by
  rw [sqc, if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left n two_pos]

lemma c_odd (f : PowerSeries (ZMod 2)) (n : ℕ) : coeff (2*n+1) (f^2) = 0 := by
  rw [sqc, if_neg (by omega)]

lemma split2 (f g h : PowerSeries (ZMod 2)) (e : h = f^2 + X * g^2) (n : ℕ) :
    coeff (2*n) h = coeff n f ∧ coeff (2*n+1) h = coeff n g := by
  subst e
  constructor
  · rcases n with _ | n
    · have := c_even f 0
      simp only [mul_zero] at this ⊢
      rw [map_add, this]; simp
    · rw [map_add, c_even, show 2*(n+1) = (2*n+1)+1 by ring, coeff_succ_X_mul, c_odd, add_zero]
  · rw [map_add, c_odd, coeff_succ_X_mul, c_even, zero_add]

lemma G_split : G = P^2 + X * Q^2 := by
  ext m
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [(split2 P Q _ rfl n).1]; simp [P]
  · rw [(split2 P Q _ rfl n).2]; simp [Q]

lemma two0 : (2 : PowerSeries (ZMod 2)) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (C (R := ZMod 2)) 2, this, map_zero]

lemma G_deriv : d⁄dX (ZMod 2) G = Q^2 := by
  rw [G_split, map_add, Derivation.leibniz, derivative_pow, derivative_pow, derivative_X]
  simp only [smul_eq_mul, Nat.cast_ofNat, two0]
  ring

lemma G0 : constantCoeff G = 1 := by
  rw [G, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, F0, map_one]

lemma vanish (H : PowerSeries (ZMod 2)) (h : ∀ k, coeff k (H * G^k) = 0) : H = 0 := by
  ext k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have := h k
    rw [low k H (G^k) (X_pow_dvd_iff.2 ih), map_pow, G0, one_pow, mul_one] at this
    exact this

lemma red (H : PowerSeries (ZMod 2)) (k : ℕ) : coeff (2*k) (H^2 * G^(2*k)) = coeff k (H * G^k) := by
  rw [← c_even (H * G^k) k]; congr 1; ring

lemma red' (A H K : PowerSeries (ZMod 2)) (e : A = H^2 + X * K^2) (k : ℕ) :
    coeff (2*k) (A * G^(2*k)) = coeff k (H * G^k) := by
  have : A * G^(2*k) = (H * G^k)^2 + X * (K * G^k)^2 := by rw [e]; ring
  exact (split2 _ _ _ this k).1

lemma cond_all (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ range n, (n:ℤ) ^ (n-1 - j) * coeff j (F ^ n) = 0 := by
  have := cond (n-1) (by omega)
  rwa [show n - 1 + 1 = n by omega] at this

lemma Gd : PowerSeries.map φ (d⁄dX ℤ F) = d⁄dX (ZMod 2) G := by
  ext i; simp [G, coeff_derivative]

lemma G_PQ : G + P * Q = 0 := by
  apply vanish
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have p : constantCoeff P = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, P, coeff_mk, mul_zero, coeff_zero_eq_constantCoeff_apply, G0]
    have q : constantCoeff Q = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, Q, coeff_mk, G, coeff_map]
      simp [F, show a 1 = 1 from a_1]
    rw [pow_zero, mul_one, map_add, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, map_mul, G0, p, q]
    decide
  set n := 2*k+2 with hn
  have h := cond_all n (by omega)
  rw [show n = (2*k) + 1 + 1 by omega, sum_range_succ, sum_range_succ] at h
  rw [show 2 * k + 1 + 1 = n by omega] at h
  rw [show n - 1 - (2*k+1) = 0 by omega, show n - 1 - (2*k) = 1 by omega, pow_zero, pow_one, one_mul] at h
  have hrest : ∑ j ∈ range (2*k), (n:ℤ) ^ (n-1 - j) * coeff j (F ^ n)
      = (n:ℤ) * ∑ j ∈ range (2*k), (n:ℤ) * ((n:ℤ) ^ (n-3 - j) * coeff j (F ^ n)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show n - 1 - j = (n-3-j) + 2 by omega]; ring
  have d := deriv_id F n (2*k)
  set c1 := coeff (2*k+1) (F^n) with hc1
  set D := coeff (2*k) (F^(n-1) * d⁄dX ℤ F) with hD
  set R := ∑ j ∈ range (2*k), (n:ℤ) * ((n:ℤ) ^ (n-3 - j) * coeff j (F ^ n)) with hR
  have hn0 : (n:ℤ) ≠ 0 := by omega
  have key : D + ((2*k+1 : ℕ):ℤ) * (coeff (2*k) (F^n) + R) = 0 := by
    apply mul_left_cancel₀ hn0
    rw [mul_zero]
    push_cast at d ⊢
    linear_combination ((2*(k:ℤ))+1) * h - d - ((2*(k:ℤ))+1) * hrest
  have hRz : φ R = 0 := by
    rw [hR, map_sum]
    refine sum_eq_zero fun j _ => ?_
    have : φ (n:ℤ) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; omega
    rw [map_mul, this, zero_mul]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have key2 := congrArg φ key
  rw [map_add, map_mul, map_add, hRz, add_zero, map_zero] at key2
  have hodd : φ ((2*k+1 : ℕ):ℤ) = 1 := by
    simp [h2]
  rw [hodd, one_mul, hD] at key2
  have m1 : φ (coeff (2*k) (F^(n-1) * d⁄dX ℤ F)) = coeff (2*k) (G^(n-1) * d⁄dX (ZMod 2) G) := by
    rw [← coeff_map, map_mul (PowerSeries.map φ), map_pow (PowerSeries.map φ), Gd]
    rfl
  have m2 : φ (coeff (2*k) (F^n)) = coeff (2*k) (G^n) := by
    rw [← coeff_map, map_pow (PowerSeries.map φ)]; rfl
  rw [m1, m2, ← map_add] at key2
  have alg : G^(n-1) * d⁄dX (ZMod 2) G + G^n = (G * Q^2 + G^2) * G^(2*k) := by
    rw [show n - 1 = 2*k+1 by omega, hn, G_deriv]; ring
  rw [alg] at key2
  have dec2 : G * Q^2 + G^2 = (G + P*Q)^2 + X * (Q^2)^2 := by
    have e1 : G * Q^2 = P^2*Q^2 + X * Q^4 := by rw [G_split]; ring
    linear_combination e1 - (G*P*Q) * two0
  rwa [red' _ _ _ dec2] at key2

lemma eq2 : (P + X*Q) * G = (1 + X) * P^2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have inv : ((1 - X : PowerSeries (ZMod 2))) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact mk_one_mul_one_sub_eq_one _

  set E : PowerSeries (ZMod 2) := (P + X * Q) * PowerSeries.mk 1 with hE

  set W : PowerSeries (ZMod 2) := P^2 * G⁻¹ with hW
  have hGi : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [G0]; exact one_ne_zero)
  have hWG : W * G = G - X * d⁄dX (ZMod 2) G := by
    have : G - X * d⁄dX (ZMod 2) G = P^2 := by
      rw [G_deriv]; nth_rewrite 1 [G_split]; ring
    rw [this, hW, mul_assoc, mul_comm G⁻¹, hGi, mul_one]
  have : E - W = 0 := by
    apply vanish
    intro k
    rw [sub_mul, map_sub, sub_eq_zero]
    rcases k with _ | k
    · have g1 : coeff 0 G = 1 := by rw [coeff_zero_eq_constantCoeff_apply, G0]
      simp [hE, hW, P, g1, G0, constantCoeff_inv]
    · have hz : coeff (k+1) (W * G^(k+1)) = 0 := by
        have e : W * G^(k+1) = G^(k+1) - X * (G^k * d⁄dX (ZMod 2) G) := by
          rw [pow_succ, ← mul_assoc, mul_comm W, mul_assoc, hWG]; ring
        have d := deriv_id F (k+1) k
        rw [Nat.add_sub_cancel] at d
        have d' : coeff (k+1) (F^(k+1)) = coeff k (F^k * d⁄dX ℤ F) := by
          have hk : ((k:ℤ)+1) ≠ 0 := by positivity
          apply mul_right_cancel₀ hk
          rw [d]; push_cast; ring
        have d2 := congrArg φ d'
        rw [← coeff_map, ← coeff_map, map_mul (PowerSeries.map φ), map_pow (PowerSeries.map φ), map_pow (PowerSeries.map φ), Gd] at d2
        rw [e, map_sub, coeff_succ_X_mul, sub_eq_zero]; exact d2
      rw [hz]
      have h := cond_all (2*(k+1)+1) (by omega)
      have h' := congrArg φ h
      rw [map_sum, map_zero] at h'
      have hn : φ ((2*(k+1)+1 : ℕ):ℤ) = 1 := by simp [h2]
      have : coeff (2*(k+1)) ((G * PowerSeries.mk 1) * G^(2*(k+1))) = 0 := by
        rw [show (G * PowerSeries.mk 1) * G^(2*(k+1)) = G^(2*(k+1)+1) * PowerSeries.mk 1 by ring, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (G^(2*(k+1)+1)) * coeff j (PowerSeries.mk 1 : PowerSeries (ZMod 2)))]
        rw [← h']
        refine sum_congr rfl fun j _ => ?_
        rw [map_mul φ, map_pow φ, hn, one_pow, one_mul, ← coeff_map, map_pow (PowerSeries.map φ), coeff_mk]
        simp [G]
      have dec : G * PowerSeries.mk 1 = E^2 + X * (Q * PowerSeries.mk 1 + P * PowerSeries.mk 1)^2 := by
        have u : (1 + X : PowerSeries (ZMod 2)) * PowerSeries.mk 1 = 1 := by
          have : (1 + X : PowerSeries (ZMod 2)) = 1 - X := by linear_combination X * two0
          rw [this, inv]

        have key : G * (1+X) = (P + X*Q)^2 + X * (Q + P)^2 := by
          rw [G_split]
          linear_combination (-(2*X*P*Q)) * two0
        have : G * PowerSeries.mk 1 = (G * (1+X)) * (PowerSeries.mk 1)^2 := by
          linear_combination (-(G * PowerSeries.mk 1)) * u
        rw [this, key, hE]; ring
      rwa [red' _ _ _ dec] at this
  have hEW : E = W := sub_eq_zero.1 this
  have u : (1 + X : PowerSeries (ZMod 2)) * PowerSeries.mk 1 = 1 := by
    have : (1 + X : PowerSeries (ZMod 2)) = 1 - X := by linear_combination X * two0
    rw [this, inv]
  have : E * G = P^2 := by
    rw [hEW, hW, mul_assoc, mul_comm G⁻¹, hGi, mul_one]
  rw [← this, hE]
  linear_combination (-((P + X*Q) * G)) * u

lemma P_eq : P = 1 + X := by
  have g1 : G = P * Q := by
    have := G_PQ
    linear_combination this - (P*Q) * two0
  have hP : P ≠ 0 := by
    intro h
    have := G0
    rw [g1, h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have e := eq2
  have : P * P^1 = P * (1+X) := by
    have e' : (P + X*Q) * (P*Q) = (1+X) * P^2 := by rw [← g1]; exact e
    have e'' : P * (P*Q + X*Q^2) = P * ((1+X)*P) := by linear_combination e'
    have c := mul_left_cancel₀ hP e''
    have s := G_split
    rw [g1] at s
    have : P^2 = (1+X)*P := by
      linear_combination c - s - (X*Q^2) * two0
    linear_combination this
  have := mul_left_cancel₀ hP this
  simpa using this

def r (n : ℕ) : Prop := ∃ i : ℕ, n + 1 = 2^i

lemma final (j : ℕ) (hj : 2 ≤ j) : coeff j Q = 1 ↔ r j ∨ r (j-1) := by
  have g1 : G = P * Q := by
    have := G_PQ
    linear_combination this - (P*Q) * two0
  have u : (1 + X : PowerSeries (ZMod 2)) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  set R : PowerSeries (ZMod 2) := Q * (1+X)⁻¹ with hR
  have hi : (1+X : PowerSeries (ZMod 2)) * (1+X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hQ : Q = (1+X) * R := by
    rw [hR]; linear_combination (-Q) * hi
  have hRe : R = 1 + X * R^2 := by
    have s := G_split
    rw [g1, P_eq, hQ] at s
    have : (1+X)^2 * R = (1+X)^2 * (1 + X * R^2) := by
      linear_combination s
    exact mul_left_cancel₀ (pow_ne_zero 2 u) this
  have hr : ∀ n, (r n → coeff n R = 1) ∧ (¬ r n → coeff n R = 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · refine ⟨fun _ => ?_, fun h => absurd ⟨0, rfl⟩ h⟩
        rw [hRe]; simp
      · have hc : coeff (n+1) R = coeff n (R^2) := by
          conv_lhs => rw [hRe]
          rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
        obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
        · rw [c_even] at hc
          have iff : r (2*m+1) ↔ r m := by
            constructor
            · rintro ⟨i, hi⟩
              rcases i with _ | i
              · simp at hi
              · exact ⟨i, by rw [pow_succ] at hi; omega⟩
            · rintro ⟨i, hi⟩
              exact ⟨i+1, by rw [pow_succ]; omega⟩
          rw [hc, iff]; exact ih m (by omega)
        · rw [c_odd] at hc
          have nr : ¬ r (2*m+1+1) := by
            rintro ⟨i, hi⟩
            rcases i with _ | i
            · simp at hi
            · rw [pow_succ] at hi; omega
          exact ⟨fun h => absurd h nr, fun _ => hc⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m+1 := ⟨j-1, by omega⟩
  have : coeff (m+1) Q = coeff (m+1) R + coeff m R := by
    rw [hQ, add_mul, one_mul, map_add, coeff_succ_X_mul]
  have excl : ¬ (r (m+1) ∧ r m) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases x with _ | x
    · simp at hx
    rcases y with _ | y
    · simp at hy; omega
    rw [pow_succ] at hx hy; omega
  rw [this, Nat.add_sub_cancel]
  by_cases h1 : r (m+1)
  · have h2 : ¬ r m := fun h => excl ⟨h1, h⟩
    rw [(hr _).1 h1, (hr _).2 h2]; simp [h1]
  · by_cases h2 : r m
    · rw [(hr _).2 h1, (hr _).1 h2]; simp [h2]
    · rw [(hr _).2 h1, (hr _).2 h2]; simp [h1, h2]

lemma par (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  rw [show (1 : ZMod 2) = ((1:ℤ):ZMod 2) by simp, ZMod.intCast_eq_intCast_iff']
  norm_num

lemma main (n : ℕ) (hn : 3 < n) :
    a n % 2 = 1 ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  have hG : ∀ m, 0 < m → coeff m G = (a m : ZMod 2) := by
    intro m hm
    simp [G, F, show m ≠ 0 by omega, ZMod.neg_eq_self_mod_two]
  rw [par, ← hG n (by omega)]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · have : coeff (2*j) G = coeff j P := by simp [P]
    have z : coeff j P = 0 := by
      rw [P_eq, map_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), add_zero]
    rw [this, z]
    constructor
    · intro h; exact absurd h zero_ne_one
    · rintro ⟨k, hk, h⟩
      obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
      have : 1 ≤ 2^i := Nat.one_le_two_pow
      rw [pow_succ] at h; omega
  · have : coeff (2*j+1) G = coeff j Q := by simp [Q]
    rw [this]
    rcases Nat.lt_or_ge j 2 with h | h
    · omega
    rw [final j h]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · refine ⟨i+1, ?_, Or.inl (by rw [pow_succ]; omega)⟩
        rcases i with _ | i
        · simp at hi; omega
        · omega
      · refine ⟨i+1, ?_, Or.inr (by rw [pow_succ]; omega)⟩
        rcases i with _ | i
        · simp at hi; omega
        · omega
    · rintro ⟨k, hk, hk'⟩
      obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
      have : 1 ≤ 2^i := Nat.one_le_two_pow
      rw [pow_succ] at hk'
      rcases hk' with e | e
      · exact Or.inl ⟨i, by omega⟩
      · exact Or.inr ⟨i, by omega⟩

end
end Sol

public theorem solution : type_of% @_root_.OeisA397591.a_odd_iff := by
  intro n hn
  exact Sol.main n hn
