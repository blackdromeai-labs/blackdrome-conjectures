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
import Blackdrome.Statements.OEIS_A352408_1

open PowerSeries OeisA352408

namespace Bd352

noncomputable def U : ℤ⟦X⟧ :=
  PowerSeries.mk (fun i => if i = 1 then 1 else if 2 ≤ i ∧ (i - 2) % 3 = 0 then -((cat ((i - 2) / 3) : ℕ) : ℤ) else 0)

lemma getD_range_map (L i : ℕ) (f : ℕ → ℤ) (hi : i < L) : ((List.range L).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma uSer_getD (L i : ℕ) (hi : i < L) : (uSer L).getD i 0 = coeff i U := by
  rw [uSer, getD_range_map _ _ _ hi, U, coeff_mk]

lemma mul_getD (L : ℕ) (p : List ℤ) (P : ℤ⟦X⟧) (hp : ∀ i < L, p.getD i 0 = coeff i P) :
    ∀ i < L, (mulZ L p (uSer L)).getD i 0 = coeff i (P * U) := by
  intro i hi
  rw [mulZ, getD_range_map _ _ _ hi, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P * coeff b U)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [hp j (by omega), uSer_getD L (i - j) (by omega)]

lemma fold_inv (n N k : ℕ) :
    let r := (List.range k).foldl (fun (st : List ℤ × ℤ) (j : ℕ) =>
      (mulZ (n + 2) st.1 (uSer (n + 2)), st.2 + (N.choose j : ℤ) * st.1.getD (n + 1) 0))
      ((1 : ℤ) :: List.replicate (n + 1) 0, 0)
    (∀ i < n + 2, r.1.getD i 0 = coeff i (U ^ k)) ∧
      r.2 = ∑ j ∈ Finset.range k, (N.choose j : ℤ) * coeff (n+1) (U ^ j) := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, pow_zero, Finset.range_zero, Finset.sum_empty, and_true]
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have : i < n + 1 := by omega
      simp [List.getD_eq_getElem?_getD, this, coeff_one]
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      exact mul_getD _ _ _ h1
    · rw [Finset.sum_range_succ, h2, h1 (n+1) (by omega)]

lemma coeff_U_pow (m j : ℕ) (h : m < j) : coeff m (U ^ j) = 0 := by
  have h0 : X ∣ U := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, U, coeff_mk]
    simp
  have := pow_dvd_pow_of_dvd h0 j
  exact X_pow_dvd_iff.mp this m h

lemma coefN_eq (n : ℕ) : coefN n = coeff (n+1) ((1 + U) ^ (n * (2 * n + 1))) := by
  have h := (fold_inv n (n * (2 * n + 1)) (n+2)).2
  unfold coefN
  rw [h]
  set N := n * (2 * n + 1)
  have e : (1 + U) ^ N = ∑ j ∈ Finset.range (N+1), (N.choose j : ℤ⟦X⟧) * U ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, mul_comm]
  rw [e, map_sum]
  have e2 : ∀ j, coeff (n+1) ((N.choose j : ℤ⟦X⟧) * U ^ j) = (N.choose j : ℤ) * coeff (n+1) (U ^ j) := by
    intro j
    rw [← map_natCast (C (R := ℤ)), coeff_C_mul]
  simp only [e2]
  have a1 : ∑ j ∈ Finset.range (n+2), (N.choose j : ℤ) * coeff (n+1) (U ^ j)
      = ∑ j ∈ Finset.range (n+2+N+1), (N.choose j : ℤ) * coeff (n+1) (U ^ j) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [coeff_U_pow _ _ (by omega), mul_zero]
  have a2 : ∑ j ∈ Finset.range (N+1), (N.choose j : ℤ) * coeff (n+1) (U ^ j)
      = ∑ j ∈ Finset.range (n+2+N+1), (N.choose j : ℤ) * coeff (n+1) (U ^ j) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [a1, a2]

noncomputable def Cz : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

lemma Cz_eq : Cz ^ 2 * X + 1 = Cz := by
  have := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa [Cz] using this

lemma cat_eq (k : ℕ) : cat k = catalan k := by
  rw [catalan_eq_centralBinom_div]
  rfl

noncomputable def W : ℤ⟦X⟧ := X ^ 2 * expand 3 (by norm_num) Cz

lemma W_eq : W = X ^ 2 + X * W ^ 2 := by
  have := congrArg (expand 3 (by norm_num : (3:ℕ) ≠ 0)) Cz_eq
  simp only [map_add, map_mul, map_pow, map_one, expand_X] at this
  unfold W
  linear_combination (-(X:ℤ⟦X⟧)^2) * this

lemma coeff_W (i : ℕ) : coeff i W = if 2 ≤ i ∧ (i - 2) % 3 = 0 then ((cat ((i - 2) / 3) : ℕ) : ℤ) else 0 := by
  unfold W
  rw [coeff_X_pow_mul']
  by_cases h : 2 ≤ i
  · simp only [h, if_true, true_and]
    by_cases h3 : (i - 2) % 3 = 0
    · rw [if_pos h3]
      have : i - 2 = 3 * ((i-2)/3) := by omega
      conv_lhs => rw [this]
      rw [coeff_expand_mul]
      simp [Cz, cat_eq]
    · rw [if_neg h3, coeff_expand_of_not_dvd]
      omega
  · simp [h]

lemma F_eq : (1 + U) = 1 + X - W := by
  have : U = X - W := by
    ext i
    rw [map_sub, coeff_W, U, coeff_mk, coeff_X]
    by_cases h : i = 1
    · subst h; simp
    · simp only [h, if_false]
      split <;> simp
  rw [this]; ring

abbrev K := ZMod 3

noncomputable def f : K⟦X⟧ := PowerSeries.map (Int.castRingHom K) (1 + U)
noncomputable def t : K⟦X⟧ := - X * PowerSeries.map (Int.castRingHom K) Cz
noncomputable def qz : ℤ⟦X⟧ := PowerSeries.mk (fun n => (-1)^n)
noncomputable def q : K⟦X⟧ := PowerSeries.map (Int.castRingHom K) qz

lemma three0 : (3 : K⟦X⟧) = 0 := by
  have : (3 : K) = 0 := by decide
  have h := congrArg (C (R := K)) this
  rwa [map_ofNat, map_zero] at h

lemma qz_eq : (1 + X) * qz = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero => simp [qz]
  | succ n => simp [qz, coeff_succ_X_mul, pow_succ]

lemma q_eq : (1 + X) * q = 1 := by
  have := congrArg (PowerSeries.map (Int.castRingHom K)) qz_eq
  simpa [q] using this

lemma t_eq : t ^ 2 + t = - X := by
  have := congrArg (PowerSeries.map (Int.castRingHom K)) Cz_eq
  simp only [map_add, map_mul, map_pow, map_one, map_X] at this
  unfold t
  linear_combination (X : K⟦X⟧) * this

lemma t0 : constantCoeff t = 0 := by
  simp [t]

lemma f0 : constantCoeff f = 1 := by
  rw [f, ← coeff_zero_eq_constantCoeff_apply, coeff_map, map_add, U, coeff_mk]
  simp

lemma f_quad : X * f ^ 2 + (X - 1)^2 * f + (X - 1)^3 = 0 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom K)) W_eq
  simp only [map_add, map_mul, map_pow, map_X] at h
  have hf : f = 1 + X - PowerSeries.map (Int.castRingHom K) W := by
    rw [f, F_eq]; simp
  have hw : PowerSeries.map (Int.castRingHom K) W = 1 + X - f := by rw [hf]; ring
  rw [hw] at h
  linear_combination (-1 : K⟦X⟧) * h + ((X:K⟦X⟧) - 2 * X ^ 2 + X ^ 2 * f) * three0

lemma f_t : f * (1 + t) = (1 - t)^3 := by
  have hx : (X : K⟦X⟧) = -t - t^2 := by linear_combination (1 : K⟦X⟧) * t_eq
  set g : K⟦X⟧ := (1 - t)^3 * PowerSeries.map (Int.castRingHom K) 1 with hg
  have u : IsUnit (1 + t) := by
    rw [isUnit_iff_constantCoeff]; simp [t0]
  obtain ⟨v, hv⟩ := u.exists_right_inv
  set g := (1 - t)^3 * v with hg'
  have hgt : g * (1 + t) = (1-t)^3 := by
    rw [hg']; linear_combination (1-t)^3 * hv
  have x1 : (X : K⟦X⟧) - 1 = -(1-t)^2 := by
    rw [hx]; linear_combination (-t) * three0
  have gq : X * g ^ 2 + (X - 1)^2 * g + (X - 1)^3 = 0 := by
    have : (X * g ^ 2 + (X - 1)^2 * g + (X - 1)^3) * (1+t)^2 = 0 := by
      have e : (X * g ^ 2 + (X - 1)^2 * g + (X - 1)^3) * (1+t)^2
         = X * (g*(1+t))^2 + (X-1)^2 * (g*(1+t)) * (1+t) + (X-1)^3 * (1+t)^2 := by ring
      rw [e, hgt, x1, hx]
      linear_combination (-(1-t)^6 * (t + t^2)) * three0
    have u2 : IsUnit ((1+t)^2) := u.pow 2
    exact (IsUnit.mul_left_eq_zero u2).mp this
  have : (f - g) * (X * (f + g) + (X-1)^2) = 0 := by
    linear_combination (1 : K⟦X⟧) * f_quad - (1 : K⟦X⟧) * gq
  have nz : X * (f + g) + (X-1)^2 ≠ (0 : K⟦X⟧) := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have : f = g := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right nz)
  rw [this]; exact hgt

lemma deriv_f : d⁄dX K f * ((1 + t) * (1 - t)) = f := by
  have h1 := congrArg (d⁄dX K) f_t
  have h2 := congrArg (d⁄dX K) t_eq
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
    Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, nsmul_eq_mul] at h1 h2
  push_cast at h1 h2
  have h2' : d⁄dX K t * (1 - t) = -1 := by
    linear_combination (1 : K⟦X⟧) * h2 - (t * d⁄dX K t) * three0
  have h1' : (1+t) * d⁄dX K f = - (f * d⁄dX K t) := by
    linear_combination (1 : K⟦X⟧) * h1 - ((1-t)^2 * d⁄dX K t) * three0
  linear_combination (1 - t) * h1' - f * h2'

noncomputable def P (n : ℕ) : K⟦X⟧ := (1 + 2 * X) * q ^ (n+1)

lemma base (n : ℕ) (hn : 1 ≤ n) : coeff n (P n) = 0 := by
  have hz : coeff n ((1 + 2 * X) * qz ^ (n+1)) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have dq : d⁄dX ℤ qz = - qz^2 := by
      have h := congrArg (d⁄dX ℤ) qz_eq
      simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, zero_add, mul_one] at h
      linear_combination qz * h - d⁄dX ℤ qz * qz_eq
    have dp : d⁄dX ℤ (qz^(m+1)) = C (-((m:ℤ)+1)) * qz^(m+2) := by
      rw [Derivation.leibniz_pow, dq]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, map_neg, map_add, map_natCast, map_one]
      push_cast
      ring
    have key : coeff (m+1) (qz^(m+1)) = - coeff m (qz^(m+2)) := by
      have h := congrArg (coeff m) dp
      rw [coeff_derivative, coeff_C_mul] at h
      have : ((m:ℤ)+1) ≠ 0 := by positivity
      apply mul_right_cancel₀ this
      linear_combination h
    have r : qz^(m+1) = qz^(m+2) + X * qz^(m+2) := by
      linear_combination (-(qz^(m+1))) * qz_eq
    have e : (1 + 2 * X) * qz ^ (m+1+1) = qz^(m+1) + X * qz^(m+2) := by
      linear_combination (-1 : ℤ⟦X⟧) * r
    rw [e, map_add, key, coeff_succ_X_mul]
    ring
  have := congrArg (Int.castRingHom K) hz
  rw [← coeff_map, map_zero] at this
  simpa [P, q, map_ofNat] using this

lemma lagr (n : ℕ) : ∀ k, coeff n (t^k) = (-1)^n * coeff n (X^k * P n) := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp [P, q, qz, coeff_zero_eq_constantCoeff]
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_mk]
      simp
    | succ k => simp [coeff_zero_eq_constantCoeff, t0]
  | succ n ih =>
    have big : ∀ k, n+1 < k → coeff (n+1) (t^k) = (-1)^(n+1) * coeff (n+1) (X^k * P (n+1)) := by
      intro k hk
      have h1 : X^k ∣ t^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr t0) k
      rw [X_pow_dvd_iff.mp h1 _ hk, X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hk, mul_zero]
    have step : ∀ d k, n + 2 ≤ k + d → 1 ≤ k → coeff (n+1) (t^k) = (-1)^(n+1) * coeff (n+1) (X^k * P (n+1)) := by
      intro d
      induction d with
      | zero => intro k hk _; exact big k (by omega)
      | succ d ihd =>
        intro k hk hk1
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h2 := ihd (j+2) (by omega) (by omega)
        have et : t^(j+1) = - (X * t^j) - t^(j+2) := by
          linear_combination (t^j) * t_eq
        have eP : X^(j+2) * P (n+1) + X^(j+1) * P (n+1) = X * (X^j * P n) := by
          unfold P
          linear_combination (X^(j+1) * (1+2*X) * q^(n+1)) * q_eq
        have c := congrArg (coeff (n+1)) eP
        rw [map_add, coeff_succ_X_mul] at c
        rw [et, map_sub, map_neg, coeff_succ_X_mul, ih j, h2, ← c]
        ring
    intro k
    cases k with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, base (n+1) (by omega), mul_zero, coeff_one, if_neg (by omega)]
    | succ k => exact step (n+2) (k+1) (by omega) (by omega)

lemma lagr_subst (n : ℕ) (G : K⟦X⟧) : coeff n (subst t G) = (-1)^n * coeff n (G * P n) := by
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' t0
  rw [coeff_subst' ht]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a G * coeff b (P n)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [lagr n k, coeff_X_pow_mul', if_pos (by omega), smul_eq_mul]
    ring
  · intro k hk
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hk ⊢
    by_contra h
    apply hk
    have h1 : X^k ∣ t^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr t0) k
    rw [X_pow_dvd_iff.mp h1 _ (by omega), smul_zero]

lemma cube (G : K⟦X⟧) : G^3 = expand 3 (by norm_num) G := by
  have h := MvPowerSeries.map_frobenius_expand (p := 3) (σ := Unit) (R := K) (by norm_num) (f := G)
  have fr : frobenius K 3 = RingHom.id K := by
    ext x; revert x; decide
  rw [fr] at h
  simp only [MvPowerSeries.map_id, RingHom.id_apply] at h
  exact h.symm

lemma c0 (G : K⟦X⟧) (m : ℕ) (h : ¬ 3 ∣ m) : coeff m (G^3) = 0 := by
  rw [cube, coeff_expand_of_not_dvd _ _ _ h]

lemma c1 (G : K⟦X⟧) (m : ℕ) : coeff (3*m) (G^3) = coeff m G := by
  rw [cube, coeff_expand_mul]

lemma Q : ∀ m, 1 ≤ m → ∀ a c, 3*m ∣ a → c % 3 = 2 → coeff m ((1 - X)^a * q^(m*c+1)) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm a c ha hc
    obtain ⟨b, hb⟩ := ha
    have ha3 : a = (m*b)*3 := by rw [hb]; ring
    have hmod : (m*c) % 3 = (m % 3 * 2) % 3 := by rw [Nat.mul_mod, hc]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · obtain ⟨r, rfl⟩ : ∃ r, m = 3 * r := ⟨m/3, by omega⟩
      set G : K⟦X⟧ := (1 - X)^(3*r*b) * q^(r*c+1) with hG
      have e : (1 - X : K⟦X⟧)^a * q^(3*r*c+1) = (1 + X)^2 * G^3 := by
        have e1 : q^(3*r*c+1) = (1+X)^2 * q^((r*c+1)*3) := by
          have : (r*c+1)*3 = (3*r*c+1) + 2 := by ring
          rw [this, pow_add q (3*r*c+1) 2]
          linear_combination (-(q^(3*r*c+1)) * ((1+X)*q + 1)) * q_eq
        rw [e1, hG, mul_pow, ← pow_mul, ← pow_mul, ← ha3]
        ring
      have e2 : (1 + X : K⟦X⟧)^2 * G^3 = G^3 + X * (2 * G^3) + X * (X * G^3) := by ring
      rw [e, e2]
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have i1 : 3 * (s+1) = (3*s+2) + 1 := by ring
      rw [map_add, map_add, c1]
      have z1 : coeff (3*(s+1)) (X * (2 * G^3)) = 0 := by
        rw [i1, coeff_succ_X_mul, two_mul, map_add, c0 _ _ (by omega), add_zero]
      have z2 : coeff (3*(s+1)) (X * (X * G^3)) = 0 := by
        rw [i1, coeff_succ_X_mul, coeff_succ_X_mul, c0 _ _ (by omega)]
      rw [z1, z2, add_zero, add_zero, hG]
      exact ih (s+1) (by omega) (by omega) _ c (Dvd.intro b rfl) hc
    · obtain ⟨j, hj⟩ : ∃ j, m*c+1 = j*3 := ⟨(m*c+1)/3, by omega⟩
      rw [ha3, hj, pow_mul (1 - X : K⟦X⟧) (m*b) 3, pow_mul q j 3, ← mul_pow, c0 _ _ (by omega)]
    · obtain ⟨j, hj⟩ : ∃ j, m*c+1+1 = j*3 := ⟨(m*c+2)/3, by omega⟩
      have e : (1 - X : K⟦X⟧)^a * q^(m*c+1) = (1+X) * ((1-X)^(m*b) * q^j)^3 := by
        have e1 : q^(m*c+1) = (1+X) * q^(j*3) := by
          rw [← hj, pow_succ q (m*c+1)]
          linear_combination (-(q^(m*c+1))) * q_eq
        rw [e1, mul_pow, ← pow_mul, ← pow_mul, ← ha3]
        ring
      rw [e, add_mul, one_mul, map_add, c0 _ _ (by omega)]
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
      rw [coeff_succ_X_mul, c0 _ _ (by omega), add_zero]

lemma modcase (n M : ℕ) (hn : 1 ≤ n) (hM : M + 1 = n * (2*n+1)) (h3 : n % 3 = 0 ∨ n % 3 = 1) :
    coeff n (f^M * d⁄dX K f) = 0 := by
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' t0
  set N := n * (2*n+1) with hN
  have hNpos : 1 ≤ N := by omega
  set G : K⟦X⟧ := (1 - X)^(3*N-1) * q^(N+1) with hG
  have key : f^M * d⁄dX K f = subst t G := by
    have sX : subst t (X : K⟦X⟧) = t := subst_X ht
    have s1 : subst t (1 : K⟦X⟧) = 1 := by
      rw [← coe_substAlgHom ht, map_one]
    have hq : (1 + t) * subst t q = 1 := by
      have := congrArg (subst t) q_eq
      rwa [subst_mul ht, subst_add ht, sX, s1] at this
    have hs : subst t G = (1 - t)^(3*N-1) * (subst t q)^(N+1) := by
      rw [hG, subst_mul ht, subst_pow ht, subst_pow ht, ← coe_substAlgHom ht, map_sub, map_one,
        coe_substAlgHom ht, sX]
    have u : IsUnit ((1+t)^(N+1) * (1-t)) := by
      refine IsUnit.mul (IsUnit.pow _ ?_) ?_ <;> rw [isUnit_iff_constantCoeff] <;> simp [t0]
    apply u.mul_left_injective
    show f^M * d⁄dX K f * ((1+t)^(N+1) * (1-t)) = subst t G * ((1+t)^(N+1) * (1-t))
    have L : f^M * d⁄dX K f * ((1+t)^(N+1) * (1-t)) = (1-t)^(3*N) := by
      have : f^M * d⁄dX K f * ((1+t)^(N+1) * (1-t))
          = f^M * (d⁄dX K f * ((1+t)*(1-t))) * (1+t)^N := by rw [pow_succ]; ring
      rw [this, deriv_f, ← pow_succ, hM, ← mul_pow, f_t, ← pow_mul]
    have R : subst t G * ((1+t)^(N+1) * (1-t)) = (1-t)^(3*N) := by
      have : subst t G * ((1+t)^(N+1) * (1-t))
          = ((1-t)^(3*N-1) * (1-t)) * ((1+t) * subst t q)^(N+1) := by rw [hs, mul_pow]; ring
      rw [this, hq, one_pow, mul_one, ← pow_succ]
      congr 1; omega
    rw [L, R]
  rw [key, lagr_subst]
  have e : G * P n = (1 - X)^(3*N) * q^(N+n+2) := by
    have h12 : (1 + 2 * X : K⟦X⟧) = 1 - X := by linear_combination (X : K⟦X⟧) * three0
    have a1 : 3 * N = (3*N - 1) + 1 := by omega
    have a2 : N + n + 2 = (N+1) + (n+1) := by ring
    rw [hG, P, h12, a2, pow_add q]
    conv_rhs => rw [a1, pow_succ]
    ring
  rw [e]
  suffices coeff n ((1 - X : K⟦X⟧)^(3*N) * q^(N+n+2)) = 0 by rw [this, mul_zero]
  rcases h3 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n/3, by omega⟩
    have hN' : N = (3*m*(6*m+1)) := by rw [hN]; ring
    set H : K⟦X⟧ := (1-X)^N * q^(m*(6*m+2)+1) with hH
    have e2 : (1 - X : K⟦X⟧)^(3*N) * q^(N+3*m+2) = (1+X) * H^3 := by
      have a3 : (m*(6*m+2)+1)*3 = (N+3*m+2)+1 := by rw [hN']; ring
      have e1 : q^(N+3*m+2) = (1+X) * q^((m*(6*m+2)+1)*3) := by
        rw [a3, pow_succ q (N+3*m+2)]
        linear_combination (-(q^(N+3*m+2))) * q_eq
      rw [e1, hH, mul_pow, ← pow_mul, ← pow_mul, mul_comm N 3]
      ring
    rw [e2, add_mul, one_mul, map_add, c1]
    obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
    have i1 : 3 * (s+1) = (3*s+2) + 1 := by ring
    have z : coeff (3*(s+1)) (X * H^3) = 0 := by
      rw [i1, coeff_succ_X_mul, c0 _ _ (by omega)]
    rw [z, add_zero, hH]
    exact Q (s+1) (by omega) N _ (by rw [hN']; exact Dvd.intro _ rfl) (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, n = 3 * m + 1 := ⟨n/3, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, N+n+2 = j*3 := by
      refine ⟨6*m^2+6*m+2, ?_⟩
      rw [hN, hm]; ring
    rw [hj, mul_comm 3 N, pow_mul (1 - X : K⟦X⟧) N 3, pow_mul q j 3, ← mul_pow, c0 _ _ (by omega)]

end Bd352

open Bd352

theorem solution : type_of% @_root_.OeisA352408.three_dvd := by
  intro n hn
  set N := n * (2 * n + 1) with hN
  have hNpos : 1 ≤ N := Nat.mul_pos hn (by omega)
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set F : ℤ⟦X⟧ := 1 + U with hF
  set D := coeff n (F^M * d⁄dX ℤ F) with hD
  have h1 : coefN n * ((n:ℤ)+1) = (N:ℤ) * D := by
    rw [coefN_eq, ← hN, ← hF, ← coeff_derivative, Derivation.leibniz_pow]
    rw [hD, hM, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, nsmul_eq_mul]
  have cop : IsCoprime (N:ℤ) ((n:ℤ)+1) := by
    have c1 : IsCoprime (n:ℤ) ((n:ℤ)+1) := ⟨-1, 1, by ring⟩
    have c2 : IsCoprime (2*(n:ℤ)+1) ((n:ℤ)+1) := ⟨-1, 2, by ring⟩
    have := c1.mul_left c2
    rw [hN]; push_cast; exact this
  have hdvd : (N:ℤ) ∣ coefN n := cop.dvd_of_dvd_mul_right ⟨D, h1⟩
  obtain ⟨b, hb⟩ := hdvd
  have hN0 : (N:ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha : a n = b := by
    unfold a
    rw [← hN, hb, Int.mul_ediv_cancel_left _ hN0]
  have hbD : b * ((n:ℤ)+1) = D := by
    apply mul_left_cancel₀ hN0
    rw [← h1, hb]; ring
  rw [ha]
  have p3 : Prime (3:ℤ) := Int.prime_three
  rcases (by omega : (n % 3 = 0 ∨ n % 3 = 1) ∨ n % 3 = 2) with h | h
  · have z := modcase n M hn (by omega) h
    have : (Int.castRingHom K) D = 0 := by
      rw [hD, ← coeff_map, map_mul, map_pow]
      have : PowerSeries.map (Int.castRingHom K) (d⁄dX ℤ F) = d⁄dX K f := by
        ext i
        rw [coeff_map, coeff_derivative, f, coeff_derivative, coeff_map, ← hF]
        simp
      rw [this]
      exact z
    have d3 : (3:ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D 3).mp this
    rw [← hbD] at d3
    rcases p3.dvd_or_dvd d3 with h' | h'
    · exact h'
    · exfalso; omega
  · obtain ⟨v, w, hw, hvw⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n+1) (by omega) 3 (by omega)
    have h3M : (3:ℤ)^(v+1) ∣ (M:ℤ) := by
      obtain ⟨s, hs⟩ : ∃ s, 2*n = 3*s+1 := ⟨(2*n-1)/3, by omega⟩
      have : M = (n+1) * (3*s) := by
        have e : (n+1) * (3*s) + 1 = N := by
          have : 3*s = 2*n - 1 := by omega
          rw [this, hN]
          obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
          have : 2*(k+1)-1 = 2*k+1 := by omega
          rw [this]; ring
        omega
      rw [this, hvw]
      refine ⟨(w:ℤ) * s, ?_⟩
      push_cast; ring
    have dD : (3:ℤ)^(v+1) ∣ D := by
      rw [hD, coeff_mul]
      refine Finset.dvd_sum (fun p hp => ?_)
      replace hp : p.1 + p.2 = n := by simpa using hp
      by_cases hi : 3 ∣ p.1
      · have : coeff p.2 (d⁄dX ℤ F) = 0 := by
          rw [coeff_derivative, hF, map_add, U, coeff_mk, coeff_one]
          have a1 : p.2 + 1 ≠ 1 := by omega
          have a2 : ¬ (2 ≤ p.2+1 ∧ (p.2+1-2) % 3 = 0) := by omega
          rw [if_neg (by omega), if_neg a1, if_neg a2]
          simp
        rw [this, mul_zero]; exact dvd_zero _
      · refine Dvd.dvd.mul_right ?_ _
        obtain ⟨i, hi'⟩ : ∃ i, p.1 = i + 1 := ⟨p.1 - 1, by omega⟩
        have e : coeff p.1 (F^M) * ((i:ℤ)+1) = (M:ℤ) * coeff i (F^(M-1) * d⁄dX ℤ F) := by
          rw [hi', ← coeff_derivative, Derivation.leibniz_pow, smul_eq_mul, map_nsmul, nsmul_eq_mul]
        have : (3:ℤ)^(v+1) ∣ coeff p.1 (F^M) * ((i:ℤ)+1) := e ▸ h3M.mul_right _
        refine p3.pow_dvd_of_dvd_mul_right _ ?_ this
        omega
    rw [← hbD] at dD
    have e : ((n:ℤ)+1) = 3^v * (w:ℤ) := by exact_mod_cast hvw
    rw [e] at dD
    have : (3:ℤ)^v * 3 ∣ 3^v * (b * w) := by
      rw [← pow_succ]
      have : b * (3^v * (w:ℤ)) = 3^v * (b * w) := by ring
      rwa [this] at dD
    have := (mul_dvd_mul_iff_left (pow_ne_zero v (by norm_num : (3:ℤ) ≠ 0))).mp this
    rcases p3.dvd_or_dvd this with h' | h'
    · exact h'
    · exfalso; omega
