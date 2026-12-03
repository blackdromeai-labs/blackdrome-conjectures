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
import Blackdrome.Statements.OEIS_A212425_1

namespace A212425Sol

open Polynomial OeisA212425

noncomputable def F (p : ℤ[X]) : ℤ[X] := (X + p.comp p) ^ 3

noncomputable def it (t : ℕ) : ℤ[X] := F^[t] 0

lemma it_succ (t : ℕ) : it (t+1) = F (it t) := Function.iterate_succ_apply' F t 0

lemma dvd_comp {M : ℕ} {p q : ℤ[X]} (h : X^M ∣ p) (hq : X ∣ q) : X^M ∣ p.comp q := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_comp, X_pow_comp]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq M) _

lemma dvd_comp_sub {M : ℕ} {p q r : ℤ[X]} (h : X^M ∣ p - q) (hr : X ∣ r) :
    X^M ∣ p.comp r - q.comp r := by
  rw [← sub_comp]; exact dvd_comp h hr

lemma sub_dvd_comp_sub (p u v : ℤ[X]) : u - v ∣ p.comp u - p.comp v := by
  unfold Polynomial.comp
  rw [eval₂_eq_eval_map, eval₂_eq_eval_map]
  exact (p.map C).sub_dvd_eval_sub u v

lemma X_dvd_F {p : ℤ[X]} (hp : X ∣ p) : X ∣ F p := by
  unfold F
  refine dvd_pow (dvd_add dvd_rfl ?_) (by norm_num)
  have := dvd_comp (M := 1) (by simpa using hp) hp
  simpa using this

lemma X_dvd_it (t : ℕ) : X ∣ it t := by
  induction t with
  | zero => simp [it]
  | succ t ih => rw [it_succ]; exact X_dvd_F ih

lemma X2_dvd_it (t : ℕ) : X^2 ∣ it t := by
  cases t with
  | zero => simp [it]
  | succ t =>
    rw [it_succ]; unfold F
    refine (pow_dvd_pow X (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd (dvd_add dvd_rfl ?_) 3)
    have := dvd_comp (M := 1) (by simpa using X_dvd_it t) (X_dvd_it t)
    simpa using this

lemma comp_self_diff {p : ℤ[X]} {u v : ℤ[X]} {M : ℕ} (hp : X^2 ∣ p) (hu : X ∣ u) (hv : X ∣ v)
    (h : X^M ∣ u - v) : X^(M+1) ∣ p.comp u - p.comp v := by
  obtain ⟨r, rfl⟩ := hp
  have e : (X^2 * r).comp u - (X^2 * r).comp v
      = (u - v) * ((u + v) * r.comp u) + v^2 * (r.comp u - r.comp v) := by
    simp only [mul_comp, X_pow_comp]; ring
  rw [e, pow_succ]
  refine dvd_add (mul_dvd_mul h (dvd_mul_of_dvd_left (dvd_add hu hv) _)) ?_
  obtain ⟨w, hw⟩ := sub_dvd_comp_sub r u v
  rw [hw]
  have : v^2 * ((u - v) * w) = (u - v) * v * (v * w) := by ring
  rw [this]
  exact dvd_mul_of_dvd_left (mul_dvd_mul h hv) _

lemma it_stable (t : ℕ) : X^t ∣ it (t+1) - it t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simpa using dvd_sub (X_dvd_it 2) (X_dvd_it 1)
    rw [it_succ (t+1)]
    nth_rewrite 2 [it_succ t]
    unfold F
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ 3)
    rw [add_sub_add_left_eq_sub]
    have e : (it (t+1)).comp (it (t+1)) - (it t).comp (it t)
        = ((it (t+1)).comp (it (t+1)) - (it (t+1)).comp (it t))
          + ((it (t+1)).comp (it t) - (it t).comp (it t)) := by ring
    rw [e]
    refine dvd_add (comp_self_diff (X2_dvd_it _) (X_dvd_it _) (X_dvd_it _) ih) ?_
    rw [← sub_comp]
    obtain ⟨r, hr⟩ := ih
    rw [hr, mul_comp, X_pow_comp]
    refine dvd_mul_of_dvd_left ?_ _
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd (X2_dvd_it t) t)
    rw [← pow_mul]
    exact pow_dvd_pow X (by omega)

lemma it_stable_le {s t : ℕ} (h : s ≤ t) : X^s ∣ it t - it s := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    have e : it (t+1) - it s = (it (t+1) - it t) + (it t - it s) := by ring
    rw [e]
    exact dvd_add ((pow_dvd_pow X h).trans (it_stable t)) ih

noncomputable def b (m : ℕ) : ℤ := (it (m+1)).coeff m

lemma coeff_it {m t : ℕ} (h : m < t) : (it t).coeff m = b m := by
  have := X_pow_dvd_iff.1 (it_stable_le (show m+1 ≤ t by omega)) m (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

def Rel (D : ℕ) (L : List ℤ) (p : ℤ[X]) : Prop := ∀ k ≤ D, L.getD k 0 = p.coeff k

lemma rel_iff_dvd {D : ℕ} {p q : ℤ[X]} {L} (h : Rel D L p) (h' : Rel D L q) : X^(D+1) ∣ p - q := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, ← h d (by omega), ← h' d (by omega), sub_self]

lemma rel_of_dvd {D : ℕ} {p q : ℤ[X]} {L} (h : Rel D L p) (h' : X^(D+1) ∣ q - p) : Rel D L q := by
  intro k hk
  have := X_pow_dvd_iff.1 h' k (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  rw [this]; exact h k hk

lemma getD_mulT (D : ℕ) (p q : List ℤ) {k : ℕ} (hk : k ≤ D) :
    (mulT D p q).getD k 0 = ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
  unfold mulT
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma rel_mul {D : ℕ} {P Q : List ℤ} {p q : ℤ[X]} (hp : Rel D P p) (hq : Rel D Q q) :
    Rel D (mulT D P Q) (p*q) := by
  intro k hk
  rw [getD_mulT D P Q hk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hp i (by omega), hq (k-i) (by omega)]

lemma getD_modify (L : List ℤ) (i k : ℕ) (f : ℤ → ℤ) (hk : k < L.length) :
    (L.modify i f).getD k 0 = if i = k then f (L.getD k 0) else L.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hk]
  split <;> simp

noncomputable def ofL : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * ofL cs

lemma coeff_ofL (L : List ℤ) (k : ℕ) : (ofL L).coeff k = L.getD k 0 := by
  induction L generalizing k with
  | nil => simp [ofL]
  | cons c cs ih =>
    cases k with
    | zero => rw [ofL, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]; rfl
    | succ k =>
      rw [ofL, coeff_add, coeff_X_mul, coeff_C, if_neg (by omega), zero_add, ih]; rfl

lemma length_mulT (D p q) : (mulT D p q).length = D+1 := by simp [mulT]

lemma length_compT (D P Q) : (compT D P Q).length = D+1 := by
  unfold compT
  cases P with
  | nil => simp
  | cons c cs => simp [length_mulT]

lemma rel_comp {D : ℕ} {Q : List ℤ} {q : ℤ[X]} (hq : Rel D Q q) (P : List ℤ) :
    Rel D (compT D P Q) ((ofL P).comp q) := by
  induction P with
  | nil =>
    intro k hk
    simp [compT, ofL, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | cons c cs ih =>
    intro k hk
    have e : compT D (c :: cs) Q = (mulT D Q (compT D cs Q)).modify 0 (· + c) := rfl
    have e2 : (ofL (c :: cs)).comp q = q * (ofL cs).comp q + C c := by
      simp [ofL, add_comm]
    rw [e, e2, getD_modify _ _ _ _ (by rw [length_mulT]; omega), coeff_add, coeff_C,
      rel_mul hq ih k hk]
    by_cases h : k = 0
    · subst h; simp
    · simp [h, Ne.symm h]

lemma rel_step {D : ℕ} {A : List ℤ} {p : ℤ[X]} (h : Rel D A p) (hp : X ∣ p) :
    Rel D (stepT D A) (F p) := by
  have h1 : Rel D (compT D A A) (p.comp p) := by
    refine rel_of_dvd (rel_comp h A) (dvd_comp_sub ?_ hp)
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, coeff_ofL, h d (by omega), sub_self]
  have h2 : Rel D ((compT D A A).modify 1 (· + 1)) (X + p.comp p) := by
    intro k hk
    rw [getD_modify _ _ _ _ (by rw [length_compT]; omega), coeff_add, coeff_X, h1 k hk]
    split <;> simp [add_comm]
  have h3 := rel_mul (rel_mul h2 h2) h2
  have e : F p = (X + p.comp p) * (X + p.comp p) * (X + p.comp p) := by unfold F; ring
  rw [e]
  exact h3

lemma rel_iter (D t : ℕ) : Rel D ((stepT D)^[t] (List.replicate (D+1) 0)) (it t) := by
  induction t with
  | zero =>
    intro k hk
    simp [it, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', it_succ]
    exact rel_step ih (X_dvd_it t)

lemma a_eq (n : ℕ) : a n = b (8*n-5) := by
  unfold a b
  exact rel_iter (8*n-5) (8*n-5+1) (8*n-5) le_rfl

def Sup (r : ℕ) (p : ℤ[X]) : Prop := ∀ k, p.coeff k ≠ 0 → k % 8 = r % 8

lemma sup_mul {r s} {p q : ℤ[X]} (hp : Sup r p) (hq : Sup s q) : Sup (r+s) (p*q) := by
  intro k hk
  rw [coeff_mul] at hk
  obtain ⟨⟨i,j⟩, hij, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have h1 := hp i (left_ne_zero_of_mul h)
  have h2 := hq j (right_ne_zero_of_mul h)
  omega

lemma sup_pow {r} {p : ℤ[X]} (hp : Sup r p) (n : ℕ) : Sup (r*n) (p^n) := by
  induction n with
  | zero =>
    intro k hk
    rw [pow_zero, coeff_one] at hk
    split at hk
    · subst k; simp
    · exact absurd rfl hk
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact sup_mul ih hp

lemma sup_it (t : ℕ) : Sup 3 (it t) := by
  induction t with
  | zero => intro k hk; simp [it] at hk
  | succ t ih =>
    rw [it_succ]; unfold F
    have h1 : Sup 1 (X + (it t).comp (it t)) := by
      intro k hk
      rw [coeff_add] at hk
      by_cases h : (X : ℤ[X]).coeff k = 0
      · rw [h, zero_add, comp, eval₂_eq_sum, Polynomial.sum, finset_sum_coeff] at hk
        obtain ⟨s, hs, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        rw [coeff_C_mul] at h'
        have h2 := sup_pow ih s k (right_ne_zero_of_mul h')
        have h3 := ih s (mem_support_iff.1 hs)
        omega
      · rw [coeff_X] at h
        split at h
        · omega
        · exact absurd rfl h
    exact sup_pow h1 3

open PowerSeries in
lemma theta (f : PowerSeries ℤ) (e : ℕ) :
    coeff e (PowerSeries.X * PowerSeries.derivative ℤ f) = e * coeff e f := by
  cases e with
  | zero => simp
  | succ e =>
    rw [coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma main (n : ℕ) : 0 < n → (2 * n - 1 : ℤ) ∣ b (8*n-5) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro hn
  by_cases hn1 : n = 1
  · subst hn1; norm_num
  have hn2 : 2 ≤ n := by omega
  set m := 8*n-5 with hm
  set Q := it (m+1) with hQ
  set N : ℤ := 2*n-1 with hN
  set B : ℤ[X] := X + Q.comp Q with hB
  set g : ℤ[X] := X - Q.comp (X^3) with hg
  have hXQ : X ∣ Q := X_dvd_it _
  have hQB : X^(m+1) ∣ B^3 - Q := by
    have : B^3 = it (m+2) := (it_succ (m+1)).symm
    rw [this]; exact it_stable (m+1)
  have hXB : X ∣ B := by
    refine dvd_add dvd_rfl ?_
    simpa using dvd_comp (M := 1) (by simpa using hXQ) hXQ
  have hX3 : (X:ℤ[X]) ∣ X^3 := dvd_pow_self X (by norm_num)
  have hXg : X ∣ g := by
    refine dvd_sub dvd_rfl ?_
    simpa using dvd_comp (M := 1) (by simpa using hXQ) hX3
  have hgB : X^(m+1) ∣ g.comp B - X := by
    have e : g.comp B - X = Q.comp Q - Q.comp (B^3) := by
      rw [hg, sub_comp, X_comp, comp_assoc, X_pow_comp, hB]; ring
    rw [e]
    refine (dvd_sub_comm.1 hQB).trans (sub_dvd_comp_sub _ _ _)
  have hBg : X^(m+1) ∣ B.comp g - X := by
    have h1 : X^(m+1) ∣ g.comp (B.comp g) - g.comp X := by
      have := dvd_comp hgB hXg
      rw [sub_comp, X_comp, comp_assoc] at this
      rw [comp_X]; exact this
    set u := B.comp g with hu
    have hXu : X ∣ u := by simpa using dvd_comp (M := 1) (by simpa using hXB) hXg
    obtain ⟨w, hw⟩ := sub_dvd_comp_sub Q (u^3) (X^3)
    have e : g.comp u - g.comp X = (u - X) * (1 - (u^2 + u*X + X^2) * w) := by
      have : g.comp u = u - Q.comp (u^3) := by
        rw [hg, sub_comp, X_comp, comp_assoc, X_pow_comp]
      rw [this, comp_X, hg]
      linear_combination -hw
    rw [e] at h1
    refine (prime_X.pow_dvd_of_dvd_mul_right _ ?_ h1)
    intro h
    have h2 : (X:ℤ[X]) ∣ (u^2 + u*X + X^2) * w :=
      dvd_mul_of_dvd_left (dvd_add (dvd_add (dvd_pow hXu two_ne_zero) (dvd_mul_left _ _))
        (dvd_pow_self _ two_ne_zero)) _
    have h3 := dvd_add h h2
    rw [sub_add_cancel] at h3
    exact not_isUnit_X (isUnit_of_dvd_one h3)
  have hQg : X^(m+1) ∣ Q.comp g - X^3 := by
    have h1 : X^(m+1) ∣ (B.comp g)^3 - Q.comp g := by
      have := dvd_comp hQB hXg
      rwa [sub_comp, pow_comp] at this
    have h2 : X^(m+1) ∣ (B.comp g)^3 - X^3 := hBg.trans (sub_dvd_pow_sub_pow _ _ 3)
    have := dvd_sub h2 h1
    rwa [sub_sub_sub_cancel_left] at this
  have hD : X^m ∣ derivative (Q.comp g) - derivative (X^3 : ℤ[X]) := by
    obtain ⟨r, hr⟩ := hQg
    rw [← derivative_sub, hr, derivative_mul, derivative_X_pow]
    refine dvd_add ?_ (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _

  set H : ℤ[X] := ∑ s ∈ Q.support, C (Q.coeff s) * X^(3*s-1) with hH
  have hs1 : ∀ s ∈ Q.support, 1 ≤ s := by
    intro s hs
    have := sup_it _ s (mem_support_iff.1 hs)
    omega
  have hXH : X * H = Q.comp (X^3) := by
    rw [comp, eval₂_eq_sum, Polynomial.sum, hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := hs1 s hs
    rw [← pow_mul]
    have e : 3*s = (3*s-1)+1 := by omega
    conv_rhs => rw [e, pow_succ]
    ring
  have hH0 : H.coeff 0 = 0 := by
    rw [hH, finset_sum_coeff]
    refine Finset.sum_eq_zero fun s hs => ?_
    have := hs1 s hs
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  set u : PowerSeries ℤ := 1 - (H : PowerSeries ℤ) with hu
  have huu : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff u = 1 := by
      rw [hu, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        Polynomial.coeff_coe, hH0, sub_zero]
    rw [this]; exact isUnit_one
  obtain ⟨φ, hφ⟩ := huu.exists_left_inv
  have hgu : (g : PowerSeries ℤ) = PowerSeries.X * u := by
    rw [hg, ← hXH, hu]; push_cast; ring
  let d' := PowerSeries.derivative ℤ
  have hdu : d' u = - d' (H : PowerSeries ℤ) := by
    rw [hu, map_sub, Derivation.map_one_eq_zero, zero_sub]
  have hdφ : d' φ = φ^2 * d' (H : PowerSeries ℤ) := by
    have h := congrArg d' hφ
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hdu, smul_eq_mul, smul_eq_mul] at h
    linear_combination φ * h - d' φ * hφ
  have hth : ∀ (f : PowerSeries ℤ) (e : ℕ),
      PowerSeries.coeff e (PowerSeries.X * d' f) = e * PowerSeries.coeff e f := fun f e => theta f e
  have hdpow : ∀ k : ℕ, d' (φ^k) = (k : PowerSeries ℤ) * (φ^(k-1) * d' φ) := by
    intro k
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  have hnat : ∀ (k e : ℕ) (f : PowerSeries ℤ),
      PowerSeries.coeff e ((k : PowerSeries ℤ) * f) = k * PowerSeries.coeff e f := by
    intro k e f
    rw [← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul]

  have key : ∀ s ∈ Q.support, PowerSeries.coeff (m-1)
      ((g : PowerSeries ℤ)^(s-1) * d' (g : PowerSeries ℤ) * φ^m) = if s = m then 1 else 0 := by
    intro s hs
    have h1s := hs1 s hs
    have e : (g : PowerSeries ℤ)^(s-1) * d' (g : PowerSeries ℤ) * φ^m
        = PowerSeries.X^(s-1) * (u^(s-1) * d' (g : PowerSeries ℤ) * φ^m) := by
      rw [hgu, mul_pow]; ring
    rw [e, PowerSeries.coeff_X_pow_mul']
    by_cases hsm : s ≤ m
    swap
    · rw [if_neg (by omega), if_neg (by omega)]
    rw [if_pos (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, m = s + d := ⟨m - s, by omega⟩
    have e1 : m - 1 - (s-1) = d := by omega
    have e2 : u^(s-1) * φ^m = φ^(d+1) := by
      have : m = (s-1) + (d+1) := by omega
      rw [this, pow_add, ← mul_assoc, ← mul_pow, mul_comm u, hφ, one_pow, one_mul]
    have e3 : d' (g : PowerSeries ℤ) = u + PowerSeries.X * d' u := by
      rw [hgu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have : d' PowerSeries.X = 1 := PowerSeries.derivative_X
      rw [this]; ring
    have e4 : u^(s-1) * d' (g : PowerSeries ℤ) * φ^m
        = φ^d - PowerSeries.X * (φ^(d+1) * d' (H : PowerSeries ℤ)) := by
      rw [mul_right_comm, e2, e3, hdu, pow_succ]
      linear_combination φ^d * hφ
    rw [e1, e4]
    by_cases hd0 : d = 0
    · rw [if_pos (by omega), hd0]
      simp
    rw [if_neg (by omega)]
    have e5 : φ^(d+1) * d' (H : PowerSeries ℤ) = φ^(d-1) * d' φ := by
      rw [hdφ, ← mul_assoc, ← pow_add]; congr 2; omega
    rw [e5, map_sub]
    have h := hth (φ^d) d
    rw [hdpow, mul_left_comm, hnat] at h
    have := mul_left_cancel₀ (by exact_mod_cast hd0) h
    rw [this, sub_self]

  have hid : (m:ℤ) * Q.coeff m = 3 * PowerSeries.coeff (m-3) (φ^m) := by
    have h0 : PowerSeries.coeff (m-1) ((derivative (Q.comp g) : PowerSeries ℤ) * φ^m)
        = PowerSeries.coeff (m-1) ((derivative (X^3 : ℤ[X]) : PowerSeries ℤ) * φ^m) := by
      rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← Polynomial.coe_sub]
      obtain ⟨r, hr⟩ := hD
      rw [hr, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    have hR : PowerSeries.coeff (m-1) ((derivative (X^3 : ℤ[X]) : PowerSeries ℤ) * φ^m)
        = 3 * PowerSeries.coeff (m-3) (φ^m) := by
      have : (derivative (X^3 : ℤ[X]) : PowerSeries ℤ) * φ^m
          = PowerSeries.C 3 * (PowerSeries.X^2 * φ^m) := by
        rw [derivative_X_pow, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
          Polynomial.coe_X, mul_assoc]
        norm_num
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
      congr 2
    have hL : (derivative (Q.comp g) : PowerSeries ℤ) * φ^m
        = ∑ s ∈ Q.support, PowerSeries.C (Q.coeff s * s) *
            ((g : PowerSeries ℤ)^(s-1) * d' (g : PowerSeries ℤ) * φ^m) := by
      have e : derivative (Q.comp g)
          = ∑ s ∈ Q.support, C (Q.coeff s * s) * (g^(s-1) * derivative g) := by
        rw [comp, eval₂_eq_sum, Polynomial.sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [derivative_C_mul, derivative_pow, C_mul]; ring
      have ed : (derivative g : PowerSeries ℤ) = d' (g : PowerSeries ℤ) :=
        (PowerSeries.derivative_coe g).symm
      rw [e, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, ed]
      ring
    rw [← hR, ← h0, hL, map_sum]
    rw [Finset.sum_congr rfl (g := fun s => if s = m then Q.coeff s * s else 0)]
    · rw [Finset.sum_ite_eq']
      split
      · ring
      · rename_i h; rw [notMem_support_iff.1 h, mul_zero]
    · intro s hs
      rw [PowerSeries.coeff_C_mul, key s hs]
      split <;> simp
  have hid2 : ((m-3 : ℕ):ℤ) * Q.coeff m
      = 3 * PowerSeries.coeff (m-3) ((PowerSeries.X * d' (H : PowerSeries ℤ)) * φ^(m+1)) := by
    have h := hth (φ^m) (m-3)
    have e : PowerSeries.X * d' (φ^m)
        = (m : PowerSeries ℤ) * ((PowerSeries.X * d' (H : PowerSeries ℤ)) * φ^(m+1)) := by
      have : φ^(m+1) = φ^(m-1) * φ^2 := by rw [← pow_add]; congr 1; omega
      rw [hdpow, hdφ, this]; ring
    rw [e, hnat] at h
    have hm0 : (m:ℤ) ≠ 0 := by
      have : m ≠ 0 := by omega
      exact_mod_cast this
    apply mul_left_cancel₀ hm0
    linear_combination ((m-3 : ℕ):ℤ) * hid - 3 * h
  have hsum : N ∣ 3 * PowerSeries.coeff (m-3)
      ((PowerSeries.X * d' (H : PowerSeries ℤ)) * φ^(m+1)) := by
    have e : PowerSeries.X * d' (H : PowerSeries ℤ)
        = ∑ s ∈ Q.support, PowerSeries.C (Q.coeff s * ((3*s-1 : ℕ):ℤ)) * PowerSeries.X^(3*s-1) := by
      have e' : X * derivative H
          = ∑ s ∈ Q.support, C (Q.coeff s * ((3*s-1 : ℕ):ℤ)) * X^(3*s-1) := by
        rw [hH, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have := hs1 s hs
        have e : 3*s-1 = (3*s-1-1)+1 := by omega
        rw [derivative_C_mul_X_pow]
        conv_rhs => arg 2; rw [e, pow_succ]
        ring
      have ed : d' (H : PowerSeries ℤ) = (derivative H : PowerSeries ℤ) :=
        PowerSeries.derivative_coe H
      rw [ed, ← Polynomial.coe_X, ← Polynomial.coe_mul, e',
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    rw [e, Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.dvd_sum fun s hs => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split
    swap
    · simp
    rename_i hle
    have h1s := hs1 s hs
    have hsup := sup_it _ s (mem_support_iff.1 hs)
    obtain ⟨j, hj⟩ : ∃ j, s = 8*j-5 ∧ 0 < j := ⟨(s+5)/8, by omega, by omega⟩
    obtain ⟨hj, hj0⟩ := hj
    have hjn : j < n := by omega
    have hQs : Q.coeff s = b s := coeff_it (by omega)
    have hdvd : (2*j-1 : ℤ) ∣ Q.coeff s := by
      rw [hQs, hj]; exact IH j hjn hj0
    set e := m-3-(3*s-1) with he
    set c := PowerSeries.coeff e (φ^(m+1)) with hc
    have hec : N ∣ (e:ℤ) * c := by
      have h := hth (φ^(m+1)) e
      rw [hdpow, mul_left_comm, hnat] at h
      rw [← h]
      refine dvd_mul_of_dvd_left ⟨4, ?_⟩ _
      rw [hN]; omega
    have heq : (e:ℤ) = 4*N - 12*(2*j-1) := by rw [hN]; omega
    have h12 : N ∣ 4 * (3 * (2*(j:ℤ)-1) * c) := by
      have : 4 * (3 * (2*(j:ℤ)-1) * c) = N * (4*c) - (e:ℤ)*c := by rw [heq]; ring
      rw [this]; exact dvd_sub (dvd_mul_right _ _) hec
    have hco : IsCoprime N 4 := by
      have h2 : IsCoprime N 2 := ⟨-1, n, by rw [hN]; ring⟩
      have : (4:ℤ) = 2^2 := by norm_num
      rw [this]; exact h2.pow_right
    have h3 : N ∣ 3 * (2*(j:ℤ)-1) * c := hco.dvd_of_dvd_mul_left h12
    have h4 : N ∣ 3 * Q.coeff s * c :=
      h3.trans (mul_dvd_mul_right (mul_dvd_mul_left 3 hdvd) c)
    have : 3 * (Q.coeff s * ((3*s-1 : ℕ):ℤ) * c) = (3 * Q.coeff s * c) * ((3*s-1 : ℕ):ℤ) := by ring
    rw [this]; exact dvd_mul_of_dvd_left h4 _
  rw [← hid2] at hsum
  have hco : IsCoprime N ((m-3 : ℕ):ℤ) := by
    have h2 : IsCoprime N 2 := ⟨-1, n, by rw [hN]; ring⟩
    have h8 : IsCoprime N (2^3) := h2.pow_right
    have h1 : IsCoprime N ((n:ℤ)-1) := ⟨1, -2, by rw [hN]; ring⟩
    have : ((m-3 : ℕ):ℤ) = 2^3 * ((n:ℤ)-1) := by omega
    rw [this]; exact h8.mul_right h1
  have := hco.dvd_of_dvd_mul_left hsum
  rwa [show Q.coeff m = b m from coeff_it (by omega)] at this

end A212425Sol

theorem solution : type_of% @_root_.OeisA212425.a_dvd := by
  intro n hn
  rw [A212425Sol.a_eq]
  exact A212425Sol.main n hn
