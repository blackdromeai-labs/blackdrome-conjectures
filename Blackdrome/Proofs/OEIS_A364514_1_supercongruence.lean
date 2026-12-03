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
import Blackdrome.Statements.OEIS_A364514_1

open Finset

namespace Sol

def Fm (m j : ℕ) : ℚ := (-1) ^ j * (m.choose j : ℚ) ^ 2 * ((m+2).choose (j+1) : ℚ)

def P (m j : ℚ) : ℚ :=
  (-1168 - 2880*m - 2780*m^2 - 1316*m^3 - 306*m^4 - 28*m^5)
  + (1632 + 3140*m + 2220*m^2 + 685*m^3 + 78*m^4) * j
  + (-920 - 1281*m - 583*m^2 - 87*m^3) * j^2
  + (240 + 210*m + 45*m^2) * j^3
  + (-24 - 9*m) * j^4

def G (m j : ℕ) : ℚ :=
  (-1) ^ j * ((m+2).choose j : ℚ) ^ 3 * ((j:ℚ)^2 * P m j)
    / (((m:ℚ)+3-j) * ((m+2)^2 * (m+1)))

lemma step (m j : ℕ) (hj : j < m + 3) :
    ((m:ℚ)+2)^2*(m+3) * Fm (m+2) j + 3*((m:ℚ)+1)*(3*m+4)*(3*m+8) * Fm m j
      = G m (j+1) - G m j := by
  have hjm : j ≤ m+2 := by omega
  have d1 : (j:ℚ)+1 ≠ 0 := by positivity
  have d2 : (m:ℚ)+3-j ≠ 0 := by
    have : (j:ℚ) < m+3 := by exact_mod_cast hj
    linarith
  have d3 : (m:ℚ)+3-(j+1) = m+2-j := by ring
  have hx : ((m+2).choose (j+1) : ℚ) = ((m+2).choose j : ℚ) * ((m:ℚ)+2-j) / (j+1) := by
    rw [eq_div_iff d1]
    have := Nat.choose_succ_right_eq (m+2) j
    have := congrArg (fun n : ℕ => (n:ℚ)) this
    push_cast [Nat.cast_sub hjm] at this
    exact this
  have hy : ((m+4).choose (j+1) : ℚ)
      = ((m:ℚ)+4)*(m+3)*((m+2).choose j : ℚ) / ((j+1) * ((m:ℚ)+3-j)) := by
    rw [eq_div_iff (mul_ne_zero d1 d2)]
    have h1 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (m+2) j)
    have h2 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.add_one_mul_choose_eq (m+3) j)
    rw [show m+2+1 = m+3 by ring] at h1
    rw [show m+3+1 = m+4 by ring] at h2
    push_cast [Nat.cast_sub (show j ≤ m+3 by omega)] at h1 h2
    linear_combination (-((m:ℚ)+3-j)) * h2 - ((m:ℚ)+4) * h1
  have hz : (m.choose j : ℚ)
      = ((m+2).choose j : ℚ) * ((m:ℚ)+2-j) * ((m:ℚ)+1-j) / (((m:ℚ)+2)*((m:ℚ)+1)) := by
    rw [eq_div_iff (by positivity)]
    rcases Nat.lt_or_ge j (m+2) with h | h
    · have h1 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq m j)
      have h2 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (m+1) j)
      rw [show m+1+1 = m+2 by ring] at h2
      push_cast [Nat.cast_sub (show j ≤ m+1 by omega), Nat.cast_sub hjm] at h1 h2
      linear_combination ((m:ℚ)+2) * h1 + ((m:ℚ)+1-j) * h2
    · have : j = m+2 := by omega
      subst this
      rw [Nat.choose_eq_zero_of_lt (show m < m+2 by omega)]
      push_cast; ring
  unfold G Fm
  rw [show m+2+2 = m+4 by ring, hy, hz, pow_succ]
  push_cast
  rw [hx, d3]
  rcases eq_or_ne ((m:ℚ)+2-j) 0 with h0 | h0
  · have hj2 : (j:ℚ) = m+2 := by linear_combination -h0
    rw [hj2]
    unfold P
    have a1 : (m:ℚ)+3-(m+2) = 1 := by ring
    have a2 : (m:ℚ)+2-(m+2) = 0 := by ring
    simp only [a1, a2, mul_zero, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_sub]
    field_simp
    ring
  · unfold P
    field_simp
    ring

lemma rec_ (m : ℕ) :
    ((m:ℚ)+2)^2*(m+3) * (∑ j ∈ range (m+3), Fm (m+2) j)
     + 3*((m:ℚ)+1)*(3*m+4)*(3*m+8) * (∑ j ∈ range (m+1), Fm m j) = 0 := by
  have h1 : ∑ j ∈ range (m+1), Fm m j = ∑ j ∈ range (m+3), Fm m j := by
    apply Finset.sum_subset (range_mono (by omega))
    intro x _ hx
    have : m < x := by simp at hx; omega
    simp [Fm, Nat.choose_eq_zero_of_lt this]
  rw [h1, mul_sum, mul_sum, ← sum_add_distrib,
    sum_congr rfl (fun j hj => step m j (mem_range.1 hj)), sum_range_sub]
  have : G m (m+3) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt (show m+2 < m+3 by omega)]; simp
  rw [this]; simp [G]

def S (m : ℕ) : ℚ := ∑ j ∈ range (m+1), Fm m j

def b (k : ℕ) : ℕ := (2*k).choose k * (3*k+1).choose k

lemma b_spec (k : ℕ) : b k * k.factorial ^ 3 * (2*k+1) = (3*k+1).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3*k+1 by omega)
  rw [show 2*k-k = k by omega] at h1
  rw [show 3*k+1-k = 2*k+1 by omega, Nat.factorial_succ (2*k)] at h2
  rw [← h2, ← h1, b]; ring

lemma S_even (k : ℕ) : S (2*k) = (-1)^k * 2 * (b k : ℚ) := by
  induction k with
  | zero => simp [S, Fm, b]
  | succ k ih =>
    have h := rec_ (2*k)
    change _ * S (2*k+2) + _ * S (2*k) = 0 at h
    have hb : (b (k+1) : ℚ) * ((k:ℚ)+1)^3 * (2*k+3)
        = (b k : ℚ) * (2*k+1) * (3*k+4) * (3*k+3) * (3*k+2) := by
      have e1 := b_spec (k+1)
      have e2 := b_spec k
      rw [show 3*(k+1)+1 = (3*k+1)+1+1+1 by ring, Nat.factorial_succ (3*k+1+1+1),
        Nat.factorial_succ (3*k+1+1), Nat.factorial_succ (3*k+1), ← e2, Nat.factorial_succ k] at e1
      have e3 : (b (k+1) * (k+1)^3 * (2*k+3)) * k.factorial^3
          = (b k * (2*k+1) * (3*k+4) * (3*k+3) * (3*k+2)) * k.factorial^3 := by
        linear_combination e1
      have := Nat.eq_of_mul_eq_mul_right (pow_pos k.factorial_pos 3) e3
      exact_mod_cast this
    have hb2 : (b (k+1) : ℚ) * ((k:ℚ)+1)^2 * (2*k+3)
        = 3 * (b k : ℚ) * (2*k+1) * (3*k+4) * (3*k+2) := by
      have : (k:ℚ)+1 ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      linear_combination hb
    rw [ih] at h
    rw [show 2*(k+1) = 2*k+2 by ring]
    have hne : (((2*k : ℕ):ℚ)+2)^2*(((2*k : ℕ):ℚ)+3) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    push_cast at h ⊢
    rw [pow_succ]
    linear_combination h + (8 * (-1:ℚ)^k) * hb2

lemma S_odd (k : ℕ) : S (2*k+1) = 0 := by
  induction k with
  | zero => norm_num [S, Fm, sum_range_succ, Nat.choose]
  | succ k ih =>
    have h := rec_ (2*k+1)
    change _ * S (2*k+1+2) + _ * S (2*k+1) = 0 at h
    rw [ih, mul_zero, add_zero] at h
    rw [show 2*(k+1)+1 = 2*k+1+2 by ring]
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

lemma a_eq (m : ℕ) : (OeisA364514.a (m+1) : ℚ) = - S m := by
  rw [OeisA364514.a, if_neg (by omega), sum_range_succ', S, ← sum_neg_distrib]
  push_cast
  rw [Nat.choose_eq_zero_of_lt (show m < m+1 by omega)]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, add_zero]
  apply sum_congr rfl
  intro j hj
  have hj : j ≤ m := by simp at hj; omega
  rw [Nat.choose_symm hj, Fm, pow_succ]
  ring

lemma a_odd (k : ℕ) : OeisA364514.a (2*k+1) = (-1)^(k+1) * 2 * (b k : ℤ) := by
  have : (OeisA364514.a (2*k+1) : ℚ) = (-1)^(k+1) * 2 * (b k : ℚ) := by
    rw [a_eq, S_even, pow_succ]; ring
  exact_mod_cast this

lemma a_even (k : ℕ) : OeisA364514.a (2*k+2) = 0 := by
  have : (OeisA364514.a (2*k+1+1) : ℚ) = 0 := by rw [a_eq, S_odd, neg_zero]
  exact_mod_cast this

def U (p m : ℕ) : ℕ := ∏ i ∈ (Ioc 0 m).filter (fun i => ¬ p ∣ i), i

lemma fact_split (p : ℕ) (hp : 0 < p) (m : ℕ) :
    m.factorial = p ^ (m/p) * (m/p).factorial * U p m := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    have hU : U p (m+1) = if p ∣ m+1 then U p m else (m+1) * U p m := by
      unfold U
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le m), filter_insert]
      by_cases h : p ∣ m+1
      · simp [h]
      · rw [if_pos h, if_neg h, prod_insert (by simp)]
    rw [Nat.factorial_succ, ih, hU, Nat.succ_div]
    split_ifs with h
    · have e : p * (m/p + 1) = m+1 := by
        have := Nat.mul_div_cancel' h
        rwa [Nat.succ_div, if_pos h] at this
      rw [pow_succ, Nat.factorial_succ, ← e]; ring
    · simp only [add_zero]; ring

lemma b_U (p J : ℕ) (hp : 0 < p) (K : ℕ) (hK : 2*K+1 = p*(2*J+1)) (h1 : K/p = J)
    (h3 : (3*K+1)/p = 3*J+1) : b K * U p K ^ 3 = b J * U p (3*K+1) := by
  have e1 := b_spec K
  rw [fact_split p hp (3*K+1), fact_split p hp K, h1, h3, hK, ← b_spec J] at e1
  have hc : 0 < p^(3*J+1) * J.factorial^3 * (2*J+1) := by
    have := J.factorial_pos
    positivity
  apply Nat.eq_of_mul_eq_mul_right hc
  rw [show p^(3*J+1) = (p^J)^3 * p by rw [← pow_mul, ← pow_succ]; congr 1; omega] at e1 ⊢
  linear_combination e1

section
variable {R : Type*} [CommRing R]

lemma prod_expand {ι : Type*} (s : Finset ι) (u : ι → R) (x : R) (hx : x^3 = 0) :
    2 * ∏ i ∈ s, (1 + x * u i)
      = 2 + 2*x*(∑ i ∈ s, u i) + x^2 * ((∑ i ∈ s, u i)^2 - ∑ i ∈ s, u i ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 + x * u a) * ih +
      (u a * ((∑ i ∈ s, u i)^2 - ∑ i ∈ s, u i ^ 2)) * hx
end

def A (p s : ℕ) : Finset ℕ := (Ioc 0 s).filter (fun i => ¬ p ∣ i)

lemma U_shift (p c s : ℕ) (hc : p ∣ c) : U p (c+s) = U p c * ∏ i ∈ A p s, (c+i) := by
  unfold U A
  simp only [prod_filter]
  rw [← prod_Ioc_consecutive _ (Nat.zero_le c) (Nat.le_add_right c s)]
  congr 1
  have := Finset.map_add_left_Ioc 0 s c
  rw [add_zero] at this
  rw [← this, prod_map]
  apply prod_congr rfl
  intro i _
  simp [Nat.dvd_add_right hc]

lemma U_blocks (p q L s : ℕ) (hq : p ∣ q) :
    U p (L*q+s) = (∏ j ∈ range L, ∏ i ∈ A p q, (j*q+i)) * ∏ i ∈ A p s, (L*q+i) := by
  rw [U_shift p (L*q) s (hq.mul_left L)]
  congr 1
  induction L with
  | zero => simp [U]
  | succ L ih =>
    rw [prod_range_succ, ← ih, Nat.succ_mul, U_shift p (L*q) q (hq.mul_left L)]

lemma A_pair {M : Type*} [CommMonoid M] (p q h : ℕ) (hq : p ∣ q) (hqh : q = 2*h+1) (f : ℕ → M) :
    ∏ i ∈ A p q, f i = ∏ i ∈ A p h, (f i * f (q-i)) := by
  have hd : ∀ i ≤ q, (p ∣ q - i ↔ p ∣ i) := fun i hi => Nat.dvd_sub_iff_right hi hq
  have hne : ∀ i ∈ A p q, i < q := by
    intro i hi
    simp only [A, mem_filter, mem_Ioc] at hi
    rcases lt_or_eq_of_le hi.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hq) hi.2
  rw [prod_mul_distrib, ← prod_filter_mul_prod_filter_not (A p q) (fun i => i ≤ h)]
  congr 1
  · apply prod_congr _ (fun _ _ => rfl)
    ext i
    simp only [A, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨⟨h1, by omega⟩, h2⟩, h3⟩
  · apply prod_nbij' (fun i => q - i) (fun i => q - i)
    · intro i hi
      rw [mem_filter] at hi
      have := hne i hi.1
      simp only [A, mem_filter, mem_Ioc] at hi ⊢
      refine ⟨by omega, ?_⟩
      rw [hd i (by omega)]; exact hi.1.2
    · intro i hi
      simp only [A, mem_filter, mem_Ioc] at hi ⊢
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hd i (by omega)]; exact hi.2
    · intro i hi
      rw [mem_filter] at hi
      have := hne i hi.1
      omega
    · intro i hi
      simp only [A, mem_filter, mem_Ioc] at hi
      omega
    · intro i hi
      rw [mem_filter] at hi
      have := hne i hi.1
      congr 1; omega

lemma main (p r t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) (q h : ℕ) (hq : q = p^r)
    (hqh : q = 2*h+1) :
    ((U p ((3*t+1)*q + h) : ℕ) : ZMod (q^3)) = (-1)^(p/2) * ((U p (t*q+h) : ℕ) : ZMod (q^3))^3 := by
  have hpq : p ∣ q := hq ▸ dvd_pow_self p (by omega)
  set Q : ZMod (q^3) := (q : ZMod (q^3)) with hQ
  have hQ3 : Q^3 = 0 := by
    rw [hQ, ← Nat.cast_pow]; exact ZMod.natCast_self _
  set v : ℕ → ZMod (q^3) := fun i => (i : ZMod (q^3))⁻¹ with hvdef
  have hunit : ∀ k : ℕ, ¬ p ∣ k → (k : ZMod (q^3)) * v k = 1 := by
    intro k hk
    apply ZMod.coe_mul_inv_eq_one
    rw [hq]
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.pow_right
    exact ((hp.coprime_iff_not_dvd).2 hk).symm
  have h2 := hunit 2 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have h3 := hunit 3 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  push_cast at h2 h3
  have hA : ∀ s, ∀ i ∈ A p s, ¬ p ∣ i ∧ i ≤ s := by
    intro s i hi
    simp only [A, mem_filter, mem_Ioc] at hi
    exact ⟨hi.2, hi.1.2⟩
  have hhq : h ≤ q := by omega
  have hsubunit : ∀ i ∈ A p h, ((q:ZMod (q^3)) - i) * v (q-i) = 1 := by
    intro i hi
    have hi' := hA h i hi
    have := hunit (q-i) (by rw [Nat.dvd_sub_iff_right (by omega) hpq]; exact hi'.1)
    rwa [Nat.cast_sub (by omega)] at this
  have hrefl : ∀ i ∈ A p h, Q^2 * v (q-i) = - (Q^2 * v i) := by
    intro i hi
    have a := hunit i (hA h i hi).1
    have b := hsubunit i hi
    rw [← hQ] at b
    linear_combination (-(Q^2 * v (q-i))) * a - (Q^2 * v i) * b + (v i * v (q-i)) * hQ3

  have hS : ∑ i ∈ A p q, Q^2 * v i ^ 2 = 0 := by
    let σ : ℕ → ℕ := fun i => if i ≤ h then 2*i else 2*i - q
    have hmaps : ∀ i ∈ A p q, σ i ∈ A p q := by
      intro i hi
      have hi' := hA q i hi
      have hlt : i < q := lt_of_le_of_ne hi'.2 (fun e => hi'.1 (e ▸ hpq))
      have h0 : 0 < i := by
        simp only [A, mem_filter, mem_Ioc] at hi; exact hi.1.1
      have h2i : ¬ p ∣ 2*i := by
        intro hd
        rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · exact hi'.1 h
      simp only [A, mem_filter, mem_Ioc, σ]
      split_ifs with hc
      · exact ⟨by omega, h2i⟩
      · refine ⟨by omega, ?_⟩
        intro hd
        apply h2i
        have := Nat.dvd_add hd hpq
        rwa [Nat.sub_add_cancel (by omega)] at this
    have hinj : Set.InjOn σ (A p q) := by
      intro x hx y hy e
      have hx' := hA q x hx
      have hy' := hA q y hy
      simp only [σ] at e
      split_ifs at e <;> omega
    have himg : (A p q).image σ = A p q :=
      eq_of_subset_of_card_le (image_subset_iff.2 hmaps) (card_image_of_injOn hinj).ge
    have hsum : ∑ i ∈ A p q, Q^2 * v (σ i) ^ 2 = ∑ i ∈ A p q, Q^2 * v i ^ 2 := by
      conv_rhs => rw [← himg]
      rw [sum_image hinj]
    have hpt : ∀ i ∈ A p q, Q^2 * v i ^ 2 = 4 * (Q^2 * v (σ i) ^ 2) := by
      intro i hi
      have a := hunit i (hA q i hi).1
      have b := hunit (σ i) (hA q _ (hmaps i hi)).1
      obtain ⟨e, he⟩ : ∃ e : ZMod (q^3), ((σ i : ℕ) : ZMod (q^3)) = 2 * (i : ZMod (q^3)) - e * Q := by
        simp only [σ]
        split_ifs with hc
        · exact ⟨0, by push_cast; ring⟩
        · refine ⟨1, ?_⟩
          rw [Nat.cast_sub (by omega), hQ]; push_cast; ring
      set s : ZMod (q^3) := ((σ i : ℕ) : ZMod (q^3))
      set w := v (σ i)
      set x : ZMod (q^3) := (i : ZMod (q^3))
      set u := v i
      have key : Q^2 * s^2 = Q^2 * (4 * x^2) := by
        rw [he]; linear_combination (e^2 * Q - 4 * e * x) * hQ3
      have e1 : Q^2 * u^2 = Q^2 * u^2 * (s*w)^2 := by rw [b]; ring
      have e2 : 4 * (Q^2 * w^2) = 4 * (Q^2 * w^2) * (x*u)^2 := by rw [a]; ring
      rw [e1, e2]
      linear_combination (u^2 * w^2) * key
    have : ∑ i ∈ A p q, Q^2 * v i ^ 2 = 4 * ∑ i ∈ A p q, Q^2 * v i ^ 2 := by
      conv_rhs => rw [← hsum, mul_sum]
      exact sum_congr rfl hpt
    linear_combination (-(v 3)) * this - (∑ i ∈ A p q, Q^2 * v i ^ 2) * h3
  have hT2 : Q^2 * ∑ i ∈ A p h, v i ^ 2 = 0 := by
    have e := A_pair (M := Multiplicative (ZMod (q^3))) p q h hpq hqh
      (fun i => Multiplicative.ofAdd (Q^2 * v i ^ 2))
    simp only [← ofAdd_add, ← ofAdd_sum] at e
    have e' := Multiplicative.ofAdd.injective e
    rw [hS] at e'
    have : ∑ i ∈ A p h, (Q^2 * v i ^ 2 + Q^2 * v (q-i) ^ 2)
        = 2 * (Q^2 * ∑ i ∈ A p h, v i ^ 2) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      have := hrefl i hi
      linear_combination (v (q-i) - v i) * this
    rw [this] at e'
    linear_combination (-(v 2)) * e' - (Q^2 * ∑ i ∈ A p h, v i ^ 2) * h2
  have hS1 : Q * ∑ i ∈ A p q, v i = 0 := by
    have e := A_pair (M := Multiplicative (ZMod (q^3))) p q h hpq hqh
      (fun i => Multiplicative.ofAdd (v i))
    simp only [← ofAdd_add, ← ofAdd_sum] at e
    rw [Multiplicative.ofAdd.injective e, mul_sum]
    have : ∀ i ∈ A p h, Q * (v i + v (q-i)) = -(Q^2 * v i ^ 2) := by
      intro i hi
      have a := hunit i (hA h i hi).1
      have b := hsubunit i hi
      rw [← hQ] at b
      have c : v i + v (q-i) = Q * (v i * v (q-i)) := by
        linear_combination (-(v (q-i))) * a - (v i) * b
      have d := hrefl i hi
      rw [c]
      linear_combination (v i) * d
    rw [sum_congr rfl this, sum_neg_distrib, ← mul_sum, hT2, neg_zero]
  have hfac : ∀ (s : ℕ) (z : ZMod (q^3)),
      ∏ i ∈ A p s, (z * Q + (i:ZMod (q^3))) = (∏ i ∈ A p s, (i:ZMod (q^3))) * ∏ i ∈ A p s, (1 + (z*Q) * v i) := by
    intro s z
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have a := hunit i (hA s i hi).1
    linear_combination (-(z*Q)) * a
  have hx3 : ∀ z : ZMod (q^3), (z*Q)^3 = 0 := fun z => by rw [mul_pow, hQ3, mul_zero]
  set H := ∏ i ∈ A p h, (i:ZMod (q^3)) with hH
  set H0 := ∏ i ∈ A p q, (i:ZMod (q^3)) with hH0
  set y := Q * ∑ i ∈ A p h, v i with hy
  set E : ZMod (q^3) → ZMod (q^3) := fun w => 1 + w + w^2 * v 2 with hE
  have hfull : ∀ z : ZMod (q^3), ∏ i ∈ A p q, (z * Q + (i:ZMod (q^3))) = H0 := by
    intro z
    have e := prod_expand (A p q) v (z*Q) (hx3 z)
    have : ∏ i ∈ A p q, (1 + (z*Q) * v i) = 1 := by
      have hS' : Q^2 * ∑ i ∈ A p q, v i ^ 2 = 0 := by rw [mul_sum]; exact hS
      have e' : 2 * ∏ i ∈ A p q, (1 + (z*Q) * v i) = 2 := by
        rw [e]
        linear_combination (2*z + z^2 * (Q * ∑ i ∈ A p q, v i)) * hS1 - z^2 * hS'
      linear_combination (v 2) * e' + (1 - ∏ i ∈ A p q, (1 + (z*Q) * v i)) * h2
    rw [hfac, this, mul_one]
  have hhalf : ∀ z : ZMod (q^3), ∏ i ∈ A p h, (1 + (z*Q) * v i) = E (z*y) := by
    intro z
    have e := prod_expand (A p h) v (z*Q) (hx3 z)
    have e' : 2 * ∏ i ∈ A p h, (1 + (z*Q) * v i) = 2 + 2 * (z*y) + (z*y)^2 := by
      rw [e, hy]; linear_combination (-(z^2)) * hT2
    simp only [hE]
    linear_combination (v 2) * e' + (1 + z*y - ∏ i ∈ A p h, (1 + (z*Q) * v i)) * h2
  have hy3 : y^3 = 0 := by rw [hy, mul_pow, hQ3, zero_mul]
  have hEadd : ∀ a b : ZMod (q^3), E (a*y) * E (b*y) = E ((a+b)*y) := by
    intro a b
    simp only [hE]
    linear_combination (a*b*(a+b) * v 2 + a^2*b^2*(v 2)^2 * y) * hy3 - (a*b*y^2) * h2
  have hU : ∀ L : ℕ, ((U p (L*q+h) : ℕ) : ZMod (q^3)) = H0^L * (H * E ((L:ZMod (q^3))*y)) := by
    intro L
    rw [U_blocks p q L h hpq]
    push_cast
    rw [← hQ]
    simp only [hfull]
    rw [prod_const, card_range, hfac, hhalf]
  have hP0 : H0 = (-1)^(A p h).card * H^2 * E ((-1)*y) := by
    rw [← hhalf, hH0, A_pair p q h hpq hqh, hH, ← prod_pow, ← prod_const,
      ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have a := hunit i (hA h i hi).1
    rw [Nat.cast_sub (le_trans (hA h i hi).2 hhq), ← hQ]
    linear_combination (-((i:ZMod (q^3)) * Q)) * a
  have hsign : (-1 : ZMod (q^3))^(A p h).card = (-1)^(p/2) := by
    have e := A_pair (M := Multiplicative ℕ) p q h hpq hqh (fun _ => Multiplicative.ofAdd 1)
    simp only [← ofAdd_add, ← ofAdd_sum] at e
    have e' := Multiplicative.ofAdd.injective e
    simp only [sum_const, smul_eq_mul, mul_one] at e'
    have hc : (A p q).card + q/p = q := by
      have := card_filter_add_card_filter_not (s := Ioc 0 q) (fun i => p ∣ i)
      rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] at this
      unfold A; omega
    have hqp : q/p = p^(r-1) := by
      rw [hq]
      conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    have hqq : q = p^(r-1) * p := by rw [hq, ← pow_succ]; congr 1; omega
    obtain ⟨g, hg⟩ := hp.odd_of_ne_two (by omega)
    have hcard : (A p h).card = p^(r-1) * (p/2) := by
      have hg2 : p/2 = g := by omega
      have : q = p^(r-1) * (2*g) + p^(r-1) := by
        conv_lhs => rw [hqq]
        conv_lhs => arg 2; rw [hg]
        ring
      rw [hg2]
      have e2 : p^(r-1) * (2*g) = 2 * (p^(r-1) * g) := by ring
      omega
    have hodd : Odd (p^(r-1)) := (hp.odd_of_ne_two (by omega)).pow
    rw [hcard, pow_mul, hodd.neg_one_pow]
  rw [hU, hU, ← hsign]
  have cube : ∀ w : ZMod (q^3), w^3 = w*w*w := fun w => by ring
  have hE3 : E (((3*t+1 : ℕ) : ZMod (q^3))*y) = E ((t:ZMod (q^3))*y)^3 * E (1*y) := by
    rw [cube, hEadd, hEadd, hEadd]; push_cast; ring_nf
  have hEneg : E (1*y) * E ((-1)*y) = 1 := by
    rw [hEadd]; simp [hE]
  have hpow : H0^(3*t+1) = (H0^t)^3 * H0 := by ring
  rw [hE3, hpow]
  linear_combination (H0^t)^3 * H * E ((t:ZMod (q^3))*y)^3 * E (1*y) * hP0
    + (H0^t)^3 * H^3 * E ((t:ZMod (q^3))*y)^3 * (-1)^(A p h).card * hEneg

lemma U_coprime (p m r : ℕ) (hp : p.Prime) : Nat.Coprime (U p m) ((p^r)^3) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.pow_right
  refine Finset.prod_induction _ (fun x => Nat.Coprime x p) (fun a b ha hb => ha.mul_left hb)
    (Nat.coprime_one_left p) ?_
  intro i hi
  exact ((hp.coprime_iff_not_dvd).2 (mem_filter.1 hi).2).symm

end Sol

open Sol in
theorem solution : type_of% @_root_.OeisA364514.supercongruence := by
  intro p hp hp5 n r hn hr
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpr : p^r = p^(r-1) * p := by rw [← pow_succ]; congr 1; omega
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · have key : ∀ s, OeisA364514.a (n * p^s) = 0 := by
      intro s
      have : 0 < t * p^s := Nat.mul_pos (by omega) (pow_pos hp.pos _)
      obtain ⟨k, hk⟩ : ∃ k, t * p^s = k+1 := ⟨t*p^s - 1, by omega⟩
      rw [show n * p^s = 2*k+2 by rw [ht]; linear_combination 2 * hk]
      exact a_even k
    rw [key, key]
  · obtain ⟨h, hh⟩ : Odd (p^r) := hodd.pow
    obtain ⟨J, hJ⟩ : Odd (n * p^(r-1)) := Odd.mul ⟨t, ht⟩ hodd.pow
    obtain ⟨g, hg⟩ := hodd
    set K := p*J + g with hKdef
    have hN : n * p^r = 2*K+1 := by
      rw [hpr, ← mul_assoc, hJ, hKdef]
      have e : (2*J+1)*p = 2*(p*J) + p := by ring
      omega
    have hK1 : K = t * p^r + h := by
      have : 2*K+1 = (2*t+1)*(2*h+1) := by rw [← hN, ht, hh]
      rw [hh]; nlinarith
    have hKd : K / p = J := by
      rw [hKdef, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have h3K : 3*K+1 = p*(3*J+1) + g := by rw [hKdef, mul_add p, mul_one, show p*(3*J) = 3*(p*J) by ring]; omega
    have h3d : (3*K+1) / p = 3*J+1 := by
      rw [h3K, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hbu := b_U p J hp.pos K (by rw [← hN, hpr, ← mul_assoc, hJ]; ring) hKd h3d
    have hm := main p r t hp hp5 hr (p^r) h rfl hh
    rw [show (3*t+1)*p^r + h = 3*K+1 by rw [hK1, hh]; ring, ← hK1] at hm
    have hz : ((p:ℤ))^(3*r) = (((p^r)^3 : ℕ) : ℤ) := by push_cast; rw [← pow_mul, mul_comm]
    rw [hz, ← ZMod.intCast_eq_intCast_iff, hN, hJ, a_odd, a_odd]
    have hunit : IsUnit ((U p K : ℕ) : ZMod ((p^r)^3)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (U_coprime p K r hp)
    apply (hunit.pow 3).mul_right_cancel
    have hbu' := congrArg (fun x : ℕ => (x : ZMod ((p^r)^3))) hbu
    push_cast at hbu' ⊢
    have hsign : (-1 : ZMod ((p^r)^3))^(K+1) * (-1)^(p/2) = (-1)^(J+1) := by
      rw [← pow_add, show p/2 = g by omega,
        show K+1+g = (J+1) + 2*(g*J + g) by rw [hKdef, hg]; ring, pow_add, pow_mul]
      simp
    rw [← hsign]
    linear_combination (-1 : ZMod ((p^r)^3))^(K+1) * 2 * hbu' +
      (-1 : ZMod ((p^r)^3))^(K+1) * 2 * (b J : ZMod ((p^r)^3)) * hm
