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
import Blackdrome.Statements.OEIS_A361710_1

open Finset

namespace BdrAux

def S (n : ℕ) (f : ℕ → ℚ) : ℚ := ∑ k ∈ range (n+1), (-1)^k * (n.choose k : ℚ)^3 * f k

lemma rsx_cert (n : ℕ) (α β : ℚ) (f g Q : ℕ → ℚ)
    (h : ∀ k : ℕ, α * f k * (((n:ℚ)+2)*((n:ℚ)+1))^3
      + β * g k * (((n:ℚ)+2-k)*((n:ℚ)+1-k))^3 + ((n:ℚ)+2-k)^3 * Q (k+1) + (k:ℚ)^3 * Q k = 0) :
    α * S (n+2) f + β * S n g = 0 := by
  have hD : (((n:ℚ)+2)*((n:ℚ)+1))^3 ≠ 0 := by positivity
  have hS : S n g = ∑ k ∈ range (n+2+1), (-1)^k * (n.choose k : ℚ)^3 * g k := by
    unfold S
    apply sum_subset (range_mono (by omega))
    intro x _ hx
    rw [Nat.choose_eq_zero_of_lt (by simpa using hx)]; simp
  rw [hS]; unfold S
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  set G : ℕ → ℚ := fun k => (-1)^k * ((n+2).choose k : ℚ)^3 * (k:ℚ)^3 * Q k / (((n:ℚ)+2)*((n:ℚ)+1))^3 with hG
  have rsx_key : ∀ k ∈ range (n+2+1), α * ((-1)^k * ((n+2).choose k : ℚ)^3 * f k)
      + β * ((-1)^k * (n.choose k : ℚ)^3 * g k) = G (k+1) - G k := by
    intro k hk
    have hk' : k ≤ n+2 := by simp at hk; omega
    have h1 : (n.choose k : ℚ) * (((n:ℚ)+2)*((n:ℚ)+1))
        = ((n+2).choose k : ℚ) * (((n:ℚ)+2-k)*((n:ℚ)+1-k)) := by
      have e1 := Nat.choose_mul_succ_eq n k
      have e2 := Nat.choose_mul_succ_eq (n+1) k
      have c2 : (((n+1).choose k : ℕ) : ℚ) * ((n:ℚ)+2) = ((n+2).choose k : ℚ) * ((n:ℚ)+2-k) := by
        have := congrArg (fun x : ℕ => (x:ℚ)) e2
        simp only [Nat.cast_mul] at this
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this ⊢; linear_combination this
      by_cases hk1 : k ≤ n+1
      · have c1 : (n.choose k : ℚ) * ((n:ℚ)+1) = ((n+1).choose k : ℚ) * ((n:ℚ)+1-k) := by
          have := congrArg (fun x : ℕ => (x:ℚ)) e1
          simp only [Nat.cast_mul] at this
          rw [Nat.cast_sub hk1] at this
          push_cast at this ⊢; linear_combination this
        linear_combination ((n:ℚ)+2) * c1 + ((n:ℚ)+1-k) * c2
      · have : k = n+2 := by omega
        subst this
        rw [Nat.choose_eq_zero_of_lt (by omega : n < n+2)]
        push_cast; ring
    have h2 : ((n+2).choose (k+1) : ℚ) * ((k:ℚ)+1) = ((n+2).choose k : ℚ) * ((n:ℚ)+2-k) := by
      have := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_succ_right_eq (n+2) k)
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub hk'] at this
      push_cast at this ⊢; linear_combination this
    have hG1 : G (k+1) = -((-1)^k * ((n+2).choose k : ℚ)^3 * ((n:ℚ)+2-k)^3 * Q (k+1)) / (((n:ℚ)+2)*((n:ℚ)+1))^3 := by
      simp only [hG]
      congr 1
      have h3 := congrArg (fun x => x^3) h2
      simp only [mul_pow] at h3
      push_cast
      rw [pow_succ]
      linear_combination (-(-1:ℚ)^k * Q (k+1)) * h3
    rw [hG1]; simp only [hG]
    rw [div_sub_div_same, eq_div_iff hD]
    have h4 := congrArg (fun x => x^3) h1
    simp only [mul_pow] at h4 h ⊢
    linear_combination ((-1:ℚ)^k * β * g k) * h4 + ((-1:ℚ)^k * ((n+2).choose k : ℚ)^3) * h k
  rw [sum_congr rfl rsx_key, sum_range_sub]
  simp [hG, Nat.choose_eq_zero_of_lt (by omega : n+2 < n+2+1)]

def A (m : ℕ) : ℚ := (-1)^m * ((3*m).factorial : ℚ) / (m.factorial : ℚ)^3
def B (m : ℕ) : ℚ := (-1)^m * ((3*m+1).factorial : ℚ) / ((m.factorial : ℚ)^3 * (2*m+1))

lemma rsx_U1 (m : ℕ) : S (2*m) (fun _ => 1) = A m := by
  induction m with
  | zero => simp [S, A]
  | succ m ih =>
    have c := rsx_cert (2*m) ((((2*m:ℕ):ℚ)+2)^2) (3*(3*((2*m:ℕ):ℚ)+2)*(3*((2*m:ℕ):ℚ)+4)) (fun _ => 1) (fun _ => 1)
      (fun k => let n : ℚ := ((2*m:ℕ):ℚ); let x : ℚ := k
        (n+1)*(n+2)*(-116 + -218*n + -136*n^2 + -28*n^3)
        + (414 + 1113*n + 1107*n^2 + 483*n^3 + 78*n^4)*x
        + (-294 + -594*n + -396*n^2 + -87*n^3)*x^2
        + (96 + 132*n + 45*n^2)*x^3 + (-12 + -9*n)*x^4) (by intro k; push_cast; ring)
    rw [ih] at c
    rw [show 2*(m+1) = 2*m+2 by ring]
    have h0 : (((2*m:ℕ):ℚ)+2)^2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    have e : (((2*m:ℕ):ℚ)+2)^2 * A (m+1) = -(3*(3*((2*m:ℕ):ℚ)+2)*(3*((2*m:ℕ):ℚ)+4) * A m) := by
      unfold A
      rw [show 3*(m+1) = 3*m+1+1+1 by ring]
      simp only [Nat.factorial_succ]
      have : (m.factorial : ℚ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [e]; linear_combination c

lemma rsx_Z1 (m : ℕ) : S (2*m+1) (fun k => ((2*m+1 : ℕ):ℚ) - 2*k) = 2*((2*m+1 : ℕ):ℚ) * B m := by
  induction m with
  | zero => simp [S, B, sum_range_succ] <;> norm_num
  | succ m ih =>
    have c := rsx_cert (2*m+1) ((((2*m+1:ℕ):ℚ)+1)^2) (3*(3*((2*m+1:ℕ):ℚ)+1)*(3*((2*m+1:ℕ):ℚ)+5))
      (fun k => ((2*m+1+2 : ℕ):ℚ) - 2*k) (fun k => ((2*m+1 : ℕ):ℚ) - 2*k)
      (fun k => let n : ℚ := ((2*m+1:ℕ):ℚ); let x : ℚ := k
        (n+1)*(n+2)*(-198 + -512*n + -478*n^2 + -192*n^3 + -28*n^4)
        + (1199 + 4015*n + 5270*n^2 + 3395*n^3 + 1075*n^4 + 134*n^5)*x
        + (-1440 + -3774*n + -3651*n^2 + -1548*n^3 + -243*n^4)*x^2
        + (860 + 1651*n + 1046*n^2 + 219*n^3)*x^3 + (-255 + -318*n + -99*n^2)*x^4
        + (30 + 18*n)*x^5) (by intro k; push_cast; ring)
    rw [ih] at c
    rw [show 2*(m+1)+1 = 2*m+1+2 by ring]
    have h0 : (((2*m+1:ℕ):ℚ)+1)^2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    have e : (((2*m+1:ℕ):ℚ)+1)^2 * (2*((2*m+1+2 : ℕ):ℚ) * B (m+1))
        = -(3*(3*((2*m+1:ℕ):ℚ)+1)*(3*((2*m+1:ℕ):ℚ)+5) * (2*((2*m+1 : ℕ):ℚ) * B m)) := by
      unfold B
      rw [show 3*(m+1)+1 = 3*m+1+1+1+1 by ring]
      rw [Nat.factorial_succ (3*m+1+1+1), Nat.factorial_succ (3*m+1+1), Nat.factorial_succ (3*m+1), Nat.factorial_succ m]
      have : (m.factorial : ℚ) ≠ 0 := by positivity
      have : (2*(m:ℚ)+1) ≠ 0 := by positivity
      have : (2*((m:ℚ)+1)+1) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [e]; linear_combination c

lemma rsx_V1 (m : ℕ) : S (2*m+2) (fun k => (k:ℚ)*(((2*m+2 : ℕ):ℚ)-k)) = ((2*m+2 : ℕ):ℚ)^2 * A (m+1) / 3 := by
  have c := rsx_cert (2*m) 1 ((3*((2*m:ℕ):ℚ)+2)*(3*((2*m:ℕ):ℚ)+4)) (fun k => (k:ℚ)*(((2*m+2 : ℕ):ℚ)-k)) (fun _ => 1)
      (fun k => let n : ℚ := ((2*m:ℕ):ℚ); let x : ℚ := k
        (n+1)*(n+2)*(-38 + -71*n + -44*n^2 + -9*n^3)
        + (138 + 371*n + 369*n^2 + 161*n^3 + 26*n^4)*x
        + (-98 + -198*n + -132*n^2 + -29*n^3)*x^2
        + (32 + 44*n + 15*n^2)*x^3 + (-4 + -3*n)*x^4) (by intro k; push_cast; ring)
  rw [rsx_U1] at c
  have e : ((2*m+2 : ℕ):ℚ)^2 * A (m+1) / 3 = -((3*((2*m:ℕ):ℚ)+2)*(3*((2*m:ℕ):ℚ)+4) * A m) := by
    unfold A
    rw [show 3*(m+1) = 3*m+1+1+1 by ring]
    simp only [Nat.factorial_succ]
    have : (m.factorial : ℚ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [e]; linear_combination c

lemma rsx_refl (n : ℕ) (f : ℕ → ℚ) : S n f = (-1)^n * S n (fun k => f (n-k)) := by
  unfold S
  rw [← sum_range_reflect, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simp at hk; omega
  rw [show n+1-1-k = n-k by omega, Nat.choose_symm hk']
  have : (-1:ℚ)^(n-k) = (-1)^n * (-1)^k := by
    have h1 : (-1:ℚ)^n = (-1)^(n-k) * (-1)^k := by rw [← pow_add]; congr 1; omega
    rw [h1, mul_assoc, ← mul_pow]; simp
  rw [this]; ring

lemma rsx_aS (n : ℕ) (hn : 0 < n) : (OeisA361710.a n : ℚ) =
    S n (fun _ => 1) / 2 - S n (fun k => (k:ℚ)*((n:ℚ)-k)) / (n:ℚ)^2 + S n (fun k => (n:ℚ) - 2*k) / (2*n) := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have : (OeisA361710.a n : ℚ) = S n (fun k => (((n:ℚ)-k)/n)^2) := by
    unfold S OeisA361710.a
    rw [sum_range_succ]
    simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    push_cast
    apply sum_congr rfl
    intro k hk
    have hk' : k < n := mem_range.1 hk
    have e := Nat.choose_mul_succ_eq (n-1) k
    rw [show n-1+1 = n by omega] at e
    have c : (((n-1).choose k : ℕ):ℚ) = (n.choose k : ℚ) * (((n:ℚ)-k)/n) := by
      have := congrArg (fun x : ℕ => (x:ℚ)) e
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub hk'.le] at this
      field_simp; linear_combination this
    rw [c]; ring
  rw [this]; unfold S
  rw [sum_div, sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  field_simp; ring

lemma rsx_aEven (m : ℕ) (hm : 0 < m) : (OeisA361710.a (2*m) : ℚ) = A m / 6 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  rw [rsx_aS _ (by omega), rsx_U1, show 2*(j+1) = 2*j+2 by ring, rsx_V1]
  have hz : S (2*j+2) (fun k => ((2*j+2 : ℕ):ℚ) - 2*k) = 0 := by
    have h := rsx_refl (2*j+2) (fun k => ((2*j+2 : ℕ):ℚ) - 2*k)
    rw [Even.neg_one_pow ⟨j+1, by ring⟩, one_mul] at h
    have : S (2*j+2) (fun k => ((2*j+2 : ℕ):ℚ) - 2*((2*j+2-k : ℕ):ℚ))
        = - S (2*j+2) (fun k => ((2*j+2 : ℕ):ℚ) - 2*k) := by
      unfold S; rw [← sum_neg_distrib]; apply sum_congr rfl
      intro k hk
      have hk' : k ≤ 2*j+2 := by simp at hk; omega
      simp only [Nat.cast_sub hk']; ring
    rw [this] at h; linarith
  rw [hz]
  have : ((2*j+2 : ℕ):ℚ) ≠ 0 := by positivity
  field_simp; ring

lemma rsx_aOdd (m : ℕ) : (OeisA361710.a (2*m+1) : ℚ) = B m := by
  have hodd : (-1:ℚ)^(2*m+1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  have zero : ∀ f : ℕ → ℚ, (∀ k ≤ 2*m+1, f (2*m+1-k) = f k) → S (2*m+1) f = 0 := by
    intro f hf
    have h := rsx_refl (2*m+1) f
    have : S (2*m+1) (fun k => f (2*m+1-k)) = S (2*m+1) f := by
      unfold S; apply sum_congr rfl
      intro k hk
      simp only [hf k (by simp at hk; omega)]
    rw [this, hodd] at h; linarith
  rw [rsx_aS _ (by omega), zero (fun _ => 1) (fun _ _ => rfl),
    zero (fun k => (k:ℚ)*(((2*m+1 : ℕ):ℚ)-k)) (fun k hk => by
      simp only [Nat.cast_sub hk]; ring), rsx_Z1]
  have : ((2*m+1 : ℕ):ℚ) ≠ 0 := by positivity
  field_simp; ring

def U (p n : ℕ) : ℕ := ∏ j ∈ (Icc 1 n).filter (fun j => ¬ p ∣ j), j

lemma rsx_fsucc (p n : ℕ) : (Icc 1 (n+1)).filter (fun j => ¬ p ∣ j)
    = if p ∣ n+1 then (Icc 1 n).filter (fun j => ¬ p ∣ j)
      else insert (n+1) ((Icc 1 n).filter (fun j => ¬ p ∣ j)) := by
  rw [← insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
  split_ifs <;> simp_all

lemma rsx_fact (p : ℕ) (hp : 0 < p) (n : ℕ) : n.factorial = p^(n/p) * (n/p).factorial * U p n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    unfold U at *
    rw [rsx_fsucc, Nat.factorial_succ, ih, Nat.succ_div]
    split_ifs with h
    · have e : p * (n/p + 1) = n+1 := by
        have := Nat.mul_div_cancel' h
        rwa [Nat.succ_div, if_pos h] at this
      rw [← e, pow_succ, Nat.factorial_succ]; ring
    · rw [prod_insert (by simp)]; simp only [add_zero]; ring

lemma rsx_shift (p T y : ℕ) (h : p ∣ T) :
    U p (T+y) = U p T * ∏ j ∈ (Icc 1 y).filter (fun j => ¬ p ∣ j), (T+j) := by
  induction y with
  | zero => simp
  | succ y ih =>
    unfold U at *
    rw [show T+(y+1) = (T+y)+1 by ring, rsx_fsucc p (T+y), rsx_fsucc p y]
    have : p ∣ T+y+1 ↔ p ∣ y+1 := by rw [add_assoc]; exact Nat.dvd_add_right h
    by_cases hy : p ∣ y+1
    · rw [if_pos hy, if_pos (this.2 hy), ih]
    · rw [if_neg hy, if_neg (mt this.1 hy), prod_insert (by simp), prod_insert (by simp), ih]; ring

lemma rsx_split (p h : ℕ) (hM : p ∣ 2*h+1) {R : Type*} [CommMonoid R] (g : ℕ → R) :
    ∏ j ∈ (Icc 1 (2*h+1)).filter (fun j => ¬ p ∣ j), g j
    = (∏ j ∈ (Icc 1 h).filter (fun j => ¬ p ∣ j), g j)
      * ∏ j ∈ (Icc 1 h).filter (fun j => ¬ p ∣ j), g (2*h+1-j) := by
  have rsx_key : ∀ j ≤ 2*h+1, (p ∣ 2*h+1-j ↔ p ∣ j) := fun j hj =>
    ⟨fun d => by
      have := Nat.dvd_sub hM d
      rwa [Nat.sub_sub_self hj] at this, fun d => Nat.dvd_sub hM d⟩
  have e : (Icc 1 (2*h+1)).filter (fun j => ¬ p ∣ j)
      = (Icc 1 h).filter (fun j => ¬ p ∣ j) ∪ ((Icc 1 h).filter (fun j => ¬ p ∣ j)).image (fun j => 2*h+1-j) := by
    ext x
    simp only [mem_union, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x ≤ h
      · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
      · have : x ≠ 2*h+1 := fun e => h3 (e ▸ hM)
        refine Or.inr ⟨2*h+1-x, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rwa [rsx_key x h2]
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rwa [rsx_key y (by omega)]
  rw [e, prod_union, prod_image]
  · intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at ha hb hab; omega
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_Icc, mem_image] at hx hx'
    obtain ⟨y, hy, rfl⟩ := hx'; omega

lemma rsx_expand {R : Type*} [CommRing R] (y : R) (hy : y^3 = 0) (s : Finset ℕ) (w : ℕ → R) :
    2 * ∏ j ∈ s, (1 + y * w j) = 2 + 2*y*(∑ j ∈ s, w j) + y^2*((∑ j ∈ s, w j)^2 - ∑ j ∈ s, (w j)^2) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 + y * w a) * ih + (w a * ((∑ j ∈ s, w j)^2 - ∑ j ∈ s, (w j)^2)) * hy

section
variable (p k t : ℕ) [Fact p.Prime]

lemma rsx_unit_iff (hk : 0 < k) (j : ℕ) : IsUnit (j : ZMod (p^k)) ↔ ¬ p ∣ j := by
  have hp : p.Prime := Fact.out
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd]

lemma rsx_sumsq (hp5 : 5 ≤ p) (hk : 0 < k) :
    ∑ j ∈ range (t * p^k), (if ¬ p ∣ j then (Ring.inverse (j : ZMod (p^k)))^2 else 0) = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set g : ZMod (p^k) → ZMod (p^k) := fun x => (Ring.inverse x)^2 with hg
  have g0 : ∀ j : ℕ, (if ¬ p ∣ j then (Ring.inverse (j : ZMod (p^k)))^2 else 0) = g j := by
    intro j
    split_ifs with h
    · simp only [hg]; rw [Ring.inverse_non_unit _ (mt (rsx_unit_iff p k hk j).1 (not_not.2 h))]; simp
    · rfl
  simp only [g0]
  have full : ∑ j ∈ range (p^k), g j = ∑ x : ZMod (p^k), g x := by
    apply sum_bij' (fun (j:ℕ) _ => (j : ZMod (p^k))) (fun x _ => x.val)
    · intro a _; simp
    · intro a _; simpa using ZMod.val_lt a
    · intro a ha; exact ZMod.val_cast_of_lt (mem_range.1 ha)
    · intro a _; simp
    · intro a _; rfl
  have per : ∀ t, ∑ j ∈ range (t * p^k), g j = t * ∑ x : ZMod (p^k), g x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [add_mul, one_mul, sum_range_add, ih]
      have : ∑ x ∈ range (p^k), g ((t * p^k + x : ℕ) : ZMod (p^k)) = ∑ x ∈ range (p^k), g x := by
        apply sum_congr rfl; intro x _
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      rw [this, full]; push_cast; ring
  rw [per]
  have h2 : IsUnit ((2:ℕ) : ZMod (p^k)) := (rsx_unit_iff p k hk 2).2 (fun d => by
    have := Nat.le_of_dvd (by norm_num) d; omega)
  have h3 : IsUnit ((3:ℕ) : ZMod (p^k)) := (rsx_unit_iff p k hk 3).2 (fun d => by
    have := Nat.le_of_dvd (by norm_num) d; omega)
  obtain ⟨u, hu⟩ := h2
  have inv : ∑ x : ZMod (p^k), g ((u:ZMod (p^k)) * x) = ∑ x, g x :=
    Equiv.sum_comp (Units.mulLeft u) g
  have gm : ∀ x, g ((u:ZMod (p^k)) * x) = (↑u⁻¹ : ZMod (p^k))^2 * g x := by
    intro x
    simp only [hg]
    rw [Ring.mul_inverse_rev, Ring.inverse_unit]; ring
  simp only [gm, ← mul_sum] at inv
  set s := ∑ x : ZMod (p^k), g x
  have e1 : (u:ZMod (p^k))^2 * (↑u⁻¹ : ZMod (p^k))^2 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  have : ((3:ℕ) : ZMod (p^k)) * s = 0 := by
    have : (u:ZMod (p^k))^2 * s = s := by
      conv_lhs => rw [← inv]
      rw [← mul_assoc, e1, one_mul]
    rw [hu] at this
    push_cast at this ⊢; linear_combination this
  rw [h3.mul_right_eq_zero.1 this, mul_zero]

lemma rsx_key (hp5 : 5 ≤ p) (hk : 0 < k) :
    ((t * p^k : ℕ) : ZMod (p^(3*k)))^2 *
      ∑ j ∈ (Icc 1 (t*p^k)).filter (fun j => ¬ p ∣ j), (Ring.inverse (j : ZMod (p^(3*k))))^2 = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p^(3*k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set s := ∑ j ∈ (Icc 1 (t*p^k)).filter (fun j => ¬ p ∣ j), (Ring.inverse (j : ZMod (p^(3*k))))^2 with hs
  have hd : p^k ∣ p^(3*k) := pow_dvd_pow _ (by omega)
  let φ := ZMod.castHom hd (ZMod (p^k))
  have hf : (Icc 1 (t*p^k)).filter (fun j => ¬ p ∣ j) = (range (t*p^k)).filter (fun j => ¬ p ∣ j) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_range]
    have hT : p ∣ t*p^k := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨lt_of_le_of_ne h2 (fun e => h3 (e ▸ hT)), h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨Nat.pos_of_ne_zero (fun e => h3 (e ▸ dvd_zero _)), h1.le⟩, h3⟩
  have h0 : φ s = 0 := by
    rw [hs, hf, map_sum, sum_filter]
    refine Eq.trans (sum_congr rfl (fun j _ => ?_)) (rsx_sumsq p k t hp5 hk)
    split_ifs with h
    · rfl
    · obtain ⟨u, hu⟩ := (rsx_unit_iff p (3*k) (by omega) j).2 h
      have hu' : ((j:ℕ) : ZMod (p^k)) = (Units.map (φ : ZMod (p^(3*k)) →* ZMod (p^k)) u : ZMod (p^k)) := by
        simp [hu]
      rw [map_pow, ← hu, hu', Ring.inverse_unit, Ring.inverse_unit, ← map_inv]
      rfl
  have h1 : p^k ∣ s.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have : φ ((s.val : ℕ) : ZMod (p^(3*k))) = 0 := by rw [ZMod.natCast_zmod_val]; exact h0
    rwa [map_natCast] at this
  obtain ⟨c, hc⟩ := h1
  rw [← ZMod.natCast_zmod_val s, hc, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨t^2 * c, by rw [show 3*k = k+k+k by ring, pow_add, pow_add]; ring⟩

end

end BdrAux

open BdrAux in
theorem solution : type_of% @_root_.OeisA361710.a_mul_prime_pow := by
  intro p n k hp hp5 hn hk
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpk : n * p^k = p * (n * p^(k-1)) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    try rw [show k-1+1-1 = k-1 by omega]
    try ring
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  set w : ℕ → ZMod (p^(3*k)) := fun j => Ring.inverse (j : ZMod (p^(3*k))) with hw
  have hwj : ∀ j, ¬ p ∣ j → (j:ZMod (p^(3*k))) * w j = 1 := fun j h =>
    Ring.mul_inverse_cancel _ ((rsx_unit_iff p (3*k) (by omega) j).2 h)
  have hUunit : ∀ x, IsUnit ((U p x : ℕ) : ZMod (p^(3*k))) := by
    intro x
    unfold U
    rw [Nat.cast_prod]
    exact IsUnit.prod_iff.2 (fun j hj => (rsx_unit_iff p (3*k) (by omega) j).2 (mem_filter.1 hj).2)
  have h2u : IsUnit (2:ZMod (p^(3*k))) := by
    have := (rsx_unit_iff p (3*k) (by omega) 2).2 (fun d => by
      have := Nat.le_of_dvd (by norm_num) d; omega)
    simpa using this
  have cube : ∀ t, ((t * p^k : ℕ) : ZMod (p^(3*k)))^3 = 0 := by
    intro t
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨t^3, by rw [mul_pow, ← pow_mul, mul_comm k 3]; ring⟩
  have hpT : ∀ t, p ∣ t * p^k := fun t => Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | hnodd
  · set M := t * p^(k-1) with hM
    set T := t * p^k with hT
    have hTM : T = p * M := by
      rw [hT, hM]
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
      try rw [show k-1+1-1 = k-1 by omega]
      try ring
    have hMpos : 0 < M := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    have e1 : n * p^k = 2 * T := by rw [ht, hT]; ring
    have e2 : n * p^(k-1) = 2 * M := by rw [ht, hM]; ring
    rw [e1, e2]
    have hZ : OeisA361710.a (2*T) * (U p T : ℤ)^3 = OeisA361710.a (2*M) * (U p (3*T) : ℤ) := by
      have hq : (OeisA361710.a (2*T) : ℚ) * (U p T : ℚ)^3 = (OeisA361710.a (2*M) : ℚ) * (U p (3*T) : ℚ) := by
        rw [rsx_aEven T (by rw [hTM]; exact Nat.mul_pos hp.pos hMpos), rsx_aEven M hMpos]
        unfold A
        have f1 := rsx_fact p hp.pos (3*T)
        have f2 := rsx_fact p hp.pos T
        have d1 : 3*T/p = 3*M := by
          rw [hTM, show 3*(p*M) = p*(3*M) by ring, Nat.mul_div_cancel_left _ hp.pos]
        have d2 : T/p = M := by rw [hTM, Nat.mul_div_cancel_left _ hp.pos]
        rw [d1] at f1; rw [d2] at f2
        have sg : (-1:ℚ)^T = (-1)^M := by rw [hTM, pow_mul, hpodd.neg_one_pow]
        rw [f1, f2, sg]
        have : (U p T : ℚ) ≠ 0 := by
          unfold U; rw [Nat.cast_prod, prod_ne_zero_iff]
          intro j hj; simp at hj ⊢; omega
        have : (M.factorial : ℚ) ≠ 0 := by positivity
        have : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        push_cast
        rw [show (p:ℚ)^(3*M) = ((p:ℚ)^M)^3 by rw [← pow_mul, mul_comm]]
        field_simp
      exact_mod_cast hq
    have hU : ((U p (3*T) : ℕ) : ZMod (p^(3*k))) = ((U p T : ℕ) : ZMod (p^(3*k)))^3 := by
      set F := (Icc 1 T).filter (fun j => ¬ p ∣ j) with hF
      have hsq : (T:ZMod (p^(3*k)))^2 * ∑ j ∈ F, (w j)^2 = 0 := rsx_key p k t hp5 hk
      have hT3 : (T:ZMod (p^(3*k)))^3 = 0 := cube t
      have hrefl : ∑ j ∈ F, w (T-j) = ∑ j ∈ F, w j := by
        have mem : ∀ j ∈ F, T - j ∈ F := by
          intro j hj
          simp only [hF, mem_filter, mem_Icc] at hj ⊢
          have : j ≠ T := fun e => hj.2 (e ▸ hpT t)
          refine ⟨by omega, fun d => hj.2 ?_⟩
          have := Nat.dvd_sub (hpT t) d
          rwa [← hT, Nat.sub_sub_self hj.1.2] at this
        have inv : ∀ j ∈ F, T - (T - j) = j := by
          intro j hj
          simp only [hF, mem_filter, mem_Icc] at hj; omega
        exact sum_nbij' (fun j => T-j) (fun j => T-j) mem mem inv inv (fun _ _ => rfl)
      have hlin : (T:ZMod (p^(3*k))) * ∑ j ∈ F, w j = 0 := by
        have each : ∀ j ∈ F, (T:ZMod (p^(3*k))) * (w j + w (T-j)) = -((T:ZMod (p^(3*k)))^2 * (w j)^2) := by
          intro j hj
          have hj' := hj
          simp only [hF, mem_filter, mem_Icc] at hj'
          have hm : T - j ∈ F := by
            simp only [hF, mem_filter, mem_Icc]
            have : j ≠ T := fun e => hj'.2 (e ▸ hpT t)
            refine ⟨by omega, fun d => hj'.2 ?_⟩
            have := Nat.dvd_sub (hpT t) d
            rwa [← hT, Nat.sub_sub_self hj'.1.2] at this
          have a1 := hwj j hj'.2
          have a2 := hwj (T-j) (mem_filter.1 hm).2
          rw [Nat.cast_sub hj'.1.2] at a2
          have b : w (T-j) = -w j + (T:ZMod (p^(3*k))) * w j * w (T-j) := by
            linear_combination (-(w (T-j))) * a1 + (-(w j)) * a2
          linear_combination ((T:ZMod (p^(3*k))) + (T:ZMod (p^(3*k)))^2 * w j) * b + ((w j)^2 * w (T-j)) * hT3
        have := sum_congr rfl each
        rw [← mul_sum, sum_add_distrib, hrefl, sum_neg_distrib, ← mul_sum, hsq, neg_zero] at this
        apply h2u.mul_right_eq_zero.1
        linear_combination this
      have prod1 : ∀ c : ZMod (p^(3*k)), ∏ j ∈ F, (1 + (c * T) * w j) = 1 := by
        intro c
        have h := rsx_expand (c * (T:ZMod (p^(3*k)))) (by rw [mul_pow, hT3, mul_zero]) F w
        apply h2u.mul_left_cancel
        rw [h]
        linear_combination (2*c + c^2 * (T:ZMod (p^(3*k))) * ∑ j ∈ F, w j) * hlin - c^2 * hsq
      have hc : ∀ c : ℕ, ∏ j ∈ F, (((c*T + j : ℕ)) : ZMod (p^(3*k))) = ((U p T : ℕ) : ZMod (p^(3*k))) := by
        intro c
        have : ∀ j ∈ F, (((c*T + j : ℕ)) : ZMod (p^(3*k))) = (j:ZMod (p^(3*k))) * (1 + ((c:ZMod (p^(3*k))) * T) * w j) := by
          intro j hj
          have := hwj j (mem_filter.1 hj).2
          push_cast; linear_combination (-(c:ZMod (p^(3*k))) * T) * this
        rw [prod_congr rfl this, prod_mul_distrib, prod1, mul_one]
        unfold U; rw [Nat.cast_prod]
      have s1 := rsx_shift p T T (hpT t)
      have s2 := rsx_shift p (2*T) T (Dvd.dvd.mul_left (hpT t) 2)
      rw [show 2*T + T = 3*T by ring] at s2
      rw [show T + T = 2*T by ring] at s1
      have c1 := hc 1
      have c2 := hc 2
      simp only [one_mul] at c1
      rw [s2, s1, ← hF, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, c1, c2]; ring
    have := congrArg (fun z : ℤ => (z : ZMod (p^(3*k)))) hZ
    push_cast at this hU
    rw [hU] at this
    exact ((hUunit T).pow 3).mul_right_cancel this
  · obtain ⟨m, hm⟩ : Odd (n * p^(k-1)) := hnodd.mul hpodd.pow
    obtain ⟨h, hh⟩ : Odd (n * p^k) := hnodd.mul hpodd.pow
    obtain ⟨q, hq⟩ := hpodd
    rw [hh, hm]
    have hhm : h = p*m + q := by
      have : 2*h+1 = p*(2*m+1) := by rw [← hh, ← hm, hpk]
      have e : p*(2*m+1) = 2*(p*m) + p := by ring
      omega
    have d2 : h/p = m := by
      rw [hhm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have d1 : (3*h+1)/p = 3*m+1 := by
      have : 3*h+1 = p*(3*m+1) + q := by
        have e : p*(3*m+1) = 3*(p*m) + p := by ring
        omega
      rw [this, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hZ : OeisA361710.a (2*h+1) * (U p h : ℤ)^3 * (-1)^m
        = OeisA361710.a (2*m+1) * (U p (3*h+1) : ℤ) * (-1)^h := by
      have hQ : (OeisA361710.a (2*h+1) : ℚ) * (U p h : ℚ)^3 * (-1)^m
          = (OeisA361710.a (2*m+1) : ℚ) * (U p (3*h+1) : ℚ) * (-1)^h := by
        rw [rsx_aOdd, rsx_aOdd]
        unfold B
        have f1 := rsx_fact p hp.pos (3*h+1)
        have f2 := rsx_fact p hp.pos h
        rw [d1] at f1; rw [d2] at f2
        have e : (2*(h:ℚ)+1) = (p:ℚ) * (2*(m:ℚ)+1) := by
          have : 2*h+1 = p*(2*m+1) := by rw [← hh, ← hm, hpk]
          exact_mod_cast this
        rw [f1, f2, e]
        have : (U p h : ℚ) ≠ 0 := by
          unfold U; rw [Nat.cast_prod, prod_ne_zero_iff]
          intro j hj; simp at hj ⊢; omega
        have : (m.factorial : ℚ) ≠ 0 := by positivity
        have : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have : (2*(m:ℚ)+1) ≠ 0 := by positivity
        push_cast
        rw [show (p:ℚ)^(3*m+1) = ((p:ℚ)^m)^3 * p by rw [pow_succ, ← pow_mul, mul_comm 3]]
        field_simp
      exact_mod_cast hQ
    have hU : ((U p (3*h+1) : ℕ) : ZMod (p^(3*k))) * (-1)^h = ((U p h : ℕ) : ZMod (p^(3*k)))^3 * (-1)^m := by
      set F := (Icc 1 h).filter (fun j => ¬ p ∣ j) with hF
      set M := 2*h+1 with hMd
      have hMT : M = n * p^k := hh.symm
      have hpM : p ∣ M := hMT ▸ hpT n
      have hM3 : (M:ZMod (p^(3*k)))^3 = 0 := by rw [hMT]; exact cube n
      have hsq : (M:ZMod (p^(3*k)))^2 * ∑ j ∈ (Icc 1 M).filter (fun j => ¬ p ∣ j), (w j)^2 = 0 := by
        rw [hMT]; exact rsx_key p k n hp5 hk
      have hmem : ∀ j ∈ F, j ≤ M ∧ ¬ p ∣ j ∧ ¬ p ∣ M - j := by
        intro j hj
        simp only [hF, mem_filter, mem_Icc] at hj
        have hle : j ≤ M := by omega
        refine ⟨hle, hj.2, fun d => hj.2 ?_⟩
        have := Nat.dvd_sub hpM d
        rwa [Nat.sub_sub_self hle] at this
      have hhalf : (M:ZMod (p^(3*k)))^2 * ∑ j ∈ F, (w j)^2 = 0 := by
        have sp := rsx_split p h hpM (R := Multiplicative (ZMod (p^(3*k)))) (fun j => Multiplicative.ofAdd ((w j)^2))
        have sp' : ∑ j ∈ (Icc 1 M).filter (fun j => ¬ p ∣ j), (w j)^2
            = ∑ j ∈ F, (w j)^2 + ∑ j ∈ F, (w (M-j))^2 := by
          have := congrArg Multiplicative.toAdd sp
          simpa only [toAdd_mul, toAdd_prod, toAdd_ofAdd] using this
        have each : ∀ j ∈ F, (M:ZMod (p^(3*k)))^2 * (w (M-j))^2 = (M:ZMod (p^(3*k)))^2 * (w j)^2 := by
          intro j hj
          obtain ⟨hle, h1, h2⟩ := hmem j hj
          have a1 := hwj j h1
          have a2 := hwj (M-j) h2
          rw [Nat.cast_sub hle] at a2
          have b : w (M-j) = -w j + (M:ZMod (p^(3*k))) * w j * w (M-j) := by
            linear_combination (-(w (M-j))) * a1 + (-(w j)) * a2
          linear_combination ((M:ZMod (p^(3*k)))^2 * (w (M-j) - w j + (M:ZMod (p^(3*k))) * w j * w (M-j))) * b
            + ((w j * w (M-j)) * (-2 * w j + (M:ZMod (p^(3*k))) * w j * w (M-j))
              + (w j * w (M-j)) * 0) * hM3
        rw [sp', mul_add, mul_sum F (fun j => (w (M-j))^2), sum_congr rfl each, ← mul_sum] at hsq
        apply h2u.mul_right_eq_zero.1
        linear_combination hsq
      have prod1 : ∏ j ∈ F, (1 + (-(M:ZMod (p^(3*k)))^2) * (w j)^2) = 1 := by
        have h := rsx_expand (-(M:ZMod (p^(3*k)))^2) (by
          linear_combination (-(M:ZMod (p^(3*k)))^3) * hM3) F (fun j => (w j)^2)
        apply h2u.mul_left_cancel
        rw [h]
        have : (M:ZMod (p^(3*k)))^4 = 0 := by linear_combination (M:ZMod (p^(3*k))) * hM3
        linear_combination (-2:ZMod (p^(3*k))) * hhalf
          + ((∑ j ∈ F, (w j)^2)^2 - ∑ j ∈ F, ((w j)^2)^2) * this
      have s1 := rsx_shift p M h hpM
      rw [show M + h = 3*h+1 by omega] at s1
      have s2 : U p M = U p h * ∏ j ∈ F, (M - j) := rsx_split p h hpM (fun j => j)
      have pr : (∏ j ∈ F, (((M-j : ℕ)) : ZMod (p^(3*k)))) * (∏ j ∈ F, (((M+j : ℕ)) : ZMod (p^(3*k))))
          = (-1)^F.card * ((U p h : ℕ) : ZMod (p^(3*k)))^2 := by
        have : ∀ j ∈ F, (((M-j : ℕ)) : ZMod (p^(3*k))) * (((M+j : ℕ)) : ZMod (p^(3*k)))
            = (-1) * (j:ZMod (p^(3*k)))^2 * (1 + (-(M:ZMod (p^(3*k)))^2) * (w j)^2) := by
          intro j hj
          obtain ⟨hle, h1, _⟩ := hmem j hj
          have a1 := hwj j h1
          rw [Nat.cast_sub hle]; push_cast
          linear_combination (-(M:ZMod (p^(3*k)))^2 * ((j:ZMod (p^(3*k))) * w j + 1)) * a1
        rw [← prod_mul_distrib, prod_congr rfl this, prod_mul_distrib, prod_mul_distrib, prod1,
          mul_one, prod_const, prod_pow]
        unfold U; rw [Nat.cast_prod]
      have card : F.card + m = h := by
        have c : ∀ x, ((Icc 1 x).filter (fun j => ¬ p ∣ j)).card + x/p = x := by
          intro x
          induction x with
          | zero => simp
          | succ x ih =>
            rw [rsx_fsucc, Nat.succ_div]
            split_ifs
            · omega
            · rw [card_insert_of_notMem (by simp)]; omega
        have := c h
        rwa [d2] at this
      have sg : (-1:ZMod (p^(3*k)))^F.card * (-1)^h = (-1)^m := by
        rw [← card, pow_add, ← mul_assoc, ← mul_pow]; simp
      rw [s1, s2, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, ← hF, ← sg]
      linear_combination (((U p h : ℕ) : ZMod (p^(3*k))) * (-1)^h) * pr
    have := congrArg (fun z : ℤ => (z : ZMod (p^(3*k)))) hZ
    push_cast at this hU
    have hunit : IsUnit (((U p h : ℕ) : ZMod (p^(3*k)))^3 * (-1)^m) := ((hUunit h).pow 3).mul (isUnit_one.neg.pow m)
    apply hunit.mul_right_cancel
    linear_combination this + (OeisA361710.a (2*m+1) : ZMod (p^(3*k))) * hU
