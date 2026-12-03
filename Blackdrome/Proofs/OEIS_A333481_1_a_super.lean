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

public
import Blackdrome.Statements.OEIS_A333481_1

open Finset

namespace BdA

variable {p : ℕ}

def S (p N : ℕ) : Finset ℕ := (range N).filter (fun m => ¬ p ∣ m)

lemma unit_of (hp : p.Prime) {s m : ℕ} (h : ¬ p ∣ m) : IsUnit (m : ZMod (p^s)) :=
  (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 h).symm))

lemma sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q L : ℕ) :
    ∑ i ∈ range (q * L), f i = ∑ j ∈ range L, ∑ r ∈ range q, f (q * j + r) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma inv_sq_sum (hp : p.Prime) (hp5 : 5 ≤ p) (s : ℕ) (hs : 0 < s) (L : ℕ) :
    ∑ m ∈ S p (p^s * L), (Ring.inverse (m : ZMod (p^s)))^2 = 0 := by
  have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let g : ZMod (p^s) → ZMod (p^s) := fun x => (Ring.inverse x)^2
  let h : ℕ → ZMod (p^s) := fun m => if p ∣ m then 0 else g m
  have hblock : ∑ r ∈ range (p^s), h r = 0 := by
    let G : ZMod (p^s) → ZMod (p^s) := fun x => if IsUnit x then g x else 0
    have h1 : ∑ r ∈ range (p^s), h r = ∑ x : ZMod (p^s), G x := by
      refine sum_bij' (fun r _ => (r : ZMod (p^s))) (fun x _ => x.val) (fun _ _ => mem_univ _)
        (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun r hr => ?_) (fun x _ => ?_) (fun r _ => ?_)
      · exact ZMod.val_cast_of_lt (mem_range.1 hr)
      · exact ZMod.natCast_zmod_val x
      · have hiff : IsUnit (r : ZMod (p^s)) ↔ ¬ p ∣ r := by
          rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hs, Nat.coprime_comm,
            hp.coprime_iff_not_dvd]
        by_cases hd : p ∣ r
        · simp [h, G, hd, hiff]
        · simp [h, G, hd, hiff]
    have h2 : IsUnit (2 : ZMod (p^s)) := by
      have : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
      simpa using unit_of (s := s) hp this
    have h3 : IsUnit (3 : ZMod (p^s)) := by
      have : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
      simpa using unit_of (s := s) hp this
    have h4 : ∑ x : ZMod (p^s), G (2 * x) = ∑ x : ZMod (p^s), G x := by
      obtain ⟨u, hu⟩ := h2
      rw [← hu]
      exact Equiv.sum_comp (Units.mulLeft u) G
    have h5 : ∀ x, 4 * G (2 * x) = G x := by
      intro x
      have hiff : IsUnit (2 * x) ↔ IsUnit x := by
        rw [IsUnit.mul_iff]; simp [h2]
      by_cases hx : IsUnit x
      · simp only [G, hiff, if_pos hx, g]
        rw [Ring.mul_inverse_rev]
        have : (2 : ZMod (p^s)) * Ring.inverse 2 = 1 := Ring.mul_inverse_cancel _ h2
        linear_combination (Ring.inverse x)^2 * (2 * Ring.inverse (2 : ZMod (p^s)) + 1) * this
      · simp [G, hiff, hx]
    have h6 : 4 * ∑ x : ZMod (p^s), G x = ∑ x : ZMod (p^s), G x := by
      conv_lhs => rw [← h4]
      rw [mul_sum]; exact sum_congr rfl (fun x _ => h5 x)
    rw [h1]
    refine h3.mul_right_eq_zero.1 ?_
    linear_combination h6
  have e : ∑ m ∈ S p (p^s * L), (Ring.inverse (m : ZMod (p^s)))^2 = ∑ m ∈ range (p^s * L), h m := by
    rw [S, sum_filter]
    exact sum_congr rfl (fun m _ => by by_cases hd : p ∣ m <;> simp [h, g, hd])
  rw [e, sum_blocks]
  refine sum_eq_zero (fun j _ => ?_)
  rw [← hblock]
  refine sum_congr rfl (fun r _ => ?_)
  have hd : p ∣ p^s * j + r ↔ p ∣ r :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') j))
  have hc : ((p^s * j + r : ℕ) : ZMod (p^s)) = r := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; ring
  simp only [h, hd, hc]

lemma prod_sq_zero {R ι : Type*} [CommRing R] (X : R) (hX : X * X = 0) (y : ι → R) (T : Finset ι) :
    ∏ i ∈ T, (1 + X * y i) = 1 + X * ∑ i ∈ T, y i := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (y a * ∑ i ∈ T, y i) * hX

def P (p b : ℕ) : ℤ := ∏ m ∈ S p (p*b), (m:ℤ)
def Q (p c b : ℕ) : ℤ := ∏ m ∈ S p (p*b), ((p:ℤ)*c + m)

lemma mem_S {N m : ℕ} : m ∈ S p N ↔ m < N ∧ ¬ p ∣ m := by simp [S]

lemma refl_mem {b m : ℕ} (hm : m ∈ S p (p*b)) : p*b - m ∈ S p (p*b) := by
  rw [mem_S] at hm ⊢
  have h0 : m ≠ 0 := fun h => hm.2 (h ▸ dvd_zero p)
  refine ⟨by omega, fun h => hm.2 ?_⟩
  have := Nat.dvd_sub (dvd_mul_right p b) h
  rwa [Nat.sub_sub_self hm.1.le] at this

lemma prod_refl (b : ℕ) (f : ℕ → ℤ) : ∏ m ∈ S p (p*b), f (p*b - m) = ∏ m ∈ S p (p*b), f m := by
  refine prod_bij' (fun m _ => p*b - m) (fun m _ => p*b - m) (fun m hm => refl_mem hm)
    (fun m hm => refl_mem hm) (fun m hm => ?_) (fun m hm => ?_) (fun _ _ => rfl)
  · have := (mem_S.1 hm).1; omega
  · have := (mem_S.1 hm).1; omega

lemma P_not_dvd (hp : p.Prime) (b : ℕ) : ¬ (p:ℤ) ∣ P p b := by
  have hZ := Nat.prime_iff_prime_int.1 hp
  refine prod_induction (fun m : ℕ => (m:ℤ)) (fun x => ¬ (p:ℤ) ∣ x) (fun x y hx hy h => ?_) (fun h => ?_)
    (fun m hm h => (mem_S.1 hm).2 (Int.natCast_dvd_natCast.1 h))
  · exact (hZ.dvd_or_dvd h).elim hx hy
  · exact hZ.not_dvd_one h

lemma jac0 (hp : p.Prime) (hp5 : 5 ≤ p) (b c vb vc va : ℕ) (hb : p^vb ∣ b) (hb' : ¬ p^(vb+1) ∣ b)
    (hc : p^vc ∣ c) (ha : p^va ∣ b + c) (hle : vb ≤ vc) :
    (p:ℤ)^(3+vb+vc+va) ∣ Q p c b - P p b := by
  set E := 3+vb+vc+va with hE
  have : NeZero (p^E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set X : ℤ := (p:ℤ)^2 * c * (b+c) with hXdef
  have hXd : (p:ℤ)^(2+vc+va) ∣ X := by
    rw [hXdef, pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul_left _ (by exact_mod_cast hc)) (by exact_mod_cast ha)
  have hsq : (p:ℤ)^E ∣ Q p c b ^ 2 - P p b ^ 2 := by
    have e1 : Q p c b ^ 2 = ∏ m ∈ S p (p*b), ((m:ℤ) * ((p*b - m : ℕ):ℤ) + X) := by
      rw [sq]
      conv_lhs => arg 2; rw [Q, ← prod_refl b (fun m => (p:ℤ)*c + m)]
      rw [Q, ← prod_mul_distrib]
      refine prod_congr rfl (fun m hm => ?_)
      rw [Nat.cast_sub (mem_S.1 hm).1.le, hXdef]; push_cast; ring
    have e2 : P p b ^ 2 = ∏ m ∈ S p (p*b), ((m:ℤ) * ((p*b - m : ℕ):ℤ)) := by
      rw [sq]
      conv_lhs => arg 2; rw [P, ← prod_refl b (fun m => (m:ℤ))]
      rw [P, ← prod_mul_distrib]
    have key : (((Q p c b ^ 2 - P p b ^ 2 : ℤ)) : ZMod (p^E)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero, e1, e2, Int.cast_prod, Int.cast_prod]
      let d : ℕ → ZMod (p^E) := fun m => (((m:ℤ) * ((p*b - m : ℕ):ℤ) : ℤ) : ZMod (p^E))
      have hu : ∀ m ∈ S p (p*b), IsUnit (d m) := by
        intro m hm
        have h1 := unit_of (s := E) hp (mem_S.1 hm).2
        have h2 := unit_of (s := E) hp (mem_S.1 (refl_mem hm)).2
        simpa only [d, Int.cast_mul, Int.cast_natCast] using h1.mul h2
      have hXX : (X : ZMod (p^E)) * (X : ZMod (p^E)) = 0 := by
        rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        refine dvd_trans ?_ (mul_dvd_mul hXd hXd)
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      have step : ∀ m ∈ S p (p*b), (((m:ℤ) * ((p*b - m : ℕ):ℤ) + X : ℤ) : ZMod (p^E))
          = d m * (1 + (X : ZMod (p^E)) * Ring.inverse (d m)) := by
        intro m hm
        have := Ring.mul_inverse_cancel _ (hu m hm)
        rw [Int.cast_add]
        change d m + _ = _
        linear_combination (-(X : ZMod (p^E))) * this
      rw [prod_congr rfl step, prod_mul_distrib, prod_sq_zero _ hXX]
      have hz : (X : ZMod (p^E)) * ∑ m ∈ S p (p*b), Ring.inverse (d m) = 0 := by
        set z := ∑ m ∈ S p (p*b), Ring.inverse (d m) with hz
        have hdiv : p^(vb+1) ∣ p^E := pow_dvd_pow _ (by omega)
        let φ := ZMod.castHom hdiv (ZMod (p^(vb+1)))
        have hpb : ((p*b : ℕ) : ZMod (p^(vb+1))) = 0 := by
          rw [ZMod.natCast_eq_zero_iff, pow_succ']; exact mul_dvd_mul_left _ hb
        have hφ : φ z = 0 := by
          have each : ∀ m ∈ S p (p*b), φ (Ring.inverse (d m))
              = -(Ring.inverse (m : ZMod (p^(vb+1))))^2 := by
            intro m hm
            have h1 := unit_of (s := vb+1) hp (mem_S.1 hm).2
            have hd : φ (d m) = -((m : ZMod (p^(vb+1)))^2) := by
              simp only [d, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast]
              rw [Nat.cast_sub (mem_S.1 hm).1.le, hpb]; ring
            have h2 : φ (d m) * φ (Ring.inverse (d m)) = 1 := by
              rw [← map_mul, Ring.mul_inverse_cancel _ (hu m hm), map_one]
            rw [hd] at h2
            have h3 := Ring.mul_inverse_cancel _ h1
            linear_combination (-(Ring.inverse (m : ZMod (p^(vb+1))))^2) * h2
              - (φ (Ring.inverse (d m)) * ((m : ZMod (p^(vb+1))) * Ring.inverse (m : ZMod (p^(vb+1))) + 1)) * h3
          rw [hz, map_sum, sum_congr rfl each, sum_neg_distrib, neg_eq_zero]
          obtain ⟨b', hb''⟩ := hb
          have : p * b = p^(vb+1) * b' := by
            conv_lhs => rw [hb'']
            ring
          rw [this]
          exact inv_sq_sum hp hp5 (vb+1) (by omega) b'
        have hv : p^(vb+1) ∣ z.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          rw [← map_natCast φ, ZMod.natCast_zmod_val]; exact hφ
        have : (X : ZMod (p^E)) * z = ((X * (z.val : ℤ) : ℤ) : ZMod (p^E)) := by
          rw [Int.cast_mul X, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hv' : (p:ℤ)^(vb+1) ∣ (z.val:ℤ) := by exact_mod_cast hv
        refine dvd_trans ?_ (mul_dvd_mul hXd hv')
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      rw [hz, add_zero, mul_one]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at key
    exact_mod_cast key
  have hpZ := Nat.prime_iff_prime_int.1 hp
  have hQP : (p:ℤ) ∣ Q p c b - P p b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Q, P,
      Int.cast_prod, Int.cast_prod]
    exact prod_congr rfl (fun m _ => by simp)
  have hsum : ¬ (p:ℤ) ∣ Q p c b + P p b := by
    intro h
    have : (p:ℤ) ∣ 2 * P p b := by
      have h' := dvd_sub h hQP
      have e : Q p c b + P p b - (Q p c b - P p b) = 2 * P p b := by ring
      rwa [e] at h'
    rcases hpZ.dvd_or_dvd this with h2 | h2
    · have : p ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) this; omega
    · exact P_not_dvd hp b h2
  rw [sq_sub_sq] at hsq
  exact hpZ.pow_dvd_of_dvd_mul_left E hsum hsq

lemma binom_PQ (hp : p.Prime) (b c : ℕ) :
    (Nat.choose (p*(b+c)) (p*b) : ℤ) * P p b = (Nat.choose (b+c) b : ℤ) * Q p c b := by
  have hp0 := hp.pos
  have fac : ∀ n, (p*n).factorial = p^n * n.factorial * ∏ m ∈ S p (p*n), m := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hblock : (p*n+p).factorial = (p*n).factorial *
          ((∏ m ∈ (range p).filter (fun r => ¬ p ∣ p*n+r), (p*n+m)) * (p*n+p)) := by
        have h0 : ∀ t, (p*n+t).factorial = (p*n).factorial * ∏ r ∈ range t, (p*n+r+1) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [← add_assoc, Nat.factorial_succ, iht, prod_range_succ]; ring
        have h1 := h0 p
        rw [h1]; congr 1
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p-1, by omega⟩
        have e1 : ∏ r ∈ range p, (p*n+r+1) = (∏ r ∈ range q, (p*n+(r+1))) * (p*n+p) := by
          have er : range p = range (q+1) := by rw [← hq]
          rw [er, prod_range_succ]
          congr 1
          omega
        have e2 : (range p).filter (fun r => ¬ p ∣ p*n+r) = (range q).image (· + 1) := by
          ext r
          simp only [mem_filter, mem_range, mem_image, Nat.dvd_add_right (dvd_mul_right p n)]
          constructor
          · rintro ⟨h1, h2⟩
            have : r ≠ 0 := fun h => h2 (h ▸ dvd_zero p)
            exact ⟨r-1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨by omega, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
        rw [e1, e2, prod_image (fun x _ y _ h => by simpa using h)]
      have hS : ∏ m ∈ S p (p*n+p), m = (∏ m ∈ S p (p*n), m) *
          ∏ m ∈ (range p).filter (fun r => ¬ p ∣ p*n+r), (p*n+m) := by
        simp only [S, prod_filter]
        rw [prod_range_add]
      rw [Nat.mul_succ, hblock, ih, hS, Nat.factorial_succ, pow_succ]
      ring
  have split : ∏ m ∈ S p (p*(b+c)), m = (∏ m ∈ S p (p*c), m) * ∏ m ∈ S p (p*b), (p*c+m) := by
    simp only [S, prod_filter]
    rw [Nat.add_comm b c, Nat.mul_add, prod_range_add]
    congr 1
    refine prod_congr rfl (fun m _ => ?_)
    simp only [Nat.dvd_add_right (dvd_mul_right p c)]
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (p*b) (p*c)
  have h2 := Nat.add_choose_mul_factorial_mul_factorial b c
  rw [← Nat.choose_symm_add, ← Nat.mul_add] at h1
  rw [← Nat.choose_symm_add] at h2
  rw [fac, fac, fac, split, ← h2, pow_add] at h1
  have hne : p^b * b.factorial * (p^c * c.factorial * ∏ m ∈ S p (p*c), m) ≠ 0 := by
    have : ∏ m ∈ S p (p*c), m ≠ 0 :=
      prod_ne_zero_iff.2 (fun m hm h => (mem_S.1 hm).2 (h ▸ dvd_zero p))
    positivity
  have key : Nat.choose (p*(b+c)) (p*b) * ∏ m ∈ S p (p*b), m
      = Nat.choose (b+c) b * ∏ m ∈ S p (p*b), (p*c+m) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) ?_
    linear_combination h1
  have := congrArg (Nat.cast : ℕ → ℤ) key
  push_cast at this
  exact this

lemma jac (hp : p.Prime) (hp5 : 5 ≤ p) (b c α β γ : ℕ) (hb : p^α ∣ b)
    (hc : p^β ∣ c) (ha : p^γ ∣ b + c) :
    (p:ℤ)^(3+α+β+γ) ∣ Q p c b - P p b := by
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0; simp [P, Q, S]
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · subst hc0; simp [P, Q]
  have mx : ∀ n, 0 < n → ∃ v, p^v ∣ n ∧ ¬ p^(v+1) ∣ n ∧ ∀ w, p^w ∣ n → w ≤ v := by
    intro n hn
    have := Fact.mk hp
    refine ⟨padicValNat p n, pow_padicValNat_dvd, pow_succ_padicValNat_not_dvd hn.ne', fun w hw => ?_⟩
    exact (padicValNat_dvd_iff_le hn.ne').1 hw
  obtain ⟨vb, b1, b2, b3⟩ := mx b hb0
  obtain ⟨vc, c1, c2, c3⟩ := mx c hc0
  obtain ⟨va, a1, a2, a3⟩ := mx (b+c) (by omega)
  have hα := b3 α hb
  have hβ := c3 β hc
  have hγ := a3 γ ha
  refine dvd_trans (pow_dvd_pow (p:ℤ) (show 3+α+β+γ ≤ 3+vb+vc+va by omega)) ?_
  rcases le_total vb vc with h | h
  · exact jac0 hp hp5 b c vb vc va b1 b2 c1 a1 h
  · have key := jac0 hp hp5 c b vc vb va c1 c2 b1 (by rwa [add_comm]) h
    have e : 3+vc+vb+va = 3+vb+vc+va := by omega
    rw [e] at key
    have h1 := binom_PQ hp b c
    have h2 := binom_PQ hp c b
    rw [add_comm c b, Nat.choose_symm_add.symm] at h2
    have hs : Nat.choose (p*(b+c)) (p*c) = Nat.choose (p*(b+c)) (p*b) := by
      rw [Nat.mul_add, ← Nat.choose_symm_add]
    rw [hs] at h2
    have hC : (Nat.choose (b+c) b : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right b c)).ne'
    have cross : Q p c b * P p c = Q p b c * P p b := by
      refine mul_left_cancel₀ hC ?_
      linear_combination (-(P p c)) * h1 + P p b * h2
    have : (p:ℤ)^(3+vb+vc+va) ∣ (Q p c b - P p b) * P p c := by
      have e2 : (Q p c b - P p b) * P p c = (Q p b c - P p c) * P p b := by
        linear_combination cross
      rw [e2]; exact dvd_mul_of_dvd_left key _
    exact (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right _ (P_not_dvd hp c) this

def U (p m : ℕ) : ℤ := ∏ j ∈ range m, if p ∣ j+1 then 1 else ((j:ℤ)+1)
def V (p : ℕ) (n : ℤ) (m : ℕ) : ℤ := ∏ j ∈ range m, if p ∣ j+1 then 1 else (n + ((j:ℤ)+1))
def W (p : ℕ) (n : ℤ) (m : ℕ) : ℤ := ∏ j ∈ range m, if p ∣ j+1 then 1 else (n - ((j:ℤ)+1))

lemma L1 (hp : p.Prime) (A m : ℕ) (hA : 0 < A) (hm : m < A*p) :
    (Nat.choose (A*p-1) m : ℤ) * U p m = (Nat.choose (A-1) (m/p) : ℤ) * W p ((A:ℤ)*p) m := by
  induction m with
  | zero => simp [U, W]
  | succ m ih =>
    specialize ih (by omega)
    have h := Nat.choose_succ_right_eq (A*p-1) m
    have hsub : ((A*p - 1 - m : ℕ) : ℤ) = (A:ℤ)*p - ((m:ℤ)+1) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    have hZ := congrArg (Nat.cast : ℕ → ℤ) h
    rw [Nat.cast_mul, Nat.cast_mul, hsub] at hZ
    push_cast at hZ
    unfold U W at *
    rw [prod_range_succ, prod_range_succ, Nat.succ_div]
    by_cases hd : p ∣ m+1
    · rw [if_pos hd, if_pos hd, if_pos hd, mul_one, mul_one]
      obtain ⟨q, hq⟩ := hd
      have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hq)
      have hmq : m / p = q - 1 := by
        have : (m+1)/p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        rw [Nat.succ_div, if_pos ⟨q, hq⟩] at this; omega
      have hq1 : q - 1 + 1 = q := by omega
      rw [hmq] at ih ⊢
      rw [hq1]
      have h' := Nat.choose_succ_right_eq (A-1) (q-1)
      rw [hq1, show A - 1 - (q-1) = A - q by omega] at h'
      have hqA : q ≤ A := by
        have : p * q < p * A + 1 := by rw [← hq, mul_comm p A]; omega
        exact Nat.le_of_mul_le_mul_left (by omega) hp.pos
      have h'Z := congrArg (Nat.cast : ℕ → ℤ) h'
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqA] at h'Z
      have hqz : (m:ℤ)+1 = (p:ℤ)*q := by exact_mod_cast hq
      have red : (Nat.choose (A*p-1) (m+1) : ℤ) * q = (Nat.choose (A*p-1) m : ℤ) * ((A:ℤ) - q) := by
        have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine mul_left_cancel₀ hp0 ?_
        rw [hqz] at hZ
        linear_combination hZ
      have hqne : (q:ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
      refine mul_left_cancel₀ hqne ?_
      linear_combination (∏ j ∈ range m, if p ∣ j+1 then 1 else ((j:ℤ)+1)) * red
        + ((A:ℤ)-q) * ih - (∏ j ∈ range m, if p ∣ j+1 then 1 else ((A:ℤ)*p - ((j:ℤ)+1))) * h'Z
    · rw [if_neg hd, if_neg hd, if_neg hd, add_zero]
      linear_combination (∏ j ∈ range m, if p ∣ j+1 then 1 else ((j:ℤ)+1)) * hZ
        + ((A:ℤ)*p - ((m:ℤ)+1)) * ih

lemma L2 (hp : p.Prime) (B m : ℕ) :
    (Nat.choose (B*p+m) m : ℤ) * U p m = (Nat.choose (B+m/p) (m/p) : ℤ) * V p ((B:ℤ)*p) m := by
  induction m with
  | zero => simp [U, V]
  | succ m ih =>
    have h := Nat.add_one_mul_choose_eq (B*p+m) m
    have hZ := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at hZ
    unfold U V at *
    rw [prod_range_succ, prod_range_succ, Nat.succ_div, ← add_assoc (B*p)]
    by_cases hd : p ∣ m+1
    · rw [if_pos hd, if_pos hd, if_pos hd, mul_one, mul_one]
      obtain ⟨q, hq⟩ := hd
      have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hq)
      have hmq : m / p = q - 1 := by
        have : (m+1)/p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        rw [Nat.succ_div, if_pos ⟨q, hq⟩] at this; omega
      have hq1 : q - 1 + 1 = q := by omega
      rw [hmq] at ih ⊢
      rw [hq1]
      have h' := Nat.add_one_mul_choose_eq (B+(q-1)) (q-1)
      rw [hq1, show B+(q-1)+1 = B+q by omega] at h'
      have h'Z := congrArg (Nat.cast : ℕ → ℤ) h'
      push_cast at h'Z
      have hqz : (m:ℤ)+1 = (p:ℤ)*q := by exact_mod_cast hq
      have red : (Nat.choose (B*p+m+1) (m+1) : ℤ) * q = (Nat.choose (B*p+m) m : ℤ) * ((B:ℤ) + q) := by
        have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine mul_left_cancel₀ hp0 ?_
        have e : (B:ℤ)*p+m+1 = p*(B+q) := by linear_combination hqz
        rw [e, hqz] at hZ
        linear_combination -hZ
      have hqne : (q:ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
      refine mul_left_cancel₀ hqne ?_
      linear_combination (∏ j ∈ range m, if p ∣ j+1 then 1 else ((j:ℤ)+1)) * red
        + ((B:ℤ)+q) * ih + (∏ j ∈ range m, if p ∣ j+1 then 1 else ((B:ℤ)*p + ((j:ℤ)+1))) * h'Z
    · rw [if_neg hd, if_neg hd, if_neg hd, add_zero]
      linear_combination (-(∏ j ∈ range m, if p ∣ j+1 then 1 else ((j:ℤ)+1))) * hZ
        + ((B:ℤ)*p + ((m:ℤ)+1)) * ih

lemma U_unit (hp : p.Prime) (e m : ℕ) : IsUnit ((U p m : ℤ) : ZMod (p^e)) := by
  rw [U, Int.cast_prod]
  refine IsUnit.prod_iff.2 (fun j _ => ?_)
  split_ifs with h
  · simp
  · simpa using unit_of (s := e) hp h

lemma count (hp : p.Prime) (m : ℕ) :
    (∏ j ∈ range m, if p ∣ j+1 then (1:ℤ) else -1) = (-1)^(m + m/p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.succ_div]
    split_ifs with h
    · rw [mul_one, show m+1+(m/p+1) = (m+m/p)+2 by ring, pow_add _ _ 2]; simp
    · rw [add_zero, show m+1+m/p = (m+m/p)+1 by ring, pow_succ]

lemma red1 (hp : p.Prime) (e A m : ℕ) (hA : 0 < A) (hm : m < A*p) (he : p^e ∣ A*p) :
    ((Nat.choose (A*p-1) m : ℤ) : ZMod (p^e))
      = (((-1)^(m+m/p) * (Nat.choose (A-1) (m/p) : ℤ) : ℤ) : ZMod (p^e)) := by
  have h := congrArg (Int.cast : ℤ → ZMod (p^e)) (L1 hp A m hA hm)
  have hW : ((W p ((A:ℤ)*p) m : ℤ) : ZMod (p^e)) = (((-1)^(m+m/p) * U p m : ℤ) : ZMod (p^e)) := by
    rw [← count hp, U, W, ← prod_mul_distrib, Int.cast_prod, Int.cast_prod]
    refine prod_congr rfl (fun j _ => ?_)
    have h0 : ((A:ZMod (p^e)) * (p:ZMod (p^e))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact he
    split_ifs
    · simp
    · push_cast; rw [h0]; ring
  rw [Int.cast_mul, Int.cast_mul, hW] at h
  refine (U_unit hp e m).mul_right_cancel ?_
  rw [h]; push_cast; ring

lemma red2 (hp : p.Prime) (e B m : ℕ) (he : p^e ∣ B*p) :
    ((Nat.choose (B*p+m) m : ℤ) : ZMod (p^e))
      = (((Nat.choose (B+m/p) (m/p) : ℤ)) : ZMod (p^e)) := by
  have h := congrArg (Int.cast : ℤ → ZMod (p^e)) (L2 hp B m)
  have hV : ((V p ((B:ℤ)*p) m : ℤ) : ZMod (p^e)) = ((U p m : ℤ) : ZMod (p^e)) := by
    rw [U, V, Int.cast_prod, Int.cast_prod]
    refine prod_congr rfl (fun j _ => ?_)
    have h0 : ((B:ZMod (p^e)) * (p:ZMod (p^e))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact he
    split_ifs
    · simp
    · push_cast; rw [h0]; ring
  rw [Int.cast_mul, Int.cast_mul, hV] at h
  exact (U_unit hp e m).mul_right_cancel h

lemma nonmult (hp : p.Prime) (hp5 : 5 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (w : ℕ → ℤ)
    (hw : ∀ i, ¬ p ∣ i → (p:ℤ)^k ∣ (i:ℤ) * (((n*p^k : ℕ):ℤ) - i) * w i - 1) :
    (p:ℤ)^k ∣ ∑ i ∈ range (n*p^k), if p ∣ i then 0 else
      (Nat.choose (3*(n*p^k)-1) (i-1) : ℤ)
        * (Nat.choose (3*(n*p^k) + (n*p^k - 1 - i)) (n*p^k - 1 - i) : ℤ) * w i := by
  set N := n*p^k with hN
  have hp0 := hp.pos

  let L : ℕ → ℕ := fun s => n*p^(k-s)
  have hL : ∀ s, s ≤ k → p^s * L s = N := by
    intro s hs
    simp only [L, hN]
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hs]
  have hLpos : ∀ s, 0 < L s := fun s => Nat.mul_pos hn (pow_pos hp0 _)
  let c : ℕ → ℕ → ℤ := fun s q =>
    (Nat.choose (3*L s - 1) q : ℤ) * (Nat.choose (3*L s + (L s - 1 - q)) (L s - 1 - q) : ℤ)
  let Φ : ℕ → ℤ := fun s => ∑ i ∈ range N, if p ∣ i then 0 else
    (-1)^(i+1+i/p^s) * c s (i/p^s) * w i
  let Wb : ℕ → ℕ → ℤ := fun s q => ∑ r ∈ range (p^s), if p ∣ p^s*q+r then 0 else
    (-1)^(p^s*q+r) * w (p^s*q+r)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hW : ∀ s, 0 < s → s ≤ k → ∀ q, (p:ℤ)^s ∣ Wb s q := by
    intro s hs hsk q
    have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have key : ((Wb s q : ℤ) : ZMod (p^s)) = 0 := by
      let f : ℕ → ZMod (p^s) := fun r => ((if p ∣ p^s*q+r+1 then 0 else
        (-1)^(p^s*q+r+1) * w (p^s*q+r+1) : ℤ) : ZMod (p^s))

      have hps : p ∣ p^s := dvd_pow_self p hs.ne'
      have shift : ((Wb s q : ℤ) : ZMod (p^s)) = ∑ r ∈ range (p^s - 1), f r := by
        obtain ⟨t, ht⟩ : ∃ t, p^s = t+1 := ⟨p^s-1, by have := pow_pos hp0 s; omega⟩
        have : ((Wb s q : ℤ) : ZMod (p^s)) = ∑ r ∈ range (t+1),
            ((if p ∣ p^s*q+r then 0 else (-1)^(p^s*q+r) * w (p^s*q+r) : ℤ) : ZMod (p^s)) := by
          rw [← ht]; simp only [Wb, Int.cast_sum]
        rw [this, sum_range_succ', show p^s - 1 = t by omega]
        rw [if_pos (by rw [add_zero]; exact dvd_mul_of_dvd_left hps q), Int.cast_zero, add_zero]
        exact sum_congr rfl (fun r _ => by simp only [f, add_assoc])
      have anti : ∀ r ∈ range (p^s - 1), f (p^s - 1 - 1 - r) = - f r := by
        intro r hr
        rw [mem_range] at hr
        set i := p^s*q+r+1 with hi
        set j := p^s*q+(p^s - 1 - 1 - r)+1 with hj
        have hij : i + j = p^s*(2*q+1) := by
          have : p^s*(2*q+1) = p^s*q + p^s*q + p^s := by ring
          omega
        have hdij : p ∣ i + j := hij ▸ dvd_mul_of_dvd_left hps _
        have hdiv : p ∣ j ↔ p ∣ i := by
          exact ⟨fun h => (Nat.dvd_add_iff_left h).2 hdij, fun h => (Nat.dvd_add_iff_right h).2 hdij⟩
        simp only [f, ← hi, ← hj]
        by_cases hd : p ∣ i
        · rw [if_pos hd, if_pos (hdiv.2 hd)]; simp
        have hd' : ¬ p ∣ j := fun h => hd (hdiv.1 h)
        rw [if_neg hd, if_neg hd']
        have hsum : ((i:ZMod (p^s)) + (j:ZMod (p^s))) = 0 := by
          rw [← Nat.cast_add, hij, ZMod.natCast_eq_zero_iff]; exact dvd_mul_right _ _
        have hNz : (N : ZMod (p^s)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff, ← hL s hsk]; exact dvd_mul_right _ _
        have inv : ∀ x, ¬ p ∣ x → -((x:ZMod (p^s))^2) * (w x : ZMod (p^s)) = 1 := by
          intro x hx
          have h1 : (((x:ℤ) * ((N:ℤ) - x) * w x - 1 : ℤ) : ZMod (p^s)) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            have := hw x hx
            push_cast at this
            exact dvd_trans (pow_dvd_pow _ hsk) this
          push_cast at h1
          rw [hNz] at h1
          linear_combination h1
        have hwij : (w j : ZMod (p^s)) = (w i : ZMod (p^s)) := by
          have h1 := inv i hd
          have h2 := inv j hd'
          have e : (j:ZMod (p^s)) = -(i:ZMod (p^s)) := by linear_combination hsum
          rw [e, neg_sq] at h2
          linear_combination (w j : ZMod (p^s)) * (-1) * h1 + (w i : ZMod (p^s)) * h2
        have hsign : (-1 : ZMod (p^s))^j = - (-1)^i := by
          have ho : Odd (i+j) := by
            rw [hij]; exact (hodd.pow).mul ⟨q, rfl⟩
          have h1 : (-1 : ZMod (p^s))^i * (-1)^j = -1 := by rw [← pow_add, ho.neg_one_pow]
          have h2 : (-1 : ZMod (p^s))^i * (-1)^i = 1 := by
            rw [← mul_pow]; simp
          linear_combination (-1 : ZMod (p^s))^i * h1 - (-1 : ZMod (p^s))^j * h2
        push_cast
        rw [hwij, hsign]; ring
      have neg : ∑ r ∈ range (p^s - 1), f r = - ∑ r ∈ range (p^s - 1), f r := by
        conv_lhs => rw [← sum_range_reflect]
        rw [← sum_neg_distrib]
        exact sum_congr rfl anti
      have h2 : IsUnit (2 : ZMod (p^s)) := by
        have : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
        simpa using unit_of (s := s) hp this
      rw [shift]
      refine h2.mul_right_eq_zero.1 ?_
      linear_combination neg
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at key
    exact_mod_cast key
  have block : ∀ s, s ≤ k → ∀ g : ℕ → ℤ,
      (∑ i ∈ range N, if p ∣ i then 0 else (-1)^i * g (i/p^s) * w i)
        = ∑ q ∈ range (L s), g q * Wb s q := by
    intro s hs g
    conv_lhs => rw [← hL s hs]
    rw [sum_blocks]
    refine sum_congr rfl (fun q _ => ?_)
    simp only [Wb, mul_sum]
    refine sum_congr rfl (fun r hr => ?_)
    have : (p^s*q+r)/p^s = q := by
      rw [Nat.mul_add_div (pow_pos hp0 s), Nat.div_eq_of_lt (mem_range.1 hr), add_zero]
    rw [this]
    split_ifs <;> ring
  have step : ∀ s, 0 < s → s < k → (p:ℤ)^k ∣ Φ s - Φ (s+1) := by
    intro s hs hsk
    let g : ℕ → ℤ := fun q => -(c s q * (-1)^q - c (s+1) (q/p) * (-1)^(q/p))
    have e : Φ s - Φ (s+1) = ∑ q ∈ range (L s), g q * Wb s q := by
      rw [← block s hsk.le g]
      simp only [Φ, ← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      have : i/p^(s+1) = i/p^s/p := by rw [pow_succ, Nat.div_div_eq_div_mul]
      split_ifs
      · ring
      · rw [this]; simp only [g, pow_add]; ring
    rw [e]
    refine dvd_sum (fun q hq => ?_)
    have hq' := mem_range.1 hq
    have hg : (p:ℤ)^(k-s) ∣ g q := by
      have hLs : L s = L (s+1) * p := by
        simp only [L]
        rw [mul_assoc, ← pow_succ, show k-(s+1)+1 = k-s by omega]
      have hdiv : p^(k-s) ∣ 3 * L (s+1) * p := by
        rw [mul_assoc, ← hLs]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      have h3 : 3 * L s = 3 * L (s+1) * p := by rw [mul_assoc, ← hLs]
      have r1 := red1 hp (k-s) (3 * L (s+1)) q (by have := hLpos (s+1); omega)
        (by rw [← h3]; omega) hdiv
      have r2 := red2 hp (k-s) (3 * L (s+1)) (L s - 1 - q) hdiv
      have hm : (L s - 1 - q)/p = L (s+1) - 1 - q/p := by
        have hq2 : q/p < L (s+1) := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hLs]; exact hq')
        have hmod := Nat.mod_add_div q p
        have hlt := Nat.mod_lt q hp0
        apply Nat.div_eq_of_lt_le
        · have : (L (s+1) - 1 - q/p + 1) * p = L s - p * (q/p) := by
            rw [show L (s+1) - 1 - q/p + 1 = L (s+1) - q/p by omega, Nat.sub_mul, ← hLs, mul_comm (q/p)]
          have h4 : (L (s+1) - 1 - q/p) * p + p = L s - p * (q/p) := by
            rw [← this]; ring
          have h5 : p * (q/p) + p ≤ L s := by
            rw [hLs, ← Nat.mul_succ, mul_comm (L (s+1))]
            exact Nat.mul_le_mul_left _ hq2
          omega
        · have : (L (s+1) - 1 - q/p + 1) * p = L s - p * (q/p) := by
            rw [show L (s+1) - 1 - q/p + 1 = L (s+1) - q/p by omega, Nat.sub_mul, ← hLs, mul_comm (q/p)]
          omega
      rw [hm, ← h3] at r2
      rw [← h3] at r1
      have key : ((g q : ℤ) : ZMod (p^(k-s))) = 0 := by
        simp only [g, c]
        rw [Int.cast_neg, neg_eq_zero, Int.cast_sub, sub_eq_zero]
        simp only [Int.cast_mul] at r1 r2 ⊢
        rw [r1, r2]
        have : (-1 : ZMod (p^(k-s)))^(q+q/p) * (-1)^q = (-1)^(q/p) := by
          rw [← pow_add, show q+q/p+q = q/p + 2*q by ring, pow_add, pow_mul]; simp
        push_cast
        rw [← this]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at key
      exact_mod_cast key
    have : (p:ℤ)^k = (p:ℤ)^(k-s) * (p:ℤ)^s := by rw [← pow_add, Nat.sub_add_cancel hsk.le]
    rw [this]
    exact mul_dvd_mul hg (hW s hs hsk.le q)
  have last : (p:ℤ)^k ∣ Φ k := by
    let g : ℕ → ℤ := fun q => -(c k q * (-1)^q)
    have e : Φ k = ∑ q ∈ range (L k), g q * Wb k q := by
      rw [← block k le_rfl g]
      refine sum_congr rfl (fun i _ => ?_)
      split_ifs
      · rfl
      · simp only [g, pow_add]; ring
    rw [e]
    exact dvd_sum (fun q _ => dvd_mul_of_dvd_right (hW k hk le_rfl q) _)
  have down : ∀ d s, 0 < s → s + d = k → (p:ℤ)^k ∣ Φ s := by
    intro d
    induction d with
    | zero => intro s _ h; rw [add_zero] at h; rw [h]; exact last
    | succ d ih =>
      intro s hs h
      have := dvd_add (step s hs (by omega)) (ih (s+1) (by omega) (by omega))
      simpa using this
  have h1 := down (k-1) 1 (by omega) (by omega)

  have hNL : N = L 1 * p := by rw [← hL 1 hk, pow_one, mul_comm]
  have cmp : (p:ℤ)^k ∣ (∑ i ∈ range N, if p ∣ i then 0 else
      (Nat.choose (3*N-1) (i-1) : ℤ) * (Nat.choose (3*N + (N-1-i)) (N-1-i) : ℤ) * w i) - Φ 1 := by
    simp only [Φ, ← sum_sub_distrib]
    refine dvd_sum (fun i hi => ?_)
    have hi' := mem_range.1 hi
    by_cases hd : p ∣ i
    · simp [hd]
    rw [if_neg hd, if_neg hd, ← sub_mul]
    refine dvd_mul_of_dvd_left ?_ _
    have hi0 : i ≠ 0 := fun h => hd (h ▸ dvd_zero p)
    have h3 : 3 * N = 3 * L 1 * p := by rw [mul_assoc, ← hNL]
    have hdiv : p^k ∣ 3 * L 1 * p := by
      rw [← h3, hN]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have r1 := red1 hp k (3 * L 1) (i-1) (by have := hLpos 1; omega) (by rw [← h3]; omega) hdiv
    have r2 := red2 hp k (3 * L 1) (N-1-i) hdiv
    have hq : (i-1)/p = i/p := by
      have := Nat.succ_div (a := i-1) (b := p)
      rw [show i-1+1 = i by omega, if_neg hd, add_zero] at this
      exact this.symm
    have hm : (N-1-i)/p = L 1 - 1 - i/p := by
      have hq2 : i/p < L 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hNL]; exact hi')
      have hmod := Nat.mod_add_div i p
      have hlt := Nat.mod_lt i hp0
      have hr0 : i % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      have h5 : p * (i/p) + p ≤ N := by
        rw [hNL, ← Nat.mul_succ, mul_comm (L 1)]
        exact Nat.mul_le_mul_left _ hq2
      have : (L 1 - 1 - i/p + 1) * p = N - p * (i/p) := by
        rw [show L 1 - 1 - i/p + 1 = L 1 - i/p by omega, Nat.sub_mul, ← hNL, mul_comm (i/p)]
      apply Nat.div_eq_of_lt_le
      · have h4 : (L 1 - 1 - i/p) * p + p = N - p * (i/p) := by rw [← this]; ring
        omega
      · omega
    rw [hq, ← h3] at r1
    rw [hm, ← h3] at r2
    have key : (((Nat.choose (3*N-1) (i-1) : ℤ) * (Nat.choose (3*N + (N-1-i)) (N-1-i) : ℤ)
        - (-1)^(i+1+i/p^1) * c 1 (i/p^1) : ℤ) : ZMod (p^k)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero, Int.cast_mul, r1, r2, pow_one]
      simp only [c]
      have : (-1 : ZMod (p^k))^(i-1+i/p) = (-1)^(i+1+i/p) := by
        rw [show i+1+i/p = (i-1+i/p) + 2 by omega, pow_add _ _ 2]; simp
      push_cast
      rw [this]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at key
    exact_mod_cast key
  have := dvd_add cmp h1
  simpa using this

def T (N i : ℕ) : ℕ := (3*N).choose i * (3*N + N - i - 1).choose (N - i)

lemma three_dvd (n : ℕ) (hn : 0 < n) : 3 ∣ ∑ i ∈ range (n+1), T n i := by
  refine dvd_sum (fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 : 3 * n ∣ i * T n i := by
    rcases i with _ | j
    · simp
    have := Nat.add_one_mul_choose_eq (3*n-1) j
    rw [show 3*n-1+1 = 3*n by omega] at this
    unfold T
    rw [← mul_assoc, mul_comm (j+1), ← this, mul_assoc]
    exact dvd_mul_right _ _
  have h2 : 3 * n ∣ (n - i) * T n i := by
    have key : 3 * n ∣ (n-i) * (3*n+n-i-1).choose (n-i) := by
      rcases Nat.eq_zero_or_pos (n-i) with h | h
      · simp [h]
      have e := Nat.choose_succ_right_eq (3*n+n-i-1) (n-i-1)
      rw [show n-i-1+1 = n-i by omega, show 3*n+n-i-1-(n-i-1) = 3*n by omega] at e
      rw [mul_comm (n-i), e]; exact dvd_mul_left _ _
    unfold T
    rw [mul_left_comm]; exact dvd_mul_of_dvd_right key _
  have h3 := dvd_add h1 h2
  rw [← add_mul, Nat.add_sub_cancel' hi', mul_comm 3] at h3
  exact Nat.dvd_of_mul_dvd_mul_left hn h3

lemma a_eq (n : ℕ) (hn : 0 < n) : 3 * OeisA333481.a n = 2 * ∑ i ∈ range (n+1), T n i := by
  have h : OeisA333481.cf (1*n + 2*n) (1*n) = ∑ i ∈ range (n+1), T n i := by
    unfold OeisA333481.cf T
    rw [one_mul, show n + 2*n = 3*n by ring]
  unfold OeisA333481.a OeisA333481.u
  rw [if_neg hn.ne', h]
  obtain ⟨t, ht⟩ := three_dvd n hn
  rw [ht, show 2*n*(3*t) = (2*t) * (1*n+2*n) by ring, Nat.mul_div_cancel _ (by omega)]
  ring

end BdA

open BdA in
public theorem solution : type_of% @_root_.OeisA333481.a_super := by
  intro p n k hp hp5 hn hk
  have hp0 := hp.pos
  set M := n * p^(k-1) with hM
  have hMpos : 0 < M := Nat.mul_pos hn (pow_pos hp0 _)
  have hNM : n * p^k = p * M := by
    rw [hM, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]
  set N := n * p^k with hN
  have hNpos : 0 < N := Nat.mul_pos hn (pow_pos hp0 _)
  have hpZ := Nat.prime_iff_prime_int.1 hp
  have main : (p:ℤ)^(3*k) ∣ (∑ i ∈ range (N+1), (T N i : ℤ)) - ∑ j ∈ range (M+1), (T M j : ℤ) := by
    have split : (∑ i ∈ range (N+1), (T N i : ℤ))
        = (∑ i ∈ range N, if p ∣ i then 0 else (T N i : ℤ))
          + ∑ j ∈ range (M+1), (T N (p*j) : ℤ) := by
      have e1 : ∑ i ∈ range (N+1), (T N i : ℤ)
          = (∑ i ∈ range (N+1), if p ∣ i then 0 else (T N i : ℤ))
            + ∑ i ∈ range (N+1), if p ∣ i then (T N i : ℤ) else 0 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun i _ => by split_ifs <;> simp)
      have e2 : (∑ i ∈ range (N+1), if p ∣ i then 0 else (T N i : ℤ))
          = ∑ i ∈ range N, if p ∣ i then 0 else (T N i : ℤ) := by
        rw [sum_range_succ, if_pos (hNM ▸ dvd_mul_right p M), add_zero]
      have e3 : (∑ i ∈ range (N+1), if p ∣ i then (T N i : ℤ) else 0)
          = ∑ j ∈ range (M+1), (T N (p*j) : ℤ) := by
        rw [← sum_filter]
        have : (range (N+1)).filter (fun i => p ∣ i) = (range (M+1)).image (fun j => p*j) := by
          ext i
          simp only [mem_filter, mem_range, mem_image, Nat.lt_succ_iff]
          constructor
          · rintro ⟨h, j, rfl⟩
            rw [hNM] at h
            exact ⟨j, Nat.le_of_mul_le_mul_left h hp0, rfl⟩
          · rintro ⟨j, h, rfl⟩
            exact ⟨hNM ▸ Nat.mul_le_mul_left p h, dvd_mul_right _ _⟩
        rw [this, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
      rw [e1, e2, e3]
    rw [split, add_sub_assoc, ← sum_sub_distrib]
    refine dvd_add ?_ (dvd_sum (fun j hj => ?_))
    ·
      have : NeZero (p^(3*k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let w : ℕ → ℤ := fun i =>
        ((Ring.inverse (((i:ℤ) * ((N:ℤ) - i) : ℤ) : ZMod (p^(3*k)))).val : ℤ)
      have hw : ∀ i, ¬ p ∣ i → (p:ℤ)^(3*k) ∣ (i:ℤ) * ((N:ℤ) - i) * w i - 1 := by
        intro i hi
        have hu : IsUnit (((i:ℤ) * ((N:ℤ) - i) : ℤ) : ZMod (p^(3*k))) := by
          have hcop : IsCoprime ((i:ℤ) * ((N:ℤ) - i)) ((p^(3*k) : ℕ) : ℤ) := by
            push_cast
            refine IsCoprime.pow_right (IsCoprime.symm ((hpZ.coprime_iff_not_dvd).2 (fun h => ?_)))
            rcases hpZ.dvd_or_dvd h with h | h
            · exact hi (by exact_mod_cast h)
            · have hpN : (p:ℤ) ∣ (N:ℤ) := by exact_mod_cast (hNM ▸ dvd_mul_right p M : p ∣ N)
              have := dvd_sub hpN h
              rw [sub_sub_cancel] at this
              exact hi (by exact_mod_cast this)
          obtain ⟨x, y, hxy⟩ := hcop
          refine isUnit_iff_exists_inv'.2 ⟨(x : ZMod (p^(3*k))), ?_⟩
          have := congrArg (Int.cast : ℤ → ZMod (p^(3*k))) hxy
          rw [Int.cast_add, Int.cast_mul, Int.cast_mul y, Int.cast_natCast, ZMod.natCast_self,
            mul_zero, add_zero, Int.cast_one] at this
          exact this
        have h0 : (((i:ℤ) * ((N:ℤ) - i) * w i - 1 : ℤ) : ZMod (p^(3*k))) = 0 := by
          rw [Int.cast_sub, Int.cast_mul, Int.cast_one, sub_eq_zero]
          simp only [w, Int.cast_natCast, ZMod.natCast_zmod_val]
          exact Ring.mul_inverse_cancel _ hu
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        exact_mod_cast h0
      have nm := nonmult hp hp5 n k hn hk w
        (fun i hi => dvd_trans (pow_dvd_pow _ (by omega)) (hw i hi))
      rw [← hN] at nm
      let G : ℕ → ℤ := fun i => (Nat.choose (3*N-1) (i-1) : ℤ)
        * (Nat.choose (3*N + (N-1-i)) (N-1-i) : ℤ)
      have approx : (p:ℤ)^(3*k) ∣ (∑ i ∈ range N, if p ∣ i then 0 else (T N i : ℤ))
          - 9 * (N:ℤ)^2 * ∑ i ∈ range N, (if p ∣ i then 0 else G i * w i) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine dvd_sum (fun i hi => ?_)
        have hiN := mem_range.1 hi
        by_cases hd : p ∣ i
        · simp [hd]
        rw [if_neg hd, if_neg hd]
        have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero p))
        have e1 := Nat.add_one_mul_choose_eq (3*N-1) (i-1)
        rw [show 3*N-1+1 = 3*N by omega, show i-1+1 = i by omega] at e1
        have e2 := Nat.choose_succ_right_eq (3*N+N-i-1) (N-i-1)
        rw [show N-i-1+1 = N-i by omega, show 3*N+N-i-1-(N-i-1) = 3*N by omega] at e2
        have e3 : (3*N+N-i-1).choose (N-i-1) = (3*N + (N-1-i)).choose (N-1-i) := by
          congr 1 <;> omega
        rw [e3] at e2
        have z1 := congrArg (Nat.cast : ℕ → ℤ) e1
        have z2 := congrArg (Nat.cast : ℕ → ℤ) e2
        rw [Nat.cast_mul, Nat.cast_mul] at z1 z2
        rw [Nat.cast_sub hiN.le] at z2
        have prodeq : (T N i : ℤ) * ((i:ℤ) * ((N:ℤ) - i)) = 9 * (N:ℤ)^2 * G i := by
          unfold T G
          push_cast [-Nat.cast_ofNat] at z1 z2 ⊢
          linear_combination (-(((3*N+N-i-1).choose (N-i) : ℤ) * ((N:ℤ)-i))) * z1
            + (3*(N:ℤ) * ((3*N-1).choose (i-1) : ℤ)) * z2
        have : (T N i : ℤ) - 9 * (N:ℤ)^2 * (G i * w i)
            = -((T N i : ℤ) * ((i:ℤ) * ((N:ℤ) - i) * w i - 1)) := by
          linear_combination (w i) * prodeq
        rw [this]
        exact (dvd_mul_of_dvd_right (hw i hd) _).neg_right
      have big : (p:ℤ)^(3*k) ∣ 9 * (N:ℤ)^2 * ∑ i ∈ range N, (if p ∣ i then 0 else G i * w i) := by
        have h1 : (p:ℤ)^(2*k) ∣ 9 * (N:ℤ)^2 := by
          refine dvd_mul_of_dvd_right ?_ _
          have : (p:ℤ)^k ∣ (N:ℤ) := by exact_mod_cast (hN ▸ dvd_mul_left (p^k) n : p^k ∣ N)
          rw [mul_comm 2, pow_mul]; exact pow_dvd_pow_of_dvd this 2
        rw [show 3*k = 2*k + k by ring, pow_add]
        exact mul_dvd_mul h1 nm
      have := dvd_add approx big
      simpa using this
    ·
      have hj' : j ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hj)

      obtain ⟨t, htk, htj, htmax⟩ : ∃ t, t ≤ k-1 ∧ p^t ∣ j ∧ (t < k-1 → ¬ p^(t+1) ∣ j) := by
        have : ∀ m, ∃ t, t ≤ m ∧ p^t ∣ j ∧ (t < m → ¬ p^(t+1) ∣ j) := by
          intro m
          induction m with
          | zero => exact ⟨0, le_rfl, by simp, by omega⟩
          | succ m ih =>
            obtain ⟨t, h1, h2, h3⟩ := ih
            by_cases h : t < m
            · exact ⟨t, by omega, h2, fun _ => h3 h⟩
            have : t = m := by omega
            subst this
            by_cases hd : p^(t+1) ∣ j
            · exact ⟨t+1, le_rfl, hd, by omega⟩
            · exact ⟨t, by omega, h2, fun _ => hd⟩
        exact this (k-1)
      have hMk : p^(k-1) ∣ M := hM ▸ dvd_mul_left _ _
      have htM : p^t ∣ M := dvd_trans (pow_dvd_pow _ htk) hMk
      have cancel : ∀ x y : ℕ, p^t ∣ x → ¬ p^(t+1) ∣ x → p^(k-1) ∣ x * y → t < k-1 →
          p^(k-1-t) ∣ y := by
        intro x y h1 h2 h3 h4
        obtain ⟨x', hx⟩ := h1
        have hx' : ¬ p ∣ x' := fun h => h2 (by rw [hx, pow_succ]; exact mul_dvd_mul_left _ h)
        have : p^t * p^(k-1-t) ∣ p^t * (x' * y) := by
          rw [← pow_add, Nat.add_sub_cancel' htk, ← mul_assoc, ← hx]; exact h3
        have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp0 t) this
        exact (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hx')).dvd_of_dvd_mul_left this
      have dA : p^(k-1-t) ∣ (3*M).choose j := by
        by_cases h : t < k-1
        · have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h0 => htmax h (h0 ▸ dvd_zero _))
          have e := Nat.add_one_mul_choose_eq (3*M-1) (j-1)
          rw [show 3*M-1+1 = 3*M by omega, show j-1+1 = j by omega] at e
          refine cancel j _ htj (htmax h) ?_ h
          rw [mul_comm, ← e]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hMk _) _
        · rw [show k-1-t = 0 by omega]; simp
      have dB : p^(k-1-t) ∣ (3*M+M-j-1).choose (M-j) := by
        by_cases h : t < k-1
        · have htM1 : p^(t+1) ∣ M := dvd_trans (pow_dvd_pow _ h) hMk
          have hjM : j < M := lt_of_le_of_ne hj' (fun e => htmax h (e ▸ htM1))
          have h1 : p^t ∣ M - j := Nat.dvd_sub htM htj
          have h2 : ¬ p^(t+1) ∣ M - j := by
            intro hd
            have := Nat.dvd_sub htM1 hd
            rw [Nat.sub_sub_self hj'] at this
            exact htmax h this
          have e := Nat.choose_succ_right_eq (3*M+M-j-1) (M-j-1)
          rw [show M-j-1+1 = M-j by omega, show 3*M+M-j-1-(M-j-1) = 3*M by omega] at e
          refine cancel (M-j) _ h1 h2 ?_ h
          rw [mul_comm, e]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hMk _) _
        · rw [show k-1-t = 0 by omega]; simp

      have h3M : p^(k-1) ∣ 3*M := dvd_mul_of_dvd_right hMk _
      have ht3 : p^t ∣ 3*M := dvd_mul_of_dvd_right htM _
      have J1 := jac hp hp5 j (3*M-j) t t (k-1) htj (Nat.dvd_sub ht3 htj)
        (by rw [show j + (3*M-j) = 3*M by omega]; exact h3M)
      have e4 : (M-j) + 3*M = 3*M+M-j := by omega
      have J2 := jac hp hp5 (M-j) (3*M) t (k-1) t (Nat.dvd_sub htM htj) h3M
        (by rw [e4]; exact Nat.dvd_sub (dvd_add ht3 htM) htj)
      have B1 := binom_PQ hp j (3*M-j)
      rw [show j + (3*M-j) = 3*M by omega] at B1
      have B2 := binom_PQ hp (M-j) (3*M)
      rw [e4] at B2
      set A := ((3*M).choose j : ℤ) with hA
      set A' := ((p*(3*M)).choose (p*j) : ℤ) with hA'
      set B := ((3*M+M-j-1).choose (M-j) : ℤ) with hB
      set B' := ((3*N+N-p*j-1).choose (N-p*j) : ℤ) with hB'
      have hBB : B' * P p (M-j) = B * Q p (3*M) (M-j) := by
        have e5 : N - p*j = p*(M-j) := by rw [hNM, Nat.mul_sub]
        have e6 : 3*N+N-p*j = p*(3*M+M-j) := by
          rw [hNM, Nat.mul_sub, Nat.mul_add, mul_left_comm 3]
        have pos : 0 < 3*M+M-j := by omega
        have f : ∀ n m : ℕ, 0 < n → m ≤ n → ((n-1).choose m : ℤ) * n = (n.choose m : ℤ) * ((n:ℤ) - m) := by
          intro n m hn hm
          have := Nat.choose_mul_succ_eq (n-1) m
          rw [show n-1+1 = n by omega] at this
          have := congrArg (Nat.cast : ℕ → ℤ) this
          rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm] at this
        have f1 := f (3*M+M-j) (M-j) pos (by omega)
        have f2 := f (p*(3*M+M-j)) (p*(M-j)) (Nat.mul_pos hp0 pos) (Nat.mul_le_mul_left _ (by omega))
        have d1 : ((3*M+M-j : ℕ):ℤ) - ((M-j : ℕ):ℤ) = 3*(M:ℤ) := by omega
        rw [d1] at f1
        have d2 : ((p*(3*M+M-j) : ℕ):ℤ) - ((p*(M-j) : ℕ):ℤ) = (p:ℤ) * (3*(M:ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub, d1]
        rw [d2, Nat.cast_mul p (3*M+M-j)] at f2
        rw [hB', e5, e6]
        have hp0Z : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hn0 : ((3*M+M-j : ℕ):ℤ) ≠ 0 := by exact_mod_cast pos.ne'
        have g2 : ((p*(3*M+M-j)-1).choose (p*(M-j)) : ℤ) * ((3*M+M-j : ℕ):ℤ)
            = ((p*(3*M+M-j)).choose (p*(M-j)) : ℤ) * (3*(M:ℤ)) := by
          refine mul_left_cancel₀ hp0Z ?_
          linear_combination f2
        refine mul_left_cancel₀ hn0 ?_
        rw [hB]
        linear_combination (P p (M-j)) * g2 + (3*(M:ℤ)) * B2 - (Q p (3*M) (M-j)) * f1
      have hT' : (T N (p*j) : ℤ) = A' * B' := by
        unfold T
        rw [Nat.cast_mul, hA', hB']
        congr 3
        rw [hNM, mul_left_comm]
      have hT : (T M j : ℤ) = A * B := by
        unfold T; rw [Nat.cast_mul]
      rw [hT', hT]
      have diff : (A'*B' - A*B) * (P p j * P p (M-j))
          = (A*B) * (Q p (3*M-j) j * Q p (3*M) (M-j) - P p j * P p (M-j)) := by
        linear_combination (B' * P p (M-j)) * B1 + (A * Q p (3*M-j) j) * hBB
      have hQQ : (p:ℤ)^(k+2+2*t) ∣ Q p (3*M-j) j * Q p (3*M) (M-j) - P p j * P p (M-j) := by
        have e7 : k+2+2*t = 3+t+t+(k-1) := by omega
        have e8 : k+2+2*t = 3+t+(k-1)+t := by omega
        have x1 : (p:ℤ)^(k+2+2*t) ∣ Q p (3*M-j) j - P p j := e7 ▸ J1
        have x2 : (p:ℤ)^(k+2+2*t) ∣ Q p (3*M) (M-j) - P p (M-j) := e8 ▸ J2
        have := dvd_add (dvd_mul_of_dvd_left x1 (Q p (3*M) (M-j))) (dvd_mul_of_dvd_right x2 (P p j))
        have e : (Q p (3*M-j) j - P p j) * Q p (3*M) (M-j) + P p j * (Q p (3*M) (M-j) - P p (M-j))
            = Q p (3*M-j) j * Q p (3*M) (M-j) - P p j * P p (M-j) := by ring
        rwa [e] at this
      have hAB : (p:ℤ)^((k-1-t)+(k-1-t)) ∣ A*B := by
        rw [pow_add, hA, hB]
        exact mul_dvd_mul (by exact_mod_cast dA) (by exact_mod_cast dB)
      have total : (p:ℤ)^(3*k) ∣ (A'*B' - A*B) * (P p j * P p (M-j)) := by
        rw [diff, show 3*k = ((k-1-t)+(k-1-t)) + (k+2+2*t) by omega, pow_add]
        exact mul_dvd_mul hAB hQQ
      refine hpZ.pow_dvd_of_dvd_mul_right _ (fun h => ?_) total
      rcases hpZ.dvd_or_dvd h with h | h
      · exact P_not_dvd hp _ h
      · exact P_not_dvd hp _ h
  have h1 := a_eq N hNpos
  have h2 := a_eq M hMpos
  have cop : IsCoprime ((p:ℤ)^(3*k)) 3 := by
    refine IsCoprime.pow_left ((hpZ.coprime_iff_not_dvd).2 (fun h => ?_))
    have : p ∣ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this; omega
  have fin : (p:ℤ)^(3*k) ∣ (OeisA333481.a N : ℤ) - (OeisA333481.a M : ℤ) := by
    refine cop.dvd_of_dvd_mul_left ?_
    have z1 := congrArg (Nat.cast : ℕ → ℤ) h1
    have z2 := congrArg (Nat.cast : ℕ → ℤ) h2
    push_cast at z1 z2
    have : 3 * ((OeisA333481.a N : ℤ) - (OeisA333481.a M : ℤ))
        = 2 * ((∑ i ∈ range (N+1), (T N i : ℤ)) - ∑ j ∈ range (M+1), (T M j : ℤ)) := by
      linear_combination z1 - z2
    rw [this]; exact dvd_mul_of_dvd_right main 2
  refine (Nat.modEq_iff_dvd.2 ?_).symm
  exact_mod_cast fin
