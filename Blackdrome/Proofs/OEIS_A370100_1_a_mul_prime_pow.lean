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
import Blackdrome.Statements.OEIS_A370100_1

open Finset

namespace Sol

variable {p : ℕ}

def U (p m : ℕ) : Finset ℕ := (range m).filter (fun t => ¬ p ∣ t)

def V (p c b : ℕ) : ℕ := ∏ i ∈ range b, ∏ r ∈ Ico 1 p, (c * p + (i * p + r))

lemma block {M : Type*} [CommMonoid M] (hp : 0 < p) (f : ℕ → M) (b : ℕ) :
    ∏ t ∈ U p (b * p), f t = ∏ i ∈ range b, ∏ r ∈ Ico 1 p, f (i * p + r) := by
  induction b with
  | zero => simp [U]
  | succ b ih =>
    rw [prod_range_succ, ← ih]
    have h1 : U p ((b+1) * p) = U p (b*p) ∪ (Ico 1 p).image (fun r => b * p + r) := by
      ext t
      simp only [U, mem_union, mem_filter, mem_range, mem_image, mem_Ico]
      constructor
      · rintro ⟨h, hd⟩
        by_cases ht : t < b * p
        · exact Or.inl ⟨ht, hd⟩
        · right
          refine ⟨t - b*p, ⟨?_, ?_⟩, by omega⟩
          · rcases Nat.eq_or_lt_of_le (not_lt.mp ht) with h' | h'
            · exact absurd (h' ▸ dvd_mul_left p b) hd
            · omega
          · rw [add_mul, one_mul] at h; omega
      · rintro (⟨h, hd⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
        · exact ⟨lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega)), hd⟩
        · refine ⟨by rw [add_mul, one_mul]; omega, ?_⟩
          rw [Nat.dvd_add_right (dvd_mul_left p b)]
          exact Nat.not_dvd_of_pos_of_lt (by omega) hr2
    rw [h1, prod_union, prod_image]
    · intro x _ y _ h; exact Nat.add_left_cancel h
    · rw [disjoint_left]
      intro t ht h2
      simp only [U, mem_filter, mem_range, mem_image, mem_Ico] at ht h2
      obtain ⟨r, _, rfl⟩ := h2
      omega

lemma sblock {M : Type*} [AddCommMonoid M] (hp : 0 < p) (f : ℕ → M) (b : ℕ) :
    ∑ t ∈ U p (b * p), f t = ∑ i ∈ range b, ∑ r ∈ Ico 1 p, f (i * p + r) :=
  block (M := Multiplicative M) hp f b

lemma V_eq (hp : 0 < p) (c b : ℕ) : V p c b = ∏ t ∈ U p (b*p), (c * p + t) :=
  (block hp (fun t => c * p + t) b).symm

lemma fact_V (hp : 0 < p) (c b : ℕ) :
    (c*p + b*p).factorial = (c*p).factorial * V p c b * p^b * ∏ i ∈ range b, (c+i+1) := by
  induction b with
  | zero => simp [V]
  | succ b ih =>
    have key : ∀ n, (c*p + b*p + n).factorial
        = (c*p+b*p).factorial * ∏ r ∈ Ico 1 (n+1), (c*p + (b*p + r)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [prod_Ico_succ_top (by omega), ← mul_assoc, ← ihn, ← add_assoc, Nat.factorial_succ,
          mul_comm]
        congr 1; ring
    have h1 : c*p + (b+1)*p = c*p + b*p + p := by ring
    have h2 : ∏ r ∈ Ico 1 (p+1), (c*p + (b*p + r))
        = (∏ r ∈ Ico 1 p, (c*p + (b*p + r))) * ((c+b+1) * p) := by
      rw [prod_Ico_succ_top (by omega)]; congr 1; ring
    rw [h1, key, h2, ih]
    unfold V
    rw [prod_range_succ, prod_range_succ, pow_succ]
    ring

lemma choose_V (hp : 0 < p) (c b : ℕ) :
    ((c+b)*p).choose (b*p) * V p 0 b = (c+b).choose b * V p c b := by
  have h1 := fact_V hp c b
  have h2 := fact_V hp 0 b
  simp only [zero_mul, zero_add, Nat.factorial_zero, one_mul] at h2
  have h3 := Nat.add_choose_mul_factorial_mul_factorial (c*p) (b*p)
  have h4 : (c+b).choose b * b.factorial = ∏ i ∈ range b, (c+i+1) := by
    rw [mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl (fun i _ => by ring)
  rw [← add_mul] at h3 h1
  have hpos : 0 < (c*p).factorial * p^b * b.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (pow_pos hp _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h5 : ∏ i ∈ range b, (i+1) = b.factorial := prod_range_add_one_eq_factorial b
  rw [h5] at h2
  calc ((c+b)*p).choose (b*p) * V p 0 b * ((c*p).factorial * p^b * b.factorial)
      = ((c+b)*p).choose (b*p) * (c*p).factorial * (V p 0 b * p^b * b.factorial) := by
        ring
    _ = ((c+b)*p).factorial := by rw [← h2]; exact h3
    _ = (c+b).choose b * V p c b * ((c*p).factorial * p^b * b.factorial) := by
        rw [h1, ← h4]; ring

lemma cop (hp : p.Prime) {t e : ℕ} (ht : ¬ p ∣ t) : Nat.Coprime t (p^e) :=
  Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr ht).symm)

lemma inv_mul (hp : p.Prime) {t e : ℕ} (ht : ¬ p ∣ t) :
    (t : ZMod (p^e)) * (t : ZMod (p^e))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one t (cop hp ht)

lemma map_inv' (hp : p.Prime) {t e d : ℕ} (h : p^d ∣ p^e) (ht : ¬ p ∣ t) :
    ZMod.castHom h (ZMod (p^d)) (t : ZMod (p^e))⁻¹ = (t : ZMod (p^d))⁻¹ := by
  have h1 := congrArg (ZMod.castHom h (ZMod (p^d))) (inv_mul (e := e) hp ht)
  rw [map_mul, map_one, map_natCast] at h1
  have h2 := inv_mul (e := d) hp ht
  calc _ = ((t : ZMod (p^d)) * (t : ZMod (p^d))⁻¹) *
        ZMod.castHom h (ZMod (p^d)) (t : ZMod (p^e))⁻¹ := by rw [h2, one_mul]
    _ = ((t : ZMod (p^d)) * ZMod.castHom h (ZMod (p^d)) (t : ZMod (p^e))⁻¹)
        * (t : ZMod (p^d))⁻¹ := by ring
    _ = _ := by rw [h1, one_mul]

lemma lift_dvd {e d : ℕ} (hp : 0 < p) (h : p^d ∣ p^e) (x : ZMod (p^e))
    (hx : ZMod.castHom h (ZMod (p^d)) x = 0) : ∃ z, x = (p:ZMod (p^e))^d * z := by
  have : NeZero (p^e) := ⟨(pow_pos hp _).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := hx
  refine ⟨z, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hz]; push_cast; ring

lemma pzero {e d : ℕ} (h : e ≤ d) : (p : ZMod (p^e))^d = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow _ h

lemma blocks_sum (hp : p.Prime) (v u : ℕ) (g : ℕ → ZMod (p^(v+1))) :
    ∑ t ∈ U p (u * p^(v+1)), g t
      = ∑ b ∈ range u, ∑ t ∈ U p (p^(v+1)), g (b * p^(v+1) + t) := by
  induction u with
  | zero => simp [U]
  | succ u ih =>
    rw [sum_range_succ, ← ih]
    unfold U
    rw [sum_filter, sum_filter, sum_filter, add_mul, one_mul, sum_range_add]
    congr 1
    refine sum_congr rfl (fun t _ => ?_)
    have : p ∣ u * p^(v+1) := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) _
    simp only [Nat.dvd_add_right this]

lemma sum_sq (hp : p.Prime) (hp5 : 5 ≤ p) (v L : ℕ) (hL : p^(v+1) ∣ L) :
    ∑ t ∈ U p L, ((t : ZMod (p^(v+1)))⁻¹)^2 = 0 := by
  have : NeZero (p^(v+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨u, rfl⟩ := hL
  rw [mul_comm, blocks_sum hp]
  refine sum_eq_zero (fun b _ => ?_)
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  set Q := p^(v+1) with hQ
  set S := ∑ t ∈ U p Q, ((t : ZMod Q)⁻¹)^2 with hS
  have hpQ : p ∣ Q := dvd_pow_self p (by omega)
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hmem : ∀ t ∈ U p Q, (2*t) % Q ∈ U p Q := by
    intro t ht
    simp only [U, mem_filter, mem_range] at ht ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
    rw [Nat.dvd_mod_iff hpQ, hp.dvd_mul]
    exact fun h => h.elim h2 ht.2
  have hinj : Set.InjOn (fun t => (2*t) % Q) (U p Q) := by
    intro x hx y hy h
    simp only [U, coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
    have h' : 2 * x ≡ 2 * y [MOD Q] := h
    have := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm (cop (e := v+1) hp h2)) h'
    exact Nat.ModEq.eq_of_lt_of_lt this hx.1 hy.1
  have himg : (U p Q).image (fun t => (2*t) % Q) = U p Q := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (card_image_of_injOn hinj).ge
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hmem t ht
  have e1 : S = ∑ t ∈ U p Q, ((((2*t) % Q : ℕ) : ZMod Q)⁻¹)^2 := by
    conv_lhs => rw [hS, ← himg]
    rw [sum_image hinj]
  have e2 : (4 : ZMod Q) * S = S := by
    conv_lhs => rw [e1]
    rw [mul_sum, hS]
    refine sum_congr rfl (fun t ht => ?_)
    have ht' : ¬ p ∣ t := (mem_filter.mp ht).2
    have h2t : ¬ p ∣ 2*t := by rw [hp.dvd_mul]; exact fun h => h.elim h2 ht'
    rw [ZMod.natCast_mod]
    have a1 : ((2*t : ℕ) : ZMod Q) * ((2*t : ℕ) : ZMod Q)⁻¹ = 1 := inv_mul hp h2t
    have a2 : (t : ZMod Q) * (t : ZMod Q)⁻¹ = 1 := inv_mul hp ht'
    have a3 : (2 : ZMod Q) * ((2*t : ℕ) : ZMod Q)⁻¹ = (t : ZMod Q)⁻¹ := by
      push_cast at a1 ⊢
      linear_combination (t : ZMod Q)⁻¹ * a1 - (2 * (2 * (t:ZMod Q))⁻¹) * a2
    rw [← a3]; ring
  have a3 : ((3:ℕ) : ZMod Q) * ((3:ℕ) : ZMod Q)⁻¹ = 1 := inv_mul hp h3
  push_cast at a3
  linear_combination ((3 : ZMod Q)⁻¹) * e2 - S * a3

lemma alt_sum (hp : p.Prime) (hp2 : Odd p) (v L : ℕ) (hL : p^(v+1) ∣ L) :
    ∑ t ∈ U p L, (-1 : ZMod (p^(v+1)))^t * ((t : ZMod (p^(v+1)))⁻¹)^2 = 0 := by
  have : NeZero (p^(v+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨u, rfl⟩ := hL
  rw [mul_comm, blocks_sum hp]
  refine sum_eq_zero (fun b _ => ?_)
  set Q := p^(v+1) with hQ
  have hodd : Odd Q := hp2.pow
  set S := ∑ t ∈ U p Q, (-1 : ZMod Q)^t * ((t : ZMod Q)⁻¹)^2 with hS
  have e0 : ∑ t ∈ U p Q, (-1 : ZMod Q)^(b*Q+t) * (((b*Q+t : ℕ) : ZMod Q)⁻¹)^2
      = (-1)^(b*Q) * S := by
    rw [hS, mul_sum]
    refine sum_congr rfl (fun t _ => ?_)
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, pow_add]; ring
  rw [e0]
  have hpQ : p ∣ Q := dvd_pow_self p (by omega)
  have hr : ∀ t ∈ U p Q, Q - t ∈ U p Q ∧ t ≤ Q ∧ 0 < t := by
    intro t ht
    simp only [U, mem_filter, mem_range] at ht ⊢
    have t0 : 0 < t := Nat.pos_of_ne_zero (fun h => ht.2 (h ▸ dvd_zero p))
    refine ⟨⟨by omega, fun h => ht.2 ?_⟩, ht.1.le, t0⟩
    have := Nat.dvd_sub hpQ h
    rwa [Nat.sub_sub_self ht.1.le] at this
  have e1 : S = ∑ t ∈ U p Q, (-1 : ZMod Q)^(Q-t) * (((Q-t : ℕ) : ZMod Q)⁻¹)^2 := by
    refine sum_nbij' (fun t => Q - t) (fun t => Q - t) (fun t ht => (hr t ht).1)
      (fun t ht => (hr t ht).1) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · have := (hr t ht).2.1; show Q - (Q - t) = t; omega
    · have := (hr t ht).2.1; show Q - (Q - t) = t; omega
    · have := (hr t ht).2.1
      show _ = (-1 : ZMod Q)^(Q-(Q-t)) * (((Q-(Q-t) : ℕ) : ZMod Q)⁻¹)^2
      rw [Nat.sub_sub_self this]
  have e2 : S = -S := by
    conv_lhs => rw [e1]
    rw [hS, ← sum_neg_distrib]
    refine sum_congr rfl (fun t ht => ?_)
    have htQ := (hr t ht).2.1
    have ht' : ¬ p ∣ t := (mem_filter.mp ht).2
    have ht2 : ¬ p ∣ Q - t := (mem_filter.mp (hr t ht).1).2
    have s : (-1 : ZMod Q)^(Q-t) = -(-1)^t := by
      have h1 : (-1 : ZMod Q)^(Q-t) * (-1)^t = -1 := by
        rw [← pow_add, Nat.sub_add_cancel htQ, hodd.neg_one_pow]
      have h2 : ((-1 : ZMod Q)^t) * (-1)^t = 1 := by
        rw [← mul_pow]; simp
      linear_combination (-1 : ZMod Q)^t * h1 - (-1 : ZMod Q)^(Q-t) * h2
    have i : (((Q-t : ℕ) : ZMod Q)⁻¹) = -(t : ZMod Q)⁻¹ := by
      have a1 := inv_mul (e := v+1) hp ht2
      have a2 := inv_mul (e := v+1) hp ht'
      rw [← hQ] at a1 a2
      have c : ((Q-t : ℕ) : ZMod Q) = -(t : ZMod Q) := by
        rw [Nat.cast_sub htQ, ZMod.natCast_self, zero_sub]
      rw [c] at a1 ⊢
      linear_combination (-(t : ZMod Q)⁻¹) * a1 - (-(t:ZMod Q))⁻¹ * a2
    rw [s, i]; ring
  have h2 : ¬ p ∣ 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst this; exact absurd hp2 (by decide)
  have a2 : ((2:ℕ) : ZMod Q) * ((2:ℕ) : ZMod Q)⁻¹ = 1 := inv_mul hp h2
  push_cast at a2
  have : S = 0 := by linear_combination ((2 : ZMod Q)⁻¹) * e2 - S * a2
  rw [this, mul_zero]

lemma V_unit (hp : p.Prime) (c b : ℕ) : ¬ p ∣ V p c b := by
  rw [V_eq hp.pos, (Nat.prime_iff.mp hp).dvd_finset_prod_iff]
  rintro ⟨t, ht, h⟩
  exact (mem_filter.mp ht).2 ((Nat.dvd_add_right (dvd_mul_left p c)).mp h)

lemma jac (hp : p.Prime) (hp5 : 5 ≤ p) (c b α β γ : ℕ) (ha : p^α ∣ c + b) (hb : p^β ∣ b)
    (hc : p^γ ∣ c) (h : β ≤ α + γ + 1) :
    (V p c b : ZMod (p^(3+α+β+γ))) = V p 0 b := by
  set E := 3+α+β+γ with hE
  have : NeZero (p^E) := ⟨(pow_pos hp.pos _).ne'⟩
  set d : ZMod (p^E) := (c:ZMod (p^E)) * ((c+b : ℕ) : ZMod (p^E)) * (p:ZMod (p^E))^2 with hd
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨c', hc'⟩ := hc
  have hd' : d = (p:ZMod (p^E))^(α+γ+2) * (a' * c') := by
    rw [hd, ha', hc']; push_cast; ring
  have hd2 : d * d = 0 := by
    have : d*d = (p:ZMod (p^E))^((α+γ+2)+(α+γ+2)) * ((a' * c') * (a' * c')) := by
      rw [hd', pow_add]; ring
    rw [this, pzero (by omega), zero_mul]
  set u : ℕ → ZMod (p^E) := fun t => (t:ZMod (p^E)) * ((b*p - t : ℕ) : ZMod (p^E)) with hu
  have hr : ∀ t ∈ U p (b*p), b*p - t ∈ U p (b*p) ∧ t ≤ b*p := by
    intro t ht
    simp only [U, mem_filter, mem_range] at ht ⊢
    have t0 : 0 < t := Nat.pos_of_ne_zero (fun h => ht.2 (h ▸ dvd_zero p))
    refine ⟨⟨by omega, fun h => ht.2 ?_⟩, ht.1.le⟩
    have := Nat.dvd_sub (dvd_mul_left p b) h
    rwa [Nat.sub_sub_self ht.1.le] at this
  have refl : ∀ f : ℕ → ZMod (p^E), ∏ t ∈ U p (b*p), f (b*p - t) = ∏ t ∈ U p (b*p), f t := by
    intro f
    refine prod_nbij' (fun t => b*p - t) (fun t => b*p - t) (fun t ht => (hr t ht).1)
      (fun t ht => (hr t ht).1) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => rfl)
    · have := (hr t ht).2; show b*p - (b*p - t) = t; omega
    · have := (hr t ht).2; show b*p - (b*p - t) = t; omega
  have hu1 : ∀ t ∈ U p (b*p), u t * ((t:ZMod (p^E))⁻¹ * ((b*p - t : ℕ) : ZMod (p^E))⁻¹) = 1 := by
    intro t ht
    have a1 := inv_mul (e := E) hp (mem_filter.mp ht).2
    have a2 := inv_mul (e := E) hp (mem_filter.mp (hr t ht).1).2
    simp only [hu]
    linear_combination (((b*p - t : ℕ) : ZMod (p^E)) * ((b*p - t : ℕ) : ZMod (p^E))⁻¹) * a1 + a2
  set w : ℕ → ZMod (p^E) := fun t => (t:ZMod (p^E))⁻¹ * ((b*p - t : ℕ) : ZMod (p^E))⁻¹ with hw
  have sq0 : (V p 0 b : ZMod (p^E))^2 = ∏ t ∈ U p (b*p), u t := by
    rw [V_eq hp.pos, sq]; push_cast
    simp only [zero_mul, zero_add, hu]
    rw [prod_mul_distrib, refl (fun t => (t : ZMod (p^E)))]
  have sqc : (V p c b : ZMod (p^E))^2 = ∏ t ∈ U p (b*p), (u t + d) := by
    rw [V_eq hp.pos, sq]; push_cast
    conv_lhs => arg 2; rw [← refl (fun t => (c:ZMod (p^E)) * p + t)]
    rw [← prod_mul_distrib]
    refine prod_congr rfl (fun t ht => ?_)
    simp only [hu, hd]
    rw [Nat.cast_sub (hr t ht).2]; push_cast; ring
  have expand : ∀ s : Finset ℕ, ∏ t ∈ s, (1 + d * w t) = 1 + d * ∑ t ∈ s, w t := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [prod_insert hx, sum_insert hx, ih]
      linear_combination (w x * ∑ t ∈ s, w t) * hd2
  have hsum : d * ∑ t ∈ U p (b*p), w t = 0 := by
    have hdv : p^(β+1) ∣ p^E := pow_dvd_pow _ (by omega)
    have hQb : p^(β+1) ∣ b*p := by rw [pow_succ]; exact mul_dvd_mul hb dvd_rfl
    have : ZMod.castHom hdv (ZMod (p^(β+1))) (∑ t ∈ U p (b*p), w t) = 0 := by
      rw [map_sum]
      have : ∀ t ∈ U p (b*p), ZMod.castHom hdv (ZMod (p^(β+1))) (w t)
          = -((t : ZMod (p^(β+1)))⁻¹)^2 := by
        intro t ht
        have ht2 := (mem_filter.mp (hr t ht).1).2
        have ht1 := (mem_filter.mp ht).2
        simp only [hw]
        rw [map_mul, map_inv' hp hdv ht1, map_inv' hp hdv ht2]
        have c0 : ((b*p - t : ℕ) : ZMod (p^(β+1))) = -(t : ZMod (p^(β+1))) := by
          rw [Nat.cast_sub (hr t ht).2, (ZMod.natCast_eq_zero_iff _ _).mpr hQb, zero_sub]
        have a1 := inv_mul (e := β+1) hp ht2
        have a2 := inv_mul (e := β+1) hp ht1
        have i : (((b*p - t : ℕ) : ZMod (p^(β+1)))⁻¹) = -(t : ZMod (p^(β+1)))⁻¹ := by
          rw [c0] at a1 ⊢
          linear_combination (-(t : ZMod (p^(β+1)))⁻¹) * a1 - (-(t:ZMod (p^(β+1))))⁻¹ * a2
        rw [i]; ring
      rw [sum_congr rfl this, sum_neg_distrib, sum_sq hp hp5 β _ hQb, neg_zero]
    obtain ⟨z, hz⟩ := lift_dvd hp.pos hdv _ this
    rw [hz, hd']
    have : (p:ZMod (p^E))^(α+γ+2) * (a' * c') * ((p:ZMod (p^E))^(β+1) * z)
        = (p:ZMod (p^E))^((α+γ+2)+(β+1)) * (a' * c' * z) := by rw [pow_add _ (α+γ+2)]; ring
    rw [this, pzero (by omega), zero_mul]
  have sqeq : (V p c b : ZMod (p^E))^2 = (V p 0 b : ZMod (p^E))^2 := by
    rw [sqc, sq0]
    have : ∀ t ∈ U p (b*p), u t + d = u t * (1 + d * w t) := by
      intro t ht
      have := hu1 t ht
      linear_combination (-d) * this
    rw [prod_congr rfl this, prod_mul_distrib, expand, hsum, add_zero, mul_one]
  have hz : (p:ℤ)^E ∣ ((V p c b : ℤ) - V p 0 b) * ((V p c b : ℤ) + V p 0 b) := by
    have : (((((V p c b : ℤ) - V p 0 b) * ((V p c b : ℤ) + V p 0 b)) : ℤ) : ZMod (p^E)) = 0 := by
      push_cast; linear_combination sqeq
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this
  have hnd : ¬ (p:ℤ) ∣ ((V p c b : ℤ) + V p 0 b) := by
    intro hh
    have h1 : (((V p c b : ℤ) + V p 0 b : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    have h2 : (V p c b : ZMod p) = V p 0 b := by
      unfold V; push_cast; simp
    push_cast at h1
    rw [h2] at h1
    have h3 : ((2 * V p 0 b : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_mul] at h3
    rcases h3 with h3 | h3
    · have := Nat.le_of_dvd (by omega) h3; omega
    · exact V_unit hp 0 b h3
  have := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right E hnd hz
  have h0 : ((((V p c b : ℤ) - V p 0 b) : ℤ) : ZMod (p^E)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast this
  push_cast at h0
  exact sub_eq_zero.mp h0

lemma val_lemma (hp : p.Prime) {C i e w : ℕ} (h : p^e ∣ C * i) (hi : ¬ p^(w+1) ∣ i) :
    p^(e-w) ∣ C := by
  have hi0 : i ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  obtain ⟨t, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0 p hp.ne_one
  have ht : t ≤ w := by
    by_contra hc
    exact hi (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)
  have h1 : p^e ∣ C * p^t := by
    rw [← mul_assoc] at h
    exact Nat.Coprime.dvd_of_dvd_mul_right (cop hp hu).symm h
  rcases le_or_gt e t with h2 | h2
  · rw [show e - w = 0 by omega]; simp
  · have : p^(e-t) * p^t ∣ C * p^t := by rwa [← pow_add, Nat.sub_add_cancel h2.le]
    exact (pow_dvd_pow _ (by omega)).trans (Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos _) this)

lemma exw (p i K : ℕ) : ∃ w ≤ K, p^w ∣ i ∧ (w < K → ¬ p^(w+1) ∣ i) := by
  induction K with
  | zero => exact ⟨0, le_rfl, by simp, by omega⟩
  | succ K ih =>
    obtain ⟨w, hw, h1, h2⟩ := ih
    by_cases h : w < K
    · exact ⟨w, by omega, h1, fun _ => h2 h⟩
    · have : w = K := by omega
      subst this
      by_cases h' : p^(w+1) ∣ i
      · exact ⟨w+1, le_rfl, h', by omega⟩
      · exact ⟨w, by omega, h1, fun _ => h'⟩

lemma absorb (n m : ℕ) (hn : 0 < n) : (n-1).choose m * n = n.choose m * (n-m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  simpa using Nat.choose_mul_succ_eq k m

lemma pred_V (hp : 0 < p) (A q : ℕ) (hA : 0 < A) (hq : q ≤ A) :
    (A*p-1).choose (q*p) * V p 0 q = (A-1).choose q * V p (A-q) q := by
  have h := choose_V hp (A-q) q
  rw [Nat.sub_add_cancel hq] at h
  have h1 := absorb (A*p) (q*p) (Nat.mul_pos hA hp)
  have h2 := absorb A q hA
  rw [← Nat.sub_mul] at h1
  have h3 : (A*p-1).choose (q*p) * A = (A*p).choose (q*p) * (A-q) := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_assoc, h1]; ring
  apply Nat.eq_of_mul_eq_mul_right hA
  calc (A*p-1).choose (q*p) * V p 0 q * A = ((A*p-1).choose (q*p) * A) * V p 0 q := by ring
    _ = ((A*p).choose (q*p) * V p 0 q) * (A-q) := by rw [h3]; ring
    _ = (A.choose q * (A-q)) * V p (A-q) q := by rw [h]; ring
    _ = _ := by rw [← h2]; ring

lemma V_cancel (hp : p.Prime) {e q : ℕ} {x y : ZMod (p^e)}
    (h : x * (V p 0 q : ZMod (p^e)) = y * (V p 0 q : ZMod (p^e))) : x = y := by
  have a := inv_mul (e := e) hp (V_unit hp 0 q)
  linear_combination ((V p 0 q : ZMod (p^e))⁻¹) * h - (x - y) * a

lemma red1 (hp : p.Prime) (hodd : Odd p) (k A q r : ℕ) (hA : 0 < A) (hq : q < A)
    (hdiv : p^k ∣ A*p) (hr : r < p) :
    (((A*p-1).choose (q*p+r) : ℕ) : ZMod (p^k)) = (-1)^r * ((A-1).choose q : ℕ) := by
  have h0 : ((A*p : ℕ) : ZMod (p^k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  induction r with
  | zero =>
    rw [add_zero, pow_zero, one_mul]
    apply V_cancel hp (q := q)
    have := congrArg (fun n : ℕ => (n : ZMod (p^k))) (pred_V hp.pos A q hA hq.le)
    push_cast at this
    rw [this]; congr 1
    have e1 : (V p (A-q) q : ZMod (p^k)) = ∏ t ∈ U p (q*p), (-((q*p - t : ℕ) : ZMod (p^k))) := by
      rw [V_eq hp.pos]; push_cast
      refine prod_congr rfl (fun t ht => ?_)
      have htl : t ≤ q*p := (mem_range.mp (mem_filter.mp ht).1).le
      rw [Nat.cast_sub htl, Nat.cast_sub hq.le]; push_cast
      push_cast at h0
      linear_combination h0
    have e2 : ∏ t ∈ U p (q*p), (-((q*p - t : ℕ) : ZMod (p^k)))
        = ∏ t ∈ U p (q*p), (-(t : ZMod (p^k))) := by
      have hh : ∀ t ∈ U p (q*p), q*p - t ∈ U p (q*p) ∧ t ≤ q*p := by
        intro t ht
        simp only [U, mem_filter, mem_range] at ht ⊢
        have t0 : 0 < t := Nat.pos_of_ne_zero (fun h => ht.2 (h ▸ dvd_zero p))
        refine ⟨⟨by omega, fun h => ht.2 ?_⟩, ht.1.le⟩
        have := Nat.dvd_sub (dvd_mul_left p q) h
        rwa [Nat.sub_sub_self ht.1.le] at this
      refine prod_nbij' (fun t => q*p - t) (fun t => q*p - t) (fun t ht => (hh t ht).1)
        (fun t ht => (hh t ht).1) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => rfl)
      · have := (hh t ht).2; show q*p - (q*p - t) = t; omega
      · have := (hh t ht).2; show q*p - (q*p - t) = t; omega
    have e3 : ∏ t ∈ U p (q*p), (-(t : ZMod (p^k))) = (V p 0 q : ZMod (p^k)) := by
      rw [V_eq hp.pos, block hp.pos]; push_cast
      rw [block hp.pos (fun t => (0:ZMod (p^k)) * p + t)]
      refine prod_congr rfl (fun i _ => ?_)
      rw [prod_neg]
      have : Even (Ico 1 p).card := by
        rw [Nat.card_Ico]; obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
      rw [this.neg_one_pow, one_mul]
      simp
    rw [e1, e2, e3]
  | succ r ih =>
    have ih' := ih (by omega)
    have hnd : ¬ p ∣ q*p+(r+1) := by
      rw [Nat.dvd_add_right (dvd_mul_left p q)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have hlt : q*p+(r+1) ≤ A*p := by
      have : (q+1)*p ≤ A*p := Nat.mul_le_mul_right _ hq
      rw [add_mul, one_mul] at this; omega
    have key := Nat.choose_succ_right_eq (A*p-1) (q*p+r)
    have k2 := congrArg (fun n : ℕ => (n : ZMod (p^k))) key
    have c : ((A*p-1 - (q*p+r) : ℕ) : ZMod (p^k)) = -((q*p+(r+1) : ℕ) : ZMod (p^k)) := by
      rw [show A*p-1-(q*p+r) = A*p - (q*p+(r+1)) by omega, Nat.cast_sub hlt, h0, zero_sub]
    simp only [Nat.cast_mul] at k2
    rw [c, ih', show q*p+r+1 = q*p+(r+1) by ring] at k2
    have a := inv_mul (e := k) hp hnd
    rw [pow_succ]
    linear_combination (((q*p+(r+1) : ℕ) : ZMod (p^k))⁻¹) * k2
      - ((((A*p-1).choose (q*p+(r+1)) : ℕ) : ZMod (p^k)) - (-1)^r * (-1) * ((A-1).choose q : ℕ)) * a

lemma red2 (hp : p.Prime) (k M q s : ℕ) (hdiv : p^k ∣ M*p) (hs : s < p) :
    (((M*p + (q*p+s)).choose (q*p+s) : ℕ) : ZMod (p^k)) = ((M+q).choose q : ℕ) := by
  have h0 : ((M*p : ℕ) : ZMod (p^k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  induction s with
  | zero =>
    rw [add_zero, ← add_mul]
    apply V_cancel hp (q := q)
    have := congrArg (fun n : ℕ => (n : ZMod (p^k))) (choose_V hp.pos M q)
    push_cast at this
    rw [this]; congr 1
    unfold V; push_cast
    push_cast at h0
    simp [h0]
  | succ s ih =>
    have ih' := ih (by omega)
    have hnd : ¬ p ∣ q*p+(s+1) := by
      rw [Nat.dvd_add_right (dvd_mul_left p q)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hs
    have key := Nat.add_one_mul_choose_eq (M*p + (q*p+s)) (q*p+s)
    have k2 := congrArg (fun n : ℕ => (n : ZMod (p^k))) key
    simp only [Nat.cast_mul] at k2
    have c : ((M*p + (q*p+s) + 1 : ℕ) : ZMod (p^k)) = ((q*p+(s+1) : ℕ) : ZMod (p^k)) := by
      rw [show M*p+(q*p+s)+1 = M*p + (q*p+(s+1)) by ring, Nat.cast_add, h0, zero_add]
    rw [c, ih', show M*p+(q*p+s)+1 = M*p + (q*p+(s+1)) by ring,
      show q*p+s+1 = q*p+(s+1) by ring] at k2
    have a := inv_mul (e := k) hp hnd
    linear_combination (-(((q*p+(s+1) : ℕ) : ZMod (p^k))⁻¹)) * k2
      - ((((M*p+(q*p+(s+1))).choose (q*p+(s+1)) : ℕ) : ZMod (p^k)) - ((M+q).choose q : ℕ)) * a

lemma alt_choose {R : Type*} [CommRing R] (A q : ℕ) (hA : 0 < A) :
    (((A-1).choose q : ℕ) : R) = ∑ s ∈ range (q+1), (-1)^(q-s) * ((A.choose s : ℕ) : R) := by
  obtain ⟨B, rfl⟩ : ∃ B, A = B+1 := ⟨A-1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have : ∑ s ∈ range (q+1), (-1:R)^(q+1-s) * (((B+1).choose s : ℕ) : R)
        = - ∑ s ∈ range (q+1), (-1:R)^(q-s) * (((B+1).choose s : ℕ) : R) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun s hs => ?_)
      have := mem_range.mp hs
      rw [show q+1-s = (q-s)+1 by omega, pow_succ]; ring
    rw [this, ← ih, Nat.choose_succ_succ' B q]; push_cast; ring

lemma hockey (M q : ℕ) (hM : 0 < M) :
    (M+q).choose q = ∑ i ∈ range (q+1), (M+i-1).choose i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ← ih, show M+(q+1) = (M+q)+1 by ring, Nat.choose_succ_succ',
      show M+q+1-1 = M+q by omega]

lemma swap3 {R : Type*} [AddCommMonoid R] (M : ℕ) (F : ℕ → ℕ → ℕ → R) :
    ∑ q ∈ range M, ∑ s ∈ range (q+1), ∑ i ∈ range (M-q), F q s i
      = ∑ s ∈ range M, ∑ i ∈ range (M-s), ∑ q ∈ Ico s (M-i), F q s i := by
  rw [sum_comm' (t' := range M) (s' := fun s => Ico s M)]
  · refine sum_congr rfl (fun s _ => ?_)
    refine sum_comm' (fun q i => ?_)
    simp only [mem_Ico, mem_range]; omega
  · intro q s
    simp only [mem_Ico, mem_range]; omega

lemma unit_part (hp : p.Prime) (hodd : Odd p) (n j : ℕ) (hn : 0 < n) (M : ℕ) (hM : M = n * p^j) :
    ∑ q ∈ range M, ((((4*M-1).choose q : ℕ) : ZMod (p^(j+1))) * (((M+(M-1-q)).choose (M-1-q) : ℕ) : ZMod (p^(j+1))))
      * (∑ r ∈ Ico 1 p, (-1)^r * (((q*p+r : ℕ) : ZMod (p^(j+1)))⁻¹)^2) = 0 := by
  have hM0 : 0 < M := by rw [hM]; exact Nat.mul_pos hn (pow_pos hp.pos _)
  have hMd : p^j ∣ M := hM ▸ dvd_mul_left _ _
  set R := ZMod (p^(j+1))
  set S : ℕ → R := fun q => ∑ r ∈ Ico 1 p, (-1)^r * (((q*p+r : ℕ) : R)⁻¹)^2 with hS
  have expand : ∀ q ∈ range M, ((((4*M-1).choose q : ℕ) : R) * (((M+(M-1-q)).choose (M-1-q) : ℕ) : R)) * S q
      = ∑ s ∈ range (q+1), ∑ i ∈ range (M-q),
        (-1)^(q-s) * (((4*M).choose s : ℕ) : R) * (((M+i-1).choose i : ℕ) : R) * S q := by
    intro q hq
    have := mem_range.mp hq
    rw [alt_choose (4*M) q (by omega), hockey M (M-1-q) hM0, show M-1-q+1 = M-q by omega,
      Nat.cast_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl (fun s _ => ?_)
    rw [sum_mul]
  rw [sum_congr rfl expand, swap3]
  refine sum_eq_zero (fun s hs => sum_eq_zero (fun i hi => ?_))
  have hs' := mem_range.mp hs
  have hi' := mem_range.mp hi
  obtain ⟨u, hu, hus, hun⟩ := exw p s j
  obtain ⟨v, hv, hvi, hvn⟩ := exw p i j
  have hf : p^(j-u) ∣ (4*M).choose s := by
    by_cases h : u < j
    · refine val_lemma hp ?_ (hun h)
      have : s ≠ 0 := fun h0 => hun h (h0 ▸ dvd_zero _)
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero this
      have key := Nat.add_one_mul_choose_eq (4*M-1) s'
      rw [show 4*M-1+1 = 4*M by omega] at key
      rw [Nat.succ_eq_add_one, ← key]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hMd 4) _
    · rw [show j - u = 0 by omega]; simp
  have he : p^(j-v) ∣ (M+i-1).choose i := by
    by_cases h : v < j
    · refine val_lemma hp (i := M+i) ?_ ?_
      · have := absorb (M+i) i (by omega)
        rw [this, Nat.add_sub_cancel]
        exact Dvd.dvd.mul_left hMd _
      · intro hc
        exact hvn h ((Nat.dvd_add_right ((pow_dvd_pow p h).trans hMd)).mp hc)
    · rw [show j - v = 0 by omega]; simp
  set m := min u v with hm
  have hms : p^m ∣ s := (pow_dvd_pow _ (min_le_left _ _)).trans hus
  have hmi : p^m ∣ i := (pow_dvd_pow _ (min_le_right _ _)).trans hvi
  have hmM : p^m ∣ M := (pow_dvd_pow _ (le_trans (min_le_left _ _) hu)).trans hMd
  set L := M - i - s with hL
  have hmL : p^m ∣ L := Nat.dvd_sub (Nat.dvd_sub hmM hmi) hms
  set G : R := ∑ q ∈ Ico s (M-i), (-1)^(q-s) * S q with hG
  have hdv : p^(m+1) ∣ p^(j+1) := pow_dvd_pow _ (by omega)
  have hG0 : ZMod.castHom hdv (ZMod (p^(m+1))) G = 0 := by
    have hLp : p^(m+1) ∣ L*p := by rw [pow_succ]; exact mul_dvd_mul hmL dvd_rfl
    rw [← alt_sum hp hodd m (L*p) hLp, sblock hp.pos, hG, sum_Ico_eq_sum_range, map_sum,
      show M-i-s = L from rfl]
    refine sum_congr rfl (fun t _ => ?_)
    rw [map_mul, map_pow, map_neg, map_one, Nat.add_sub_cancel_left]
    simp only [hS]
    rw [map_sum, mul_sum]
    refine sum_congr rfl (fun r hr => ?_)
    have hr' := mem_Ico.mp hr
    have hnr : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt (by omega) hr'.2
    have hn1 : ¬ p ∣ (s+t)*p+r := by rwa [Nat.dvd_add_right (dvd_mul_left p _)]
    rw [map_mul, map_pow, map_pow, map_neg, map_one, map_inv' hp hdv hn1]
    have c : (((s+t)*p+r : ℕ) : ZMod (p^(m+1))) = ((t*p+r : ℕ) : ZMod (p^(m+1))) := by
      have : (((s*p : ℕ)) : ZMod (p^(m+1))) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, pow_succ]; exact mul_dvd_mul hms dvd_rfl
      rw [show (s+t)*p+r = s*p + (t*p+r) by ring, Nat.cast_add, this, zero_add]
    rw [c, pow_add (-1 : ZMod (p^(m+1))) (t*p), mul_comm t p, pow_mul, hodd.neg_one_pow]
    ring
  obtain ⟨z, hz⟩ := lift_dvd hp.pos hdv G hG0
  have : ∑ q ∈ Ico s (M-i), (-1)^(q-s) * (((4*M).choose s : ℕ) : R) * (((M+i-1).choose i : ℕ) : R) * S q
      = (((4*M).choose s : ℕ) : R) * (((M+i-1).choose i : ℕ) : R) * G := by
    rw [hG, mul_sum]; exact sum_congr rfl (fun q _ => by ring)
  rw [this, hz]
  obtain ⟨f, hf⟩ := hf
  obtain ⟨e, he⟩ := he
  rw [hf, he]
  change (((p^(j-u) * f : ℕ)) : ZMod (p^(j+1))) * (((p^(j-v) * e : ℕ)) : ZMod (p^(j+1)))
    * ((p:ZMod (p^(j+1)))^(m+1) * z) = 0
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have : (p:ZMod (p^(j+1)))^(j-u) * f * ((p:ZMod (p^(j+1)))^(j-v) * e) * ((p:ZMod (p^(j+1)))^(m+1) * z)
      = (p:ZMod (p^(j+1)))^((j-u)+(j-v)+(m+1)) * (f*e*z) := by ring
  refine this.trans ?_
  rw [pzero (show j+1 ≤ (j-u)+(j-v)+(m+1) by omega), zero_mul]

end Sol

open Sol in
theorem solution : type_of% @_root_.OeisA370100.a_mul_prime_pow := by
  intro p n k hp hp5 hn hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  set M := n * p^j with hM
  have hN : n * p^(j+1) = M * p := by rw [hM, pow_succ]; ring
  rw [hN]
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).mp ?_
  have hM0 : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hMd : p^j ∣ M := dvd_mul_left _ _
  set E := 3*(j+1) with hE
  set T : ℕ → ℕ → ℕ := fun N i => (4*N).choose i * (2*N-i-1).choose (N-i) with hT
  have ha : ∀ N, OeisA370100.a N = ∑ i ∈ range (N+1), T N i := fun N => rfl
  rw [ha, ha, ← sum_filter_add_sum_filter_not (range (M*p+1)) (fun i => p ∣ i), Nat.cast_add]
  have mult : ∑ i ∈ (range (M*p+1)).filter (fun i => p ∣ i), T (M*p) i
      = ∑ i ∈ range (M+1), T (M*p) (i*p) := by
    have : (range (M*p+1)).filter (fun i => p ∣ i) = (range (M+1)).image (fun i => i*p) := by
      ext x
      simp only [mem_filter, mem_range, mem_image, Nat.lt_succ_iff]
      constructor
      · rintro ⟨h, ⟨y, rfl⟩⟩
        refine ⟨y, ?_, by ring⟩
        rw [mul_comm M] at h
        exact Nat.le_of_mul_le_mul_left h hp.pos
      · rintro ⟨y, h, rfl⟩
        exact ⟨Nat.mul_le_mul_right _ h, dvd_mul_left _ _⟩
    rw [this, sum_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have part1 : ∀ i ∈ range (M+1), (T (M*p) (i*p) : ZMod (p^E)) = T M i := by
    intro i hi
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
    obtain ⟨w, hw, hwi, hwn⟩ := exw p i j
    have hwM : p^w ∣ M := (pow_dvd_pow _ hw).trans hMd
    set b := M - i with hb
    set A := 2*M - i with hA
    have hA0 : 0 < A := by omega
    set X := (4*(M*p)).choose (i*p) with hX
    set Y := (2*(M*p) - i*p - 1).choose (M*p - i*p) with hY
    set X0 := (4*M).choose i with hX0
    set Y0 := (2*M-i-1).choose (M-i) with hY0
    have hXV : X * V p 0 i = X0 * V p (4*M-i) i := by
      have := choose_V hp.pos (4*M-i) i
      rwa [Nat.sub_add_cancel (by omega), mul_assoc 4 M p] at this
    have hMb : M + b = A := by omega
    have hZ := choose_V hp.pos M b
    rw [hMb] at hZ
    have e1 : 2*(M*p) - i*p = A*p := by rw [hA, Nat.sub_mul, Nat.mul_assoc 2 M p]
    have e2 : M*p - i*p = b*p := by rw [hb, Nat.sub_mul]
    have hY' : Y = (A*p-1).choose (b*p) := by rw [hY, e1, e2]
    have h1 := absorb (A*p) (b*p) (Nat.mul_pos hA0 hp.pos)
    rw [← Nat.sub_mul, show A - b = M by omega, ← hY'] at h1
    have h1' : Y * A = (A*p).choose (b*p) * M := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      rw [mul_assoc, h1]; ring
    have h2 : Y0 * A = A.choose b * M := by
      have := absorb A b hA0
      rwa [show A - b = M by omega] at this
    have hYV : Y * V p 0 b = Y0 * V p M b := by
      apply Nat.eq_of_mul_eq_mul_right hA0
      calc Y * V p 0 b * A = (Y * A) * V p 0 b := by ring
        _ = ((A*p).choose (b*p) * V p 0 b) * M := by rw [h1']; ring
        _ = (A.choose b * M) * V p M b := by rw [hZ]; ring
        _ = _ := by rw [← h2]; ring
    have hf : p^(j-w) ∣ X0 := by
      by_cases h : w < j
      · refine val_lemma hp ?_ (hwn h)
        have : i ≠ 0 := fun h0 => hwn h (h0 ▸ dvd_zero _)
        obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero this
        have key := Nat.add_one_mul_choose_eq (4*M-1) s'
        rw [show 4*M-1+1 = 4*M by omega] at key
        rw [hX0, Nat.succ_eq_add_one, ← key]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hMd 4) _
      · rw [show j - w = 0 by omega]; simp
    have hg : p^(j-w) ∣ Y0 := by
      by_cases h : w < j
      · refine val_lemma hp (i := A) ?_ ?_
        · rw [h2]; exact Dvd.dvd.mul_left hMd _
        · intro hc
          have h2M : p^(w+1) ∣ 2*M := Dvd.dvd.mul_left ((pow_dvd_pow p h).trans hMd) 2
          have := Nat.dvd_sub h2M hc
          rw [show 2*M - A = i by omega] at this
          exact hwn h this
      · rw [show j - w = 0 by omega]; simp
    have J1 := jac hp hp5 (4*M-i) i j w w
      (by rw [Nat.sub_add_cancel (by omega)]; exact Dvd.dvd.mul_left hMd 4) hwi
      (Nat.dvd_sub (Dvd.dvd.mul_left hwM 4) hwi) (by omega)
    have J2 := jac hp hp5 M b w w j
      (by rw [hMb]; exact Nat.dvd_sub (Dvd.dvd.mul_left hwM 2) hwi)
      (Nat.dvd_sub hwM hwi) hMd (by omega)
    have kill : ∀ (F x y : ℕ), p^(j-w+(j-w)) ∣ F → (x : ZMod (p^(3+j+w+w))) = y →
        (F : ZMod (p^E)) * x = F * y := by
      intro F x y hF hxy
      have h3 : (p:ℤ)^(3+j+w+w) ∣ (y:ℤ) - x := by
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hxy
        exact_mod_cast Nat.modEq_iff_dvd.mp this
      have h4 : F * x ≡ F * y [MOD p^E] := by
        rw [Nat.modEq_iff_dvd]; push_cast
        rw [← mul_sub]
        have hF' : (p:ℤ)^(j-w+(j-w)) ∣ (F:ℤ) := by exact_mod_cast hF
        refine (pow_dvd_pow (p:ℤ) (show E ≤ (j-w+(j-w)) + (3+j+w+w) by omega)).trans ?_
        rw [pow_add]; exact mul_dvd_mul hF' h3
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h4
      exact_mod_cast this
    have hF : p^(j-w+(j-w)) ∣ X0 * Y0 := by rw [pow_add]; exact mul_dvd_mul hf hg
    have K1 := kill (X0*Y0) _ _ hF J1
    have J2' : (V p M b : ZMod (p^(3+j+w+w))) = V p 0 b := by
      have e : 3+w+w+j = 3+j+w+w := by omega
      rw [e] at J2; exact J2
    have K2 := kill (X0*Y0) _ _ hF J2'
    have prodeq : (X*Y) * (V p 0 i * V p 0 b) = (X0*Y0) * (V p (4*M-i) i * V p M b) := by
      calc _ = (X * V p 0 i) * (Y * V p 0 b) := by ring
        _ = _ := by rw [hXV, hYV]; ring
    have c := congrArg (fun n : ℕ => (n : ZMod (p^E))) prodeq
    simp only [Nat.cast_mul] at c K1 K2
    have fin : ((X:ZMod (p^E))*Y) * ((V p 0 i : ZMod (p^E)) * V p 0 b)
        = ((X0:ZMod (p^E))*Y0) * ((V p 0 i : ZMod (p^E)) * V p 0 b) := by
      linear_combination c + (V p M b : ZMod (p^E)) * K1 + (V p 0 i : ZMod (p^E)) * K2
    have := V_cancel hp (q := b) (e := E) (x := (X:ZMod (p^E))*Y * V p 0 i)
      (y := (X0:ZMod (p^E))*Y0 * V p 0 i) (by linear_combination fin)
    have := V_cancel hp this
    show ((X * Y : ℕ) : ZMod (p^E)) = ((X0 * Y0 : ℕ) : ZMod (p^E))
    push_cast; exact this
  have part2 : ((∑ i ∈ (range (M*p+1)).filter (fun i => ¬ p ∣ i), T (M*p) i : ℕ) : ZMod (p^E)) = 0 := by
    have e0 : (range (M*p+1)).filter (fun i => ¬ p ∣ i) = U p (M*p) := by
      unfold U
      rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_left p M))]
    rw [e0, Nat.cast_sum]
    set N := M*p with hNN
    have hNd : p^(j+1) ∣ N := by rw [hNN, pow_succ]; exact mul_dvd_mul hMd dvd_rfl
    set F : ℕ → ZMod (p^E) := fun i => (((4*N-1).choose (i-1) : ℕ) : ZMod (p^E))
      * (((2*N-i).choose (N-i) : ℕ) : ZMod (p^E))
      * ((i : ZMod (p^E))⁻¹ * ((2*N-i : ℕ) : ZMod (p^E))⁻¹) with hF
    have facts : ∀ i ∈ U p N, 0 < i ∧ i < N ∧ ¬ p ∣ i ∧ ¬ p ∣ 2*N-i := by
      intro i hi
      simp only [U, mem_filter, mem_range] at hi
      have i0 : 0 < i := Nat.pos_of_ne_zero (fun h => hi.2 (h ▸ dvd_zero p))
      refine ⟨i0, hi.1, hi.2, fun h => hi.2 ?_⟩
      have := Nat.dvd_sub (Dvd.dvd.mul_left (dvd_mul_left p M) 2 : p ∣ 2*N) h
      rwa [Nat.sub_sub_self (by omega)] at this
    have term : ∀ i ∈ U p N, (T N i : ZMod (p^E)) = (4 * (N:ZMod (p^E))^2) * F i := by
      intro i hi
      obtain ⟨i0, iN, hi1, hi2⟩ := facts i hi
      have k1 : (4*N).choose i * i = 4*N * (4*N-1).choose (i-1) := by
        have key := Nat.add_one_mul_choose_eq (4*N-1) (i-1)
        rw [show 4*N-1+1 = 4*N by omega, show i-1+1 = i by omega] at key
        exact key.symm
      have k2 : (2*N-i-1).choose (N-i) * (2*N-i) = (2*N-i).choose (N-i) * N := by
        have := absorb (2*N-i) (N-i) (by omega)
        rwa [show 2*N-i-(N-i) = N by omega] at this
      have k3 : T N i * (i * (2*N-i)) = 4*N^2 * ((4*N-1).choose (i-1) * (2*N-i).choose (N-i)) := by
        calc T N i * (i * (2*N-i)) = ((4*N).choose i * i) * ((2*N-i-1).choose (N-i) * (2*N-i)) := by
              simp only [hT]; ring
          _ = _ := by rw [k1, k2]; ring
      have c := congrArg (fun n : ℕ => (n : ZMod (p^E))) k3
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c
      have a1 := inv_mul (e := E) hp hi1
      have a2 := inv_mul (e := E) hp hi2
      simp only [hF]
      linear_combination ((i : ZMod (p^E))⁻¹ * ((2*N-i : ℕ) : ZMod (p^E))⁻¹) * c
        - (T N i : ZMod (p^E)) * (((2*N-i : ℕ) : ZMod (p^E)) * ((2*N-i : ℕ) : ZMod (p^E))⁻¹) * a1
        - (T N i : ZMod (p^E)) * a2
    rw [sum_congr rfl term, ← mul_sum]
    have hdv : p^(j+1) ∣ p^E := pow_dvd_pow _ (by omega)
    have hF0 : ZMod.castHom hdv (ZMod (p^(j+1))) (∑ i ∈ U p N, F i) = 0 := by
      rw [map_sum, hNN, sblock hp.pos]
      rw [← unit_part hp hodd n j hn M hM]
      refine sum_congr rfl (fun q hq => ?_)
      have hq' := mem_range.mp hq
      rw [mul_sum]
      refine sum_congr rfl (fun r hr => ?_)
      have hr' := mem_Ico.mp hr
      have hqp : (q+1)*p ≤ M*p := Nat.mul_le_mul_right _ hq'
      rw [add_mul, one_mul] at hqp
      have hmem : q*p+r ∈ U p N := by
        simp only [U, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        rw [Nat.dvd_add_right (dvd_mul_left p q)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hr'.2
      obtain ⟨i0, iN, hi1, hi2⟩ := facts _ hmem
      simp only [hF]
      rw [map_mul, map_mul, map_mul, map_natCast, map_natCast, map_inv' hp hdv hi1,
        map_inv' hp hdv hi2]
      have R1 := red1 hp hodd (j+1) (4*M) q (r-1) (by omega) (by omega)
        (by rw [mul_assoc]; exact Dvd.dvd.mul_left hNd 4) (by omega)
      have eN : 4*M*p = 4*N := by rw [hNN, mul_assoc]
      rw [eN, show q*p+(r-1) = q*p+r-1 by omega] at R1
      set q' := M-1-q with hq''
      have hq'p : q'*p + q*p + p = M*p := by
        have : q' + q + 1 = M := by omega
        rw [← this]; ring
      have R2 := red2 hp (j+1) M q' (p-r) hNd (by omega)
      rw [← hNN, show q'*p+(p-r) = N-(q*p+r) by omega,
        show N + (N-(q*p+r)) = 2*N-(q*p+r) by omega] at R2
      rw [R1, R2]
      have c : ((2*N-(q*p+r) : ℕ) : ZMod (p^(j+1))) = -((q*p+r : ℕ) : ZMod (p^(j+1))) := by
        have h2N : ((2*N : ℕ) : ZMod (p^(j+1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Dvd.dvd.mul_left hNd 2)
        rw [Nat.cast_sub (by omega), h2N, zero_sub]
      have a1 := inv_mul (e := j+1) hp hi2
      have a2 := inv_mul (e := j+1) hp hi1
      have inv2 : ((2*N-(q*p+r) : ℕ) : ZMod (p^(j+1)))⁻¹ = -((q*p+r : ℕ) : ZMod (p^(j+1)))⁻¹ := by
        rw [c] at a1 ⊢
        linear_combination (-(((q*p+r : ℕ) : ZMod (p^(j+1)))⁻¹)) * a1
          - (-((q*p+r : ℕ) : ZMod (p^(j+1))))⁻¹ * a2
      rw [inv2]
      have sg : (-1 : ZMod (p^(j+1)))^r = -(-1)^(r-1) := by
        conv_lhs => rw [show r = (r-1)+1 by omega]
        rw [pow_succ]; ring
      rw [sg]; ring
    obtain ⟨z, hz⟩ := lift_dvd hp.pos hdv _ hF0
    rw [hz]
    obtain ⟨m, hm⟩ := hNd
    rw [hm]
    have : 4 * (((p^(j+1) * m : ℕ)) : ZMod (p^E))^2 * ((p:ZMod (p^E))^(j+1) * z)
        = (p:ZMod (p^E))^((j+1)+(j+1)+(j+1)) * (4 * m^2 * z) := by
      push_cast; ring
    rw [this, pzero (by omega), zero_mul]
  rw [part2, add_zero, mult, Nat.cast_sum, Nat.cast_sum]
  exact sum_congr rfl part1
