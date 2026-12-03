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

public import Blackdrome.Statements.OEIS_A364172_1
import Blackdrome.Statements.OEIS_A364172_1

open Finset OeisA364172

namespace Sol

lemma prod_one {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (y : ι → R) (N α β : R)
    (hN : N ^ 3 = 0) (h1 : N * ∑ i ∈ s, y i = 0) (h2 : N ^ 2 * ∑ i ∈ s, y i ^ 2 = 0)
    (u : IsUnit (2 : R)) :
    ∏ i ∈ s, (1 + α * (N * y i) + β * (N * y i) ^ 2) = 1 := by
  have key : ∀ t : Finset ι, 2 * ∏ i ∈ t, (1 + α * (N * y i) + β * (N * y i) ^ 2)
      = 2 + 2 * α * (N * ∑ i ∈ t, y i) + 2 * β * (N ^ 2 * ∑ i ∈ t, y i ^ 2)
        + α ^ 2 * ((N * ∑ i ∈ t, y i) ^ 2 - N ^ 2 * ∑ i ∈ t, y i ^ 2) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [prod_insert ha, sum_insert ha, sum_insert ha, mul_left_comm, ih]
      set S := ∑ i ∈ t, y i
      set T := ∑ i ∈ t, y i ^ 2
      set z := y a
      linear_combination (2 * α * β * S * z ^ 2 + 2 * α * β * T * z + α ^ 3 * z * (S ^ 2 - T)
        + N * (2 * β ^ 2 * T * z ^ 2 + α ^ 2 * β * z ^ 2 * (S ^ 2 - T))) * hN
  have := key s
  rw [h1, h2] at this
  apply u.mul_left_cancel
  rw [this]; ring

def S (p N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun i => ¬ p ∣ i)

lemma coprime_of {p i k : ℕ} (hp : p.Prime) (h : ¬ p ∣ i) : Nat.Coprime i (p ^ k) :=
  Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 h).symm)

lemma coprime_small {p c k : ℕ} (hp : p.Prime) (hc : 0 < c) (h : c < p) : Nat.Coprime c (p ^ k) :=
  coprime_of hp (Nat.not_dvd_of_pos_of_lt hc h)

lemma split_S (p a b : ℕ) (h : p ∣ a) :
    S p (a + b) = S p a ∪ (S p b).image (fun i => a + i) := by
  ext x
  simp only [S, mem_union, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hx : x ≤ a
    · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
    · refine Or.inr ⟨x - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro hd
      apply h3
      have := dvd_add h hd
      rwa [Nat.add_sub_cancel' (by omega)] at this
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
    · exact ⟨⟨h1, by omega⟩, h3⟩
    · exact ⟨⟨by omega, by omega⟩, fun hd => h3 ((Nat.dvd_add_right h).1 hd)⟩

lemma split_disj (p a b : ℕ) : Disjoint (S p a) ((S p b).image (fun i => a + i)) := by
  rw [disjoint_left]
  intro x hx hy
  simp only [S, mem_filter, mem_Icc, mem_image] at hx hy
  obtain ⟨i, hi, rfl⟩ := hy
  omega

lemma sum_sq (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) :
    ∑ i ∈ S p (n * p ^ r), ((i : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set m := p ^ r with hm
  have hpm : p ∣ m := dvd_pow_self p hr.ne'

  have block : ∑ i ∈ S p m, ((i : ZMod m)⁻¹) ^ 2 = 0 := by
    have e : ∑ i ∈ S p m, ((i : ZMod m)⁻¹) ^ 2 = ∑ u : (ZMod m)ˣ, ((u : ZMod m)⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun i hi => ZMod.unitOfCoprime i
        (coprime_of hp (mem_filter.1 hi).2)) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro i hi j hj h
        have h' : (i : ZMod m) = (j : ZMod m) := by
          have := congrArg Units.val h
          simpa using this
        rw [ZMod.natCast_eq_natCast_iff] at h'
        simp only [S, mem_filter, mem_Icc] at hi hj
        have lt : ∀ k, 1 ≤ k → k ≤ m → ¬ p ∣ k → k < m := fun k _ h2 h3 =>
          lt_of_le_of_ne h2 (fun e => h3 (e ▸ hpm))
        exact Nat.ModEq.eq_of_lt_of_lt h' (lt i hi.1.1 hi.1.2 hi.2) (lt j hj.1.1 hj.1.2 hj.2)
      · intro u _
        have hc := ZMod.val_coe_unit_coprime u
        have hnd : ¬ p ∣ (u : ZMod m).val := by
          intro h
          have := Nat.dvd_gcd h hpm
          rw [hc] at this
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
        refine ⟨(u : ZMod m).val, ?_, ?_⟩
        · simp only [S, mem_filter, mem_Icc]
          refine ⟨⟨?_, (ZMod.val_lt _).le⟩, hnd⟩
          rcases Nat.eq_zero_or_pos (u : ZMod m).val with h | h
          · exact absurd (h ▸ dvd_zero p) hnd
          · exact h
        · apply Units.ext
          simp
      · intro i hi
        simp
    rw [e]
    have h2 : Nat.Coprime 2 m := coprime_small hp (by norm_num) (by omega)
    have h3 : Nat.Coprime 3 m := coprime_small hp (by norm_num) (by omega)
    set c := ZMod.unitOfCoprime 2 h2 with hc
    set T := ∑ u : (ZMod m)ˣ, ((u : ZMod m)⁻¹) ^ 2 with hT
    have inv : ∀ u : (ZMod m)ˣ, (u : ZMod m)⁻¹ = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) :=
      fun u => ZMod.inv_coe_unit u
    have s1 : T = ∑ u : (ZMod m)ˣ, (u : ZMod m) ^ 2 := by
      rw [hT]
      simp_rw [inv]
      exact Equiv.sum_comp (Equiv.inv (ZMod m)ˣ) (fun u => (u : ZMod m) ^ 2)
    have s2 : (c : ZMod m) ^ 2 * T = T := by
      rw [s1, mul_sum]
      have := Equiv.sum_comp (Equiv.mulLeft c) (fun u : (ZMod m)ˣ => (u : ZMod m) ^ 2)
      simpa [mul_pow] using this
    have hc2 : (c : ZMod m) = 2 := by simp [hc]
    rw [hc2] at s2
    have s3 : ((3 : ℕ) : ZMod m) * T = 0 := by push_cast; linear_combination s2
    have u3 : IsUnit ((3 : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).2 h3
    exact (u3.mul_right_eq_zero).1 s3
  have all : ∀ k, ∑ i ∈ S p (k * m), ((i : ZMod m)⁻¹) ^ 2 = 0 := by
    intro k
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have split : S p ((k+1) * m) = S p (k*m) ∪ (S p m).image (fun i => k*m + i) := by
        rw [add_one_mul]; exact split_S p _ _ (Dvd.dvd.mul_left hpm k)
      have disj := split_disj p (k*m) m
      rw [split, sum_union disj, ih, zero_add, sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
      rw [← block]
      refine sum_congr rfl (fun i _ => ?_)
      simp
  exact all n

lemma main_zmod (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) :
    let N := n * p ^ r
    (∏ i ∈ S p N, ((3 * (i + 3*N) * (i+4*N) * (i+5*N) : ℕ) : ZMod (p ^ (3*r))))
      = ∏ i ∈ S p N, ((i * (i+N) * (3*i+N) : ℕ) : ZMod (p ^ (3*r)))
    ∧ IsUnit (∏ i ∈ S p N, ((i * (i+N) * (3*i+N) : ℕ) : ZMod (p ^ (3*r)))) := by
  intro N
  set M := p ^ (3*r) with hM
  have : NeZero M := ⟨pow_ne_zero _ hp.ne_zero⟩
  set x : ℕ → ZMod M := fun i => (i : ZMod M)⁻¹ with hx
  set Nz : ZMod M := (N : ZMod M) with hNz
  have hinv : ∀ i ∈ S p N, (i : ZMod M) * x i = 1 := fun i hi =>
    ZMod.coe_mul_inv_eq_one i (coprime_of hp (mem_filter.1 hi).2)
  have hpow : ((p : ZMod M)) ^ (3*r) = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hN3 : Nz ^ 3 = 0 := by
    have : Nz ^ 3 = (n : ZMod M)^3 * (p : ZMod M) ^ (3*r) := by
      simp only [hNz, N]; push_cast; ring
    rw [this, hpow, mul_zero]
  have u2 : IsUnit (2 : ZMod M) := by
    have := (ZMod.isUnit_iff_coprime 2 M).2 (coprime_small hp (by norm_num) (by omega))
    simpa using this
  have u3 : IsUnit (3 : ZMod M) := by
    have := (ZMod.isUnit_iff_coprime 3 M).2 (coprime_small hp (by norm_num) (by omega))
    simpa using this

  have hsq : Nz ^ 2 * ∑ i ∈ S p N, x i ^ 2 = 0 := by
    have hd : p ^ r ∣ M := pow_dvd_pow p (by omega)
    set f := ZMod.castHom hd (ZMod (p^r))
    have hf : f (∑ i ∈ S p N, x i ^ 2) = 0 := by
      rw [map_sum, ← sum_sq p n r hp hp5 hr]
      refine sum_congr rfl (fun i hi => ?_)
      rw [map_pow]
      congr 1
      have h1 : (i : ZMod (p^r)) * f (x i) = 1 := by
        have := congrArg f (hinv i hi)
        simpa using this
      have h2 : (i : ZMod (p^r)) * (i : ZMod (p^r))⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one i (coprime_of hp (mem_filter.1 hi).2)
      linear_combination (i : ZMod (p^r))⁻¹ * h1 - f (x i) * h2
    set s := ∑ i ∈ S p N, x i ^ 2
    have hs : ((s.val : ℕ) : ZMod (p^r)) = 0 := by
      have : f ((s.val : ℕ) : ZMod M) = 0 := by rw [ZMod.natCast_zmod_val]; exact hf
      rwa [map_natCast] at this
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hs
    have : s = (p : ZMod M)^r * t := by
      rw [← ZMod.natCast_zmod_val s, ht]; push_cast; ring
    rw [this]
    have : Nz ^ 2 * ((p:ZMod M)^r * t) = (n : ZMod M)^2 * t * (p : ZMod M) ^ (3*r) := by
      simp only [hNz, N]; push_cast; ring
    rw [this, hpow, mul_zero]

  have hrefl : ∀ i ∈ S p N, N - i ∈ S p N := by
    intro i hi
    simp only [S, mem_filter, mem_Icc] at hi ⊢
    have hpN : p ∣ N := Dvd.dvd.mul_left (dvd_pow_self p hr.ne') n
    have : i ≠ N := fun e => hi.2 (e ▸ hpN)
    refine ⟨⟨by omega, by omega⟩, fun h => hi.2 ?_⟩
    have := Nat.dvd_sub hpN h
    rwa [Nat.sub_sub_self hi.1.2] at this
  have hsum : ∑ i ∈ S p N, x (N - i) = ∑ i ∈ S p N, x i := by
    refine sum_bij' (fun i _ => N - i) (fun i _ => N - i) hrefl hrefl ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro i hi
      have := (mem_Icc.1 (mem_filter.1 hi).1).2
      omega
  have hpair : ∀ i ∈ S p N, x i + x (N - i) = Nz * (x i * x (N-i)) := by
    intro i hi
    have a1 := hinv i hi
    have a2 := hinv _ (hrefl i hi)
    have hle := (mem_Icc.1 (mem_filter.1 hi).1).2
    rw [Nat.cast_sub hle] at a2
    linear_combination (-(x i)) * a2 - x (N-i) * a1
  have h1 : Nz * ∑ i ∈ S p N, x i = 0 := by
    have e1 : 2 * ∑ i ∈ S p N, x i = Nz * ∑ i ∈ S p N, x i * x (N-i) := by
      rw [two_mul]
      nth_rewrite 2 [← hsum]
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl hpair
    have e2 : ∑ i ∈ S p N, x i * x (N-i) + ∑ i ∈ S p N, x i ^ 2
        = Nz * ∑ i ∈ S p N, x i ^ 2 * x (N-i) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl (fun i hi => ?_)
      linear_combination x i * hpair i hi
    apply u2.mul_left_cancel
    rw [mul_zero]
    linear_combination Nz * e1 + Nz^2 * e2 - hsq + (∑ i ∈ S p N, x i ^ 2 * x (N-i)) * hN3
  obtain ⟨t, ht⟩ := u3.exists_right_inv
  have P1 := prod_one (S p N) x Nz 12 47 hN3 h1 hsq u2
  have P2 := prod_one (S p N) x Nz (4*t) t hN3 h1 hsq u2
  have eA : ∀ i ∈ S p N, ((3 * (i + 3*N) * (i+4*N) * (i+5*N) : ℕ) : ZMod M)
      = (3 * (i:ZMod M)^3) * (1 + 12 * (Nz * x i) + 47 * (Nz * x i)^2) := by
    intro i hi
    have a1 := hinv i hi
    have l : ∀ c : ZMod M, (i : ZMod M) + c * Nz = (i:ZMod M) * (1 + c * (Nz * x i)) := by
      intro c; linear_combination (-(c * Nz)) * a1
    push_cast
    rw [← hNz, l 3, l 4, l 5]
    linear_combination (180 * (i:ZMod M)^3 * x i ^ 3) * hN3
  have eB : ∀ i ∈ S p N, ((i * (i+N) * (3*i+N) : ℕ) : ZMod M)
      = (3 * (i:ZMod M)^3) * (1 + (4*t) * (Nz * x i) + t * (Nz * x i)^2) := by
    intro i hi
    have a1 := hinv i hi
    have l1 : (i : ZMod M) + Nz = (i:ZMod M) * (1 + Nz * x i) := by
      linear_combination (-Nz) * a1
    have l2 : 3 * (i : ZMod M) + Nz = (i:ZMod M) * (3 + Nz * x i) := by
      linear_combination (-Nz) * a1
    push_cast
    rw [← hNz, l1, l2]
    linear_combination (-((i:ZMod M)^3 * (4 * (Nz * x i) + (Nz * x i)^2))) * ht
  have PA : (∏ i ∈ S p N, ((3 * (i + 3*N) * (i+4*N) * (i+5*N) : ℕ) : ZMod M))
      = ∏ i ∈ S p N, (3 * (i:ZMod M)^3) := by
    rw [prod_congr rfl eA, prod_mul_distrib, P1, mul_one]
  have PB : (∏ i ∈ S p N, ((i * (i+N) * (3*i+N) : ℕ) : ZMod M))
      = ∏ i ∈ S p N, (3 * (i:ZMod M)^3) := by
    rw [prod_congr rfl eB, prod_mul_distrib, P2, mul_one]
  refine ⟨by rw [PA, PB], ?_⟩
  rw [PB, IsUnit.prod_iff]
  intro i hi
  exact u3.mul ((IsUnit.of_mul_eq_one _ (hinv i hi)).pow 3)

def Pr (N : ℕ) : ℕ := ∏ j ∈ Icc 1 N, (N + 3 * j)
def D (N : ℕ) : ℕ := (3*N).factorial * (2*N).factorial * Pr N
def E (N : ℕ) : ℕ := 3^N * (6*N).factorial

lemma landauA (N q : ℕ) (hq : 0 < q) (h3 : Nat.Coprime q 3) :
    (3*N)/q + (2*N)/q + ((Icc 1 N).filter (fun i => q ∣ N + 3*i)).card ≤ (6*N)/q := by
  set M := N / q with hM
  set t := N % q with ht
  have hN : N = q * M + t := (Nat.div_add_mod N q).symm
  have htq : t < q := Nat.mod_lt _ hq
  have hc : ((Icc 1 N).filter (fun i => q ∣ N + 3*i)).card ≤ M + (if q ≤ 4*t then 1 else 0) := by
    rw [← card_range (M + (if q ≤ 4*t then 1 else 0))]
    refine card_le_card_of_injOn (fun i => (i-1)/q) ?_ ?_
    · intro i hi
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hi
      obtain ⟨⟨h1, h2⟩, h3⟩ := hi
      simp only [coe_range, Set.mem_Iio]
      have le : (i-1)/q ≤ M := Nat.div_le_div_right (by omega)
      rcases lt_or_eq_of_le le with h | h
      · omega
      · have hge : q * M ≤ i - 1 := by rw [← h]; exact Nat.mul_div_le _ _
        have hd : q ∣ t + 3 * (i - q*M) := by
          have e : N + 3*i = (t + 3 * (i - q*M)) + q * (4*M) := by
            have : q * (4*M) = 4 * (q*M) := by ring
            omega
          rw [e] at h3
          exact (Nat.dvd_add_left (dvd_mul_right q _)).1 h3
        have := Nat.le_of_dvd (by omega) hd
        have : q ≤ 4*t := by omega
        rw [if_pos this]; omega
    · intro i hi j hj hij
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hi hj
      have m1 : N + 3*i ≡ N + 3*j [MOD q] :=
        (Nat.modEq_zero_iff_dvd.2 hi.2).trans (Nat.modEq_zero_iff_dvd.2 hj.2).symm
      have m2 : i ≡ j [MOD q] :=
        Nat.ModEq.cancel_left_of_coprime h3 (Nat.ModEq.add_left_cancel' N m1)
      have m3 : i - 1 ≡ j - 1 [MOD q] := by
        refine Nat.ModEq.add_right_cancel' 1 ?_
        rwa [Nat.sub_add_cancel hi.1.1, Nat.sub_add_cancel hj.1.1]
      have e1 := Nat.div_add_mod (i-1) q
      have e2 := Nat.div_add_mod (j-1) q
      simp only at hij
      unfold Nat.ModEq at m3
      rw [hij, m3] at e1
      omega
  have red : ∀ k, (k*N)/q = k*M + (k*t)/q := by
    intro k
    have : k*N = k*t + q*(k*M) := by rw [hN]; ring
    rw [this, Nat.add_mul_div_left _ _ hq, add_comm]
  have core : (3*t)/q + (2*t)/q + (if q ≤ 4*t then 1 else 0) ≤ (6*t)/q := by
    have a3 : (3*t)/q < 3 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    have b2 : (2*t)/q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    have c2 : 2 * ((3*t)/q) ≤ (6*t)/q := by
      rw [Nat.le_div_iff_mul_le hq]
      have := Nat.div_mul_le_self (3*t) q
      rw [mul_assoc]; omega
    have c3 : 3 * ((2*t)/q) ≤ (6*t)/q := by
      rw [Nat.le_div_iff_mul_le hq]
      have := Nat.div_mul_le_self (2*t) q
      rw [mul_assoc]; omega
    have c1 : q ≤ 4*t → 1 ≤ (6*t)/q := fun h => (Nat.le_div_iff_mul_le hq).2 (by omega)
    have a1 : 1 ≤ (2*t)/q → 1 ≤ (3*t)/q := fun h => by
      refine le_trans h (Nat.div_le_div_right (by omega))
    split_ifs with h
    · have := c1 h; omega
    · omega
  rw [red 3, red 2, red 6]
  omega

lemma landauB (M q : ℕ) (hq : 0 < q) :
    (9*M)/q + (6*M)/q + (4*M)/q ≤ (18*M)/q + M/q := by
  set m := M / q with hm
  set t := M % q with ht
  have hM : M = q * m + t := (Nat.div_add_mod M q).symm
  have htq : t < q := Nat.mod_lt _ hq
  have red : ∀ k, (k*M)/q = k*m + (k*t)/q := by
    intro k
    have : k*M = k*t + q*(k*m) := by rw [hM]; ring
    rw [this, Nat.add_mul_div_left _ _ hq, add_comm]
  have h1 := red 1
  rw [one_mul, one_mul, one_mul, Nat.div_eq_of_lt htq] at h1
  have key : ∀ k d, 0 < d → k * d = 36 → (k*t)/q = (36*t/q)/d := by
    intro k d hd h
    rw [Nat.div_div_eq_div_mul, ← h, show k*d*t = (k*t)*d by ring, Nat.mul_div_mul_right _ _ hd]
  have v : 36*t/q < 36 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  rw [red 9, red 6, red 4, red 18, key 9 4 (by norm_num) rfl, key 6 6 (by norm_num) rfl,
    key 4 9 (by norm_num) rfl, key 18 2 (by norm_num) rfl]
  omega

lemma D_dvd_E (N : ℕ) : D N ∣ E N := by
  have hPr : ∀ N, Pr N ≠ 0 := by
    intro N
    unfold Pr
    rw [prod_ne_zero_iff]
    intro i hi
    have := (mem_Icc.1 hi).1
    omega
  have fne := Nat.factorial_ne_zero
  by_cases h3 : 3 ∣ N
  · obtain ⟨M, rfl⟩ := h3
    have hP : M.factorial * Pr (3*M) = 3^(3*M) * (4*M).factorial := by
      have e1 : Pr (3*M) = 3^(3*M) * ∏ i ∈ Icc 1 (3*M), (M + i) := by
        unfold Pr
        rw [prod_congr rfl (fun i _ => show 3*M + 3*i = 3*(M+i) by ring), prod_mul_distrib,
          prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      have e2 : ∀ L, M.factorial * ∏ i ∈ Icc 1 L, (M + i) = (M+L).factorial := by
        intro L
        induction L with
        | zero => simp
        | succ L ih =>
          rw [prod_Icc_succ_top (by omega), ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ (M+L)]
          ring
      rw [e1, mul_left_comm, e2, show M + 3*M = 4*M by ring]
    have L : (9*M).factorial * (6*M).factorial * (4*M).factorial ∣ (18*M).factorial * M.factorial := by
      rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero (mul_ne_zero (fne _) (fne _)) (fne _))
        (mul_ne_zero (fne _) (fne _))]
      intro q hq
      rw [Nat.factorization_mul (mul_ne_zero (fne _) (fne _)) (fne _),
        Nat.factorization_mul (fne _) (fne _), Nat.factorization_mul (fne _) (fne _)]
      simp only [Finsupp.add_apply]
      have f : ∀ x, x ≤ 18*M → x.factorial.factorization q = ∑ i ∈ Ico 1 (18*M+1), x / q^i :=
        fun x hx => Nat.factorization_factorial hq (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
      rw [f _ (by omega), f _ (by omega), f _ (by omega), f _ (by omega), f _ (by omega),
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum (fun i _ => landauB M _ (pow_pos hq.pos _))
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos M)
    have l : D (3*M) * M.factorial
        = 3^(3*M) * ((9*M).factorial * (6*M).factorial * (4*M).factorial) := by
      unfold D
      rw [show 3*(3*M) = 9*M by ring, show 2*(3*M) = 6*M by ring, mul_assoc,
        mul_comm (Pr _), hP]
      ring
    have r : E (3*M) * M.factorial = 3^(3*M) * ((18*M).factorial * M.factorial) := by
      unfold E
      rw [show 6*(3*M) = 18*M by ring, mul_assoc]
    rw [l, r]
    exact mul_dvd_mul_left _ L
  · have hD : D N ≠ 0 := mul_ne_zero (mul_ne_zero (fne _) (fne _)) (hPr N)
    have hE : E N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (fne _)
    rw [← Nat.factorization_prime_le_iff_dvd hD hE]
    intro q hq
    unfold D E
    rw [Nat.factorization_mul (mul_ne_zero (fne _) (fne _)) (hPr N),
      Nat.factorization_mul (fne _) (fne _),
      Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (fne _)]
    simp only [Finsupp.add_apply]
    by_cases hq3 : q = 3
    · have z : (Pr N).factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        unfold Pr
        rw [hq.prime.dvd_finset_prod_iff]
        rintro ⟨i, _, hi⟩
        rw [hq3] at hi
        exact h3 ((Nat.dvd_add_left (dvd_mul_right 3 i)).1 hi)
      have d : (3*N).factorial * (2*N).factorial ∣ (6*N).factorial :=
        dvd_trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
          (Nat.factorial_dvd_factorial (by omega))
      have := (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (fne _) (fne _)) (fne _)).2 d q hq
      rw [Nat.factorization_mul (fne _) (fne _), Finsupp.add_apply] at this
      omega
    · have f : ∀ x, x ≤ 6*N → x.factorial.factorization q = ∑ k ∈ Ico 1 (6*N+1), x / q^k :=
        fun x hx => Nat.factorization_factorial hq (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
      have g : (Pr N).factorization q
          = ∑ k ∈ Ico 1 (6*N+1), ((Icc 1 N).filter (fun i => q^k ∣ N + 3*i)).card := by
        unfold Pr
        rw [Nat.factorization_prod_apply (fun i hi => by
          have := (mem_Icc.1 hi).1
          omega)]
        have : ∀ i ∈ Icc 1 N, (N+3*i).factorization q
            = ∑ k ∈ Ico 1 (6*N+1), if q^k ∣ N+3*i then 1 else 0 := by
          intro i hi
          have := mem_Icc.1 hi
          rw [← card_filter]
          refine Nat.factorization_eq_card_pow_dvd_of_lt hq (by omega) ?_
          exact lt_of_lt_of_le (show N+3*i < 6*N+1 by omega) (Nat.lt_pow_self hq.one_lt).le
        rw [sum_congr rfl this, sum_comm]
        exact sum_congr rfl (fun k _ => (card_filter _ _).symm)
      rw [f _ (by omega), f _ (by omega), f _ le_rfl, g, ← sum_add_distrib, ← sum_add_distrib]
      refine le_trans (sum_le_sum (fun k _ => ?_)) (Nat.le_add_left _ _)
      refine landauA N _ (pow_pos hq.pos _) (Nat.Coprime.pow_left _ ?_)
      exact (Nat.coprime_primes hq Nat.prime_three).2 hq3

lemma ff_one (m : ℕ) : ff m 1 = (m.factorial : ℚ) := by
  unfold ff
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  simp [Nat.mod_one]

lemma a_mul (N : ℕ) : a N * D N = E N := by
  have hD : D N ≠ 0 := by
    unfold D Pr
    refine mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) ?_
    rw [prod_ne_zero_iff]
    intro i hi
    have := (mem_Icc.1 hi).1
    omega
  obtain ⟨c, hc⟩ := D_dvd_E N
  have hff : ff (4*N) 3 = ff (1*N) 3 * ((Pr N : ℚ) / 3^N) := by
    unfold ff Pr
    have h1 : 4 * N / 3 = 1 * N / 3 + N := by omega
    have h2 : 4 * N % 3 = 1 * N % 3 := by omega
    rw [h1, h2, prod_range_add]
    congr 1
    have : (∏ j ∈ Icc 1 N, (N + 3 * j)) = ∏ j ∈ range N, (N + 3 * (j+1)) := by
      rw [range_eq_Ico, prod_Ico_add' (fun j => N + 3 * j) 0 N 1]
      rfl
    rw [this]
    push_cast
    rw [eq_div_iff (by positivity)]
    rw [show (3:ℚ)^N = ∏ j ∈ range N, (3:ℚ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl (fun j _ => ?_)
    have h : ((1 * N % 3 : ℕ) : ℚ) + 3 * ((1 * N / 3 : ℕ) : ℚ) = N := by
      exact_mod_cast (show 1 * N % 3 + 3 * (1 * N / 3) = N by omega)
    push_cast at h ⊢
    linear_combination h
  have hpos : ff (1*N) 3 ≠ 0 := by
    unfold ff
    rw [prod_ne_zero_iff]
    intro i _
    positivity
  have hq : (ff (6 * N) 1 * ff (1 * N) 3) / (ff (3 * N) 1 * ff (2 * N) 1 * ff (4 * N) 3) = (c : ℚ) := by
    rw [hff, ff_one, ff_one, ff_one]
    have hP : (Pr N : ℚ) ≠ 0 := by
      have : Pr N ≠ 0 := fun h => hD (by simp [D, h])
      exact_mod_cast this
    have hcq : (3:ℚ)^N * ((6*N).factorial : ℚ)
        = ((3*N).factorial : ℚ) * ((2*N).factorial : ℚ) * (Pr N : ℚ) * c := by
      exact_mod_cast hc
    rw [div_eq_iff]
    · field_simp
      linear_combination hcq
    · have f1 : ((3*N).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have f2 : ((2*N).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      exact mul_ne_zero (mul_ne_zero f1 f2) (mul_ne_zero hpos (div_ne_zero hP (by positivity)))
  have : a N = c := by
    unfold a; rw [hq]; simp
  rw [this, hc, mul_comm]

lemma prod_split (p K : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ i ∈ Icc 1 (K*p), f i = (∏ k ∈ Icc 1 K, f (p*k)) * ∏ i ∈ S p (K*p), f i := by
  rw [← prod_filter_mul_prod_filter_not (Icc 1 (K*p)) (fun i => p ∣ i)]
  have : (Icc 1 (K*p)).filter (fun i => p ∣ i) = (Icc 1 K).image (fun k => p*k) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · simp [h] at h1
        · exact h
      · rw [mul_comm K] at h2; exact Nat.le_of_mul_le_mul_left h2 hp
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hp h1, ?_⟩, dvd_mul_right _ _⟩
      rw [mul_comm K]; exact Nat.mul_le_mul_left _ h2
  rw [this, prod_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  rfl

lemma fac_split (p m : ℕ) (hp : 0 < p) :
    (m*p).factorial = p^m * m.factorial * ∏ i ∈ S p (m*p), i := by
  have f : ∀ n : ℕ, ∏ i ∈ Icc 1 n, i = n.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  rw [← f, prod_split p m hp (fun i => i), prod_mul_distrib, prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, f]

lemma Pr_split (p K : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Pr (K*p) = p^K * Pr K * ∏ j ∈ S p (K*p), (K*p + 3*j) := by
  unfold Pr
  rw [prod_split p K hp.pos (fun j => K*p + 3*j),
    prod_congr rfl (fun k _ => show K*p + 3*(p*k) = p*(K + 3*k) by ring), prod_mul_distrib,
    prod_const, Nat.card_Icc, Nat.add_sub_cancel]

lemma P_mul (p N k : ℕ) (h : p ∣ N) :
    ∏ i ∈ S p (k*N), i = ∏ j ∈ range k, ∏ i ∈ S p N, (j*N + i) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [add_one_mul, split_S p _ _ (Dvd.dvd.mul_left h k), prod_union (split_disj p _ _), ih,
      prod_image (fun a _ b _ h => Nat.add_left_cancel h), prod_range_succ]

lemma card_S (p K : ℕ) (hp : 0 < p) : (S p (K*p)).card + K = K * p := by
  have h := prod_split p K hp (fun _ => 2)
  simp only [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_add] at h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

lemma key (p K : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let N := K * p
    a N * ∏ i ∈ S p N, (i * (i+N) * (3*i+N))
      = a K * ∏ i ∈ S p N, (3 * (i + 3*N) * (i+4*N) * (i+5*N)) := by
  intro N
  have hpos : 0 < p := hp.pos
  have hpN : p ∣ N := dvd_mul_left p K
  have F : ∀ k, (k*N).factorial = p^(k*K) * (k*K).factorial * ∏ j ∈ range k, ∏ i ∈ S p N, (j*N + i) := by
    intro k
    have e : k * N = (k*K)*p := by simp only [N]; ring
    rw [← P_mul p N k hpN, e, fac_split p (k*K) hpos]
  have main : 3^N * (∏ j ∈ range 6, ∏ i ∈ S p N, (j*N + i)) * (∏ i ∈ S p N, (i * (i+N) * (3*i+N)))
      = 3^K * (∏ j ∈ range 3, ∏ i ∈ S p N, (j*N + i)) * (∏ j ∈ range 2, ∏ i ∈ S p N, (j*N + i))
        * (∏ j ∈ S p N, (N + 3*j)) * ∏ i ∈ S p N, (3 * (i + 3*N) * (i+4*N) * (i+5*N)) := by
    have h3 : 3^N = 3^K * ∏ i ∈ S p N, 3 := by
      rw [prod_const, ← pow_add, add_comm, card_S p K hpos]
    rw [h3]
    simp only [prod_range_succ, prod_range_zero, one_mul, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl (fun i _ => ?_)
    ring
  have hD : D N * D K ≠ 0 := by
    have : ∀ m, D m ≠ 0 := by
      intro m
      unfold D Pr
      refine mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) ?_
      rw [prod_ne_zero_iff]
      intro i hi
      have := (mem_Icc.1 hi).1
      omega
    exact mul_ne_zero (this _) (this _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hD)
  have l : ∀ X Y : ℕ, a N * X * (D N * D K) = (a N * D N) * D K * X := fun X _ => by ring
  have r : ∀ X : ℕ, a K * X * (D N * D K) = (a K * D K) * D N * X := fun X => by ring
  rw [l _ 0, r, a_mul, a_mul]
  unfold E D
  rw [F 6, F 3, F 2, show Pr N = _ from Pr_split p K hp hp5]
  change _ = _
  have e6 : p^(6*K) = p^(3*K) * p^(2*K) * p^K := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e6]
  have := congrArg (fun z => z * (p^(3*K) * p^(2*K) * p^K * (6*K).factorial * (3*K).factorial
    * (2*K).factorial * Pr K)) main
  simp only [N] at this ⊢
  linear_combination this

end Sol

public theorem solution : type_of% @_root_.OeisA364172.a_super := by
  intro p n r hp hp5 hn hr
  set K := n * p ^ (r-1) with hK
  have hN : n * p ^ r = K * p := by
    rw [hK, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have k := Sol.key p K hp hp5
  have z := Sol.main_zmod p n r hp hp5 hr
  simp only at k z
  rw [← hN] at k
  rw [← ZMod.natCast_eq_natCast_iff]
  have k' := congrArg (fun t : ℕ => (t : ZMod (p^(3*r)))) k
  simp only [Nat.cast_mul, Nat.cast_prod] at k'
  obtain ⟨z1, z2⟩ := z
  simp only [Nat.cast_mul] at z1 z2 k'
  rw [z1] at k'
  exact z2.mul_right_cancel k'
