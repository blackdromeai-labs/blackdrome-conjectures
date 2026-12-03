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
import Blackdrome.Statements.OEIS_A015134_7

namespace Sol

open OeisA015134 Polynomial

def T {R : Type*} [Add R] (v : R × R) : R × R := (v.2, v.1 + v.2)

def Q {R : Type*} [CommRing R] (v : R × R) : R := v.2 ^ 2 - v.1 * v.2 - v.1 ^ 2

lemma Q_T {R : Type*} [CommRing R] (v : R × R) : Q (T v) = -Q v := by
  simp only [Q, T]; ring

lemma Q_iter {R : Type*} [CommRing R] (v : R × R) (j : ℕ) : Q (T^[j] v) = (-1) ^ j * Q v := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', Q_T, ih, pow_succ]; ring

lemma T_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (v : R × R)
    (j : ℕ) : T^[j] (Prod.map f f v) = Prod.map f f (T^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [T, Prod.map]

lemma T_inj {R : Type*} [CommRing R] : Function.Injective (T : R × R → R × R) := by
  intro a b h
  simp only [T, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext (add_right_cancel h2) h1

lemma two_case : ∀ z : ZMod 2, z ≠ 0 → ∃ v : ZMod 2 × ZMod 2, Q v = z := by
  unfold Q; decide

def Surj (m : ℕ) : Prop := ∀ r : ℤ, IsCoprime r (m : ℤ) → ∃ v : ℤ × ℤ, (m : ℤ) ∣ Q v - r

lemma surj_prime (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (r : ℤ) (hr : ¬ (p : ℤ) ∣ r) :
    ∃ v : ℤ × ℤ, (p : ℤ) ∣ Q v - r := by
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∃ v : ZMod p × ZMod p, Q v = (r : ZMod p) := by
    by_cases h2 : p = 2
    · subst h2
      have : (r : ZMod 2) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact two_case _ this
    · have hodd : Fintype.card (ZMod p) % 2 = 1 := by
        rw [ZMod.card]; exact (hp.eq_two_or_odd).resolve_left h2
      have h5' : (5 : ZMod p) ≠ 0 := by
        have : ((5 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h
          exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)
        simpa using this
      have h2' : (2 : ZMod p) ≠ 0 := by
        have : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h
          exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
        simpa using this
      obtain ⟨u, x, h⟩ := FiniteField.exists_root_sum_quadratic
        (R := ZMod p) (f := X ^ 2) (g := C (-5) * X ^ 2 + C (-(4 * (r : ZMod p))))
        (by simp) (by
          rw [degree_add_C, degree_C_mul_X_pow]
          · rfl
          · exact neg_ne_zero.2 h5'
          · rw [degree_C_mul_X_pow]
            · decide
            · exact neg_ne_zero.2 h5') hodd
      simp only [eval_pow, eval_X, eval_add, eval_mul, eval_C] at h
      refine ⟨(x, (u + x) / 2), ?_⟩
      have h4 : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2' h2'
      apply mul_left_cancel₀ h4
      have e : 2 * ((u + x) / 2) = u + x := mul_div_cancel₀ _ h2'
      simp only [Q]
      linear_combination h + (2 * ((u + x) / 2) + u + x - 2 * x) * e
  obtain ⟨v, hv⟩ := key
  refine ⟨(((v.1.val : ℕ) : ℤ), ((v.2.val : ℕ) : ℤ)), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Q] at hv ⊢
  push_cast
  simp only [ZMod.natCast_zmod_val]
  rw [hv, sub_self]

lemma surj_pp (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (r : ℤ) (hr : ¬ (p : ℤ) ∣ r) (n : ℕ) :
    ∃ v : ℤ × ℤ, (p : ℤ) ^ (n + 1) ∣ Q v - r := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  induction n with
  | zero => simpa using surj_prime p hp h5 r hr
  | succ n ih =>
    obtain ⟨⟨x, y⟩, c, hc⟩ := ih
    have hAB : ¬ ((p : ℤ) ∣ (-y - 2 * x) ∧ (p : ℤ) ∣ (2 * y - x)) := by
      rintro ⟨hA, hB⟩
      have h5Z : ¬ (p : ℤ) ∣ 5 := by
        intro h
        have : p ∣ 5 := by exact_mod_cast h
        exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
      have hx : (p : ℤ) ∣ 5 * x := by
        have e : 5 * (x:ℤ) = -((-y - 2 * x) * 2 + (2 * y - x)) := by ring
        rw [e]; exact dvd_neg.2 (dvd_add (hA.mul_right 2) hB)
      have hy : (p : ℤ) ∣ 5 * y := by
        have e : 5 * (y:ℤ) = -((-y - 2 * x) - (2 * y - x) * 2) := by ring
        rw [e]; exact dvd_neg.2 (dvd_sub hA (hB.mul_right 2))
      have hx' := (hpZ.dvd_or_dvd hx).resolve_left h5Z
      have hy' := (hpZ.dvd_or_dvd hy).resolve_left h5Z
      apply hr
      have hQ : (p : ℤ) ∣ Q (x, y) := by
        simp only [Q]
        exact dvd_sub (dvd_sub (dvd_pow hy' two_ne_zero) (hx'.mul_right _))
          (dvd_pow hx' two_ne_zero)
      have h1 : (p : ℤ) ∣ Q (x, y) - r := hc ▸ (dvd_pow_self _ (Nat.succ_ne_zero n)).mul_right _
      have := dvd_sub hQ h1
      simpa using this
    have solve : ∀ A : ℤ, ¬ (p : ℤ) ∣ A → ∃ s : ℤ, (p : ℤ) ∣ c + A * s := by
      intro A hA
      obtain ⟨a, b, hab⟩ := (hpZ.coprime_iff_not_dvd).2 hA
      refine ⟨-c * b, c * a, ?_⟩
      linear_combination (-c) * hab
    have : ∃ s t : ℤ, (p : ℤ) ∣ c + (-y - 2 * x) * s + (2 * y - x) * t := by
      by_cases hA : (p : ℤ) ∣ (-y - 2 * x)
      · obtain ⟨t, ht⟩ := solve _ (fun hB => hAB ⟨hA, hB⟩)
        exact ⟨0, t, by simpa using ht⟩
      · obtain ⟨s, hs⟩ := solve _ hA
        exact ⟨s, 0, by simpa using hs⟩
    obtain ⟨s, t, e, he⟩ := this
    refine ⟨(x + (p:ℤ) ^ (n+1) * s, y + (p:ℤ)^(n+1) * t),
      e + (p : ℤ) ^ n * (t ^ 2 - s * t - s ^ 2), ?_⟩
    simp only [Q] at hc ⊢
    linear_combination hc + (p : ℤ) ^ (n + 1) * he

lemma surj : ∀ m : ℕ, Nat.Coprime m 5 → Surj m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro h r hr
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h5 : p ≠ 5 := by
      rintro rfl
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self 5 (Nat.succ_ne_zero k)) h
      simp at this
    have hpr : ¬ (p : ℤ) ∣ r := by
      intro hd
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      apply hpZ.not_unit
      refine hr.isUnit_of_dvd' hd ?_
      push_cast
      exact dvd_pow_self _ (Nat.succ_ne_zero k)
    simpa using surj_pp p hp h5 r hpr k
  | zero => intro h; simp at h
  | one => intro _ r _; exact ⟨(0, 0), by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro h r hr
    push_cast at hr
    obtain ⟨⟨x1, y1⟩, h1⟩ := iha (Nat.Coprime.coprime_mul_right h) r hr.of_mul_right_left
    obtain ⟨⟨x2, y2⟩, h2⟩ := ihb (Nat.Coprime.coprime_mul_left h) r hr.of_mul_right_right
    have habZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 hab
    obtain ⟨u, v, huv⟩ := id habZ
    refine ⟨(x1 * (v * b) + x2 * (u * a), y1 * (v * b) + y2 * (u * a)), ?_⟩
    push_cast
    apply habZ.mul_dvd
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 ⊢
      have e : ((v:ZMod a) * (b : ZMod a)) = 1 := by
        have := congrArg (fun z : ℤ => (z : ZMod a)) huv
        simpa using this
      simp only [Q] at h1 ⊢
      push_cast at h1 ⊢
      simp only [ZMod.natCast_self, mul_zero, add_zero, e, mul_one]
      exact h1
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 ⊢
      have e : ((u:ZMod b) * (a : ZMod b)) = 1 := by
        have := congrArg (fun z : ℤ => (z : ZMod b)) huv
        simpa using this
      simp only [Q] at h2 ⊢
      push_cast at h2 ⊢
      simp only [ZMod.natCast_self, mul_zero, zero_add, e, mul_one]
      exact h2

lemma lift5 {R : Type*} [CommRing R] (g : R) (hg : g ^ 2 = g + 1) (k : ℕ) :
    ∃ E : R, g ^ (4 * 5 ^ k) = 1 + 5 ^ k * (3 * g + 1) * E := by
  have h4 : g ^ 4 = 1 + (3 * g + 1) := by
    linear_combination (g ^ 2 + g + 2) * hg
  have hc : (3 * g + 1) ^ 2 = 5 * (3 * g + 2) := by linear_combination 9 * hg
  induction k with
  | zero => exact ⟨1, by simpa using h4⟩
  | succ k ih =>
    obtain ⟨E, hE⟩ := ih
    have e : g ^ (4 * 5 ^ (k+1)) = (g ^ (4 * 5 ^ k)) ^ 5 := by
      rw [← pow_mul, pow_succ, mul_assoc]
    rw [e, hE]
    set c := 3 * g + 1 with hcdef
    set w := 3 * g + 2
    set q : R := 5 ^ k
    refine ⟨E + 2 * q * c * E ^ 2 + 2 * q ^ 2 * c ^ 2 * E ^ 3 + q ^ 3 * c ^ 3 * E ^ 4
      + q ^ 4 * c ^ 2 * w * E ^ 5, ?_⟩
    have e5 : (5 : R) ^ (k+1) = 5 * q := by rw [pow_succ]; ring
    rw [e5]
    linear_combination (q ^ 5 * E ^ 5 * c ^ 3) * hc

lemma period (k : ℕ) :
    ∃ E : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ, ∀ v : ℤ × ℤ,
      T^[4 * 5 ^ k] v = v + (5 ^ k : ℤ) • E ((3 : ℤ) • T v + v) := by
  let M : Module.End ℤ (ℤ × ℤ) :=
    LinearMap.prod (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)
  have hM : ∀ v, M v = T v := fun v => rfl
  have hMpow : ∀ j v, (M ^ j) v = T^[j] v := by
    intro j v
    rw [Module.End.pow_apply]
    rfl
  let I : Ideal ℤ[X] := Ideal.span {X ^ 2 - X - 1}
  have hg : (Ideal.Quotient.mk I X) ^ 2 = Ideal.Quotient.mk I X + 1 := by
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I), ← map_add, Ideal.Quotient.eq]
    have : (X ^ 2 - (X + 1) : ℤ[X]) = X ^ 2 - X - 1 := by ring
    rw [this]
    exact Ideal.subset_span rfl
  obtain ⟨E, hE⟩ := lift5 _ hg k
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective E
  have h1 : (X ^ (4 * 5 ^ k) - (1 + 5 ^ k * (3 * X + 1) * P) : ℤ[X]) ∈ I := by
    rw [← Ideal.Quotient.eq]
    simpa only [map_pow, map_add, map_mul, map_one, map_ofNat] using hE
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 : (X ^ (4 * 5 ^ k) : ℤ[X])
      = 1 + C (5 ^ k : ℤ) * (P * (C 3 * X + 1)) + H * (X ^ 2 - X - 1) := by
    simp only [map_pow, map_ofNat]
    linear_combination -hH
  have h0 : aeval M (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    apply LinearMap.ext
    intro v
    simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.zero_apply, hMpow, hM]
    ext <;> simp [T] <;> ring
  refine ⟨aeval M P, fun v => ?_⟩
  have h3 := congrArg (fun p => aeval M p v) h2
  simp only [map_add, map_mul, map_one, aeval_C, aeval_X, h0, mul_zero, add_zero, map_pow] at h3
  rw [← map_pow (algebraMap ℤ (Module.End ℤ (ℤ × ℤ))), hMpow] at h3
  rw [h3]
  simp only [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, hM]

def Indep {m : ℕ} (S : Finset (ZMod m × ZMod m)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ∀ j, T^[j] v = w → v = w

def Prim {m : ℕ} (v : ZMod m × ZMod m) : Prop :=
  ∀ c : ZMod m, c * v.1 = 0 → c * v.2 = 0 → c = 0

lemma periodic (n : ℕ) [NeZero n] :
    ∃ P, 0 < P ∧ ∀ v : ZMod n × ZMod n, T^[P] v = v := by
  let e : Equiv.Perm (ZMod n × ZMod n) :=
    Equiv.ofBijective T (Finite.injective_iff_bijective.1 T_inj)
  refine ⟨orderOf e, orderOf_pos e, fun v => ?_⟩
  have h := congrArg (fun f : Equiv.Perm (ZMod n × ZMod n) => f v) (pow_orderOf_eq_one e)
  simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at h
  exact h

lemma reps {α : Type*} [DecidableEq α] (f : α → α) (X : Finset α) (P : ℕ) (hP : 0 < P)
    (hX : ∀ v ∈ X, f^[P] v = v) :
    ∃ A ⊆ X, (∀ v ∈ A, ∀ w ∈ A, ∀ j, f^[j] v = w → v = w) ∧ X.card ≤ P * A.card := by
  classical
  have per : ∀ v ∈ X, ∀ t, f^[P * t] v = v := by
    intro v hv t
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (hX v hv) t
  let s : Setoid X := ⟨fun v w => ∃ j, f^[j] v.1 = w.1, by
    refine ⟨fun v => ⟨0, rfl⟩, ?_, ?_⟩
    · rintro v w ⟨j, hj⟩
      refine ⟨P * j - j, ?_⟩
      rw [← hj, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hP)]
      exact per v.1 v.2 j
    · rintro u v w ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩⟩
  let rep : Quotient s → α := fun q => q.out.1
  let A := Finset.univ.image rep
  refine ⟨A, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hv
    exact q.out.2
  · intro v hv w hw j hj
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨q', _, rfl⟩ := Finset.mem_image.1 hw
    have : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound ⟨j, hj⟩
    rw [this]
  · have hsub : X ⊆ A.biUnion (fun a => (Finset.range P).image (fun j => f^[j] a)) := by
      intro v hv
      rw [Finset.mem_biUnion]
      let q : Quotient s := Quotient.mk s ⟨v, hv⟩
      refine ⟨rep q, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      obtain ⟨j, hj⟩ : s.r q.out ⟨v, hv⟩ := Quotient.exact (Quotient.out_eq q)
      refine Finset.mem_image.2 ⟨j % P, Finset.mem_range.2 (Nat.mod_lt _ hP), ?_⟩
      change f^[j % P] q.out.1 = v
      change f^[j] q.out.1 = v at hj
      rw [← hj]
      conv_rhs => rw [← Nat.mod_add_div j P, Function.iterate_add_apply, per _ q.out.2]
    calc X.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A, ((Finset.range P).image (fun j => f^[j] a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, P := Finset.sum_le_sum fun a _ =>
          Finset.card_image_le.trans (by simp)
      _ = P * A.card := by simp [mul_comm]

lemma three_pow (j : ℕ) : (3 : ZMod 5) ^ j ≠ 0 := by
  have h : (3 : ZMod 5) * 2 = 1 := by decide
  intro h0
  have := congrArg (fun z : ZMod 5 => z * 2 ^ j) h0
  simp only [← mul_pow, h, one_pow, zero_mul] at this
  exact absurd this (by decide)

lemma five (k : ℕ) :
    ∃ A : Finset (ZMod (5^(k+1)) × ZMod (5^(k+1))), Indep A ∧ 2 * 5 ^ k ≤ A.card ∧
      (∀ v ∈ A, Prim v) ∧ (∀ v ∈ A, ∀ j, T^[j] v = v → Even j) := by
  classical
  set m := 5 ^ (k+1) with hm
  haveI : NeZero m := ⟨by positivity⟩
  have hdvd : 5 ∣ m := dvd_pow_self 5 (Nat.succ_ne_zero k)
  let π : ZMod m →+* ZMod 5 := ZMod.castHom hdvd (ZMod 5)
  let d : ZMod m × ZMod m → ZMod 5 := fun v => π v.1 - 2 * π v.2
  have five0 : (5 : ZMod 5) = 0 := by decide
  have dT : ∀ v, d (T v) = 3 * d v := by
    intro v
    simp only [d, T, map_add]
    linear_combination (-(π v.1) + (π v.2)) * five0
  have dI : ∀ j v, d (T^[j] v) = 3 ^ j * d v := by
    intro j v
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', dT, ih, pow_succ]; ring
  have yI : ∀ j v, d v = 0 → π (T^[j] v).2 = 3 ^ j * π v.2 := by
    intro j v hv
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 : d (T^[j] v) = 0 := by rw [dI, hv, mul_zero]
      simp only [d] at h0
      simp only [T, map_add]
      linear_combination h0 + 3 * ih
  have ev : ∀ j : ℕ, (3 : ZMod 5) ^ j = 1 → Even j := by
    intro j hj
    have h4 : (3 : ZMod 5) ^ 4 = 1 := by decide
    rw [← Nat.mod_add_div j 4, pow_add, pow_mul, h4, one_pow, mul_one] at hj
    have hlt : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have : ∀ r < 4, (3 : ZMod 5) ^ r = 1 → r % 2 = 0 := by decide
    have := this _ hlt hj
    rw [Nat.even_iff]; omega
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩

  let c : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have lift : ∀ v : ZMod m × ZMod m, ∃ z : ℤ × ℤ, Prod.map c c z = v := by
    intro v
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.1
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective v.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have m0 : ((5 : ZMod m)) ^ (k+1) = 0 := by
    have := ZMod.natCast_self m
    rw [hm] at this ⊢
    exact_mod_cast this
  have perU : ∀ v : ZMod m × ZMod m, T^[4 * 5 ^ (k+1)] v = v := by
    intro v
    obtain ⟨z, rfl⟩ := lift v
    obtain ⟨E, hE⟩ := period (k+1)
    rw [T_map, hE]
    ext <;> simp [c, m0]
  have perN : ∀ v : ZMod m × ZMod m, d v = 0 → T^[4 * 5 ^ k] v = v := by
    intro v hv
    obtain ⟨z, rfl⟩ := lift v
    obtain ⟨E, hE⟩ := period k
    have hz : (5 : ℤ) ∣ z.1 - 2 * z.2 := by
      have h' : ∀ a : ℤ, π (c a) = (a : ZMod 5) := fun a => map_intCast (π.comp c) a
      have : ((z.1 - 2 * z.2 : ℤ) : ZMod 5) = 0 := by
        push_cast
        rw [← h', ← h']
        exact hv
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 this
    obtain ⟨t, ht⟩ := hz
    have hw : (3 : ℤ) • T z + z = (5 : ℤ) • ((t + z.2 * 1, 3 * t + 2 * z.2) : ℤ × ℤ) := by
      have h1 : z.1 = 5 * t + 2 * z.2 := by linarith
      ext <;> simp [T, h1] <;> ring

    obtain ⟨E', hE'⟩ : ∃ E' : ℤ × ℤ, E ((3 : ℤ) • T z + z) = (5 : ℤ) • E' := by
      exact ⟨E ((t + z.2 * 1, 3 * t + 2 * z.2) : ℤ × ℤ), by rw [hw, map_smul]⟩
    rw [T_map, hE, hE']
    have m1 : ((5 : ZMod m)) ^ k * 5 = 0 := by rw [← pow_succ]; exact m0
    ext <;> simp [c, ← mul_assoc, m1]

  let U : Finset (ZMod m × ZMod m) := Finset.univ.filter fun v => d v ≠ 0
  let N : Finset (ZMod m × ZMod m) := Finset.univ.filter fun v => d v = 0 ∧ π v.2 ≠ 0
  obtain ⟨AU, hAU, iU, cU⟩ := reps T U (4 * 5 ^ (k+1)) (by positivity) (fun v _ => perU v)
  obtain ⟨AN, hAN, iN, cN⟩ := reps T N (4 * 5 ^ k) (by positivity)
    (fun v hv => perN v (Finset.mem_filter.1 hv).2.1)
  have tot : Nat.totient m = 5 ^ k * 4 := by
    rw [hm, Nat.totient_prime_pow (by norm_num) (Nat.succ_pos k)]; simp
  have unit_pi : ∀ u : (ZMod m)ˣ, π u ≠ 0 := fun u => (u.isUnit.map π).ne_zero
  have cardU : m * Nat.totient m ≤ U.card := by
    let f : ZMod m × (ZMod m)ˣ → ZMod m × ZMod m := fun p => (2 * p.1 + p.2, p.1)
    have hf : Function.Injective f := by
      rintro ⟨y, u⟩ ⟨y', u'⟩ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext rfl (Units.ext (add_left_cancel h1))
    have : Finset.univ.image f ⊆ U := by
      intro v hv
      obtain ⟨⟨y, u⟩, _, rfl⟩ := Finset.mem_image.1 hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [d, f, map_add, map_mul, map_ofNat, add_sub_cancel_left]
      exact unit_pi u
    have := Finset.card_le_card this
    rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      ZMod.card, ZMod.card_units_eq_totient] at this
  have cardN : Nat.totient m * 5 ^ k ≤ N.card := by
    let f : (ZMod m)ˣ × Fin (5^k) → ZMod m × ZMod m :=
      fun p => (2 * p.1 + 5 * (p.2.val : ZMod m), p.1)
    have hf : Function.Injective f := by
      rintro ⟨u, e⟩ ⟨u', e'⟩ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hu : u = u' := Units.ext h2
      subst hu
      have h3 := add_left_cancel h1
      have h4 : ((5 * e.val : ℕ) : ZMod m) = ((5 * e'.val : ℕ) : ZMod m) := by
        push_cast; exact h3
      rw [ZMod.natCast_eq_natCast_iff] at h4
      have lt : ∀ x : Fin (5^k), 5 * x.val < m := by
        intro x
        rw [hm, pow_succ, mul_comm (5^k)]
        exact Nat.mul_lt_mul_of_pos_left x.isLt (by norm_num)
      have := Nat.ModEq.eq_of_lt_of_lt h4 (lt e) (lt e')
      have : e = e' := Fin.ext (by omega)
      rw [this]
    have : Finset.univ.image f ⊆ N := by
      intro v hv
      obtain ⟨⟨u, e⟩, _, rfl⟩ := Finset.mem_image.1 hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, unit_pi u⟩
      simp only [d, f, map_add, map_mul, map_ofNat, five0, zero_mul, add_zero, sub_self]
    have := Finset.card_le_card this
    rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card_units_eq_totient] at this
  have bU : 5 ^ k ≤ AU.card := by
    have h := cardU.trans cU
    rw [tot, ← hm] at h
    have : (4 * m) * 5 ^ k ≤ (4 * m) * AU.card := by
      calc (4 * m) * 5 ^ k = m * (5 ^ k * 4) := by ring
        _ ≤ _ := h
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have bN : 5 ^ k ≤ AN.card := by
    have h := cardN.trans cN
    rw [tot] at h
    have : (4 * 5 ^ k) * 5 ^ k ≤ (4 * 5 ^ k) * AN.card := by
      calc (4 * 5 ^ k) * 5 ^ k = 5 ^ k * 4 * 5 ^ k := by ring
        _ ≤ _ := h
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have mU : ∀ v ∈ AU, d v ≠ 0 := fun v hv => (Finset.mem_filter.1 (hAU hv)).2
  have mN : ∀ v ∈ AN, d v = 0 ∧ π v.2 ≠ 0 := fun v hv => (Finset.mem_filter.1 (hAN hv)).2
  have three : ∀ j : ℕ, (3 : ZMod 5) ^ j ≠ 0 := fun j => three_pow j
  have disj : Disjoint AU AN := Finset.disjoint_left.2 fun v h1 h2 => mU v h1 (mN v h2).1
  have prim : ∀ v : ZMod m × ZMod m, (d v ≠ 0 ∨ π v.2 ≠ 0) → Prim v := by
    intro v hv c h1 h2
    have : ∃ w : ZMod m, IsUnit w ∧ c * w = 0 := by
      have unit_of : ∀ w : ZMod m, π w ≠ 0 → IsUnit w := by
        intro w hw
        obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective w
        rw [ZMod.isUnit_iff_coprime, hm]
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
        intro h
        apply hw
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact h
      rcases hv with hv | hv
      · refine ⟨v.1 - 2 * v.2, unit_of _ ?_, by linear_combination h1 - 2 * h2⟩
        simpa only [d, map_sub, map_mul, map_ofNat] using hv
      · exact ⟨v.2, unit_of _ hv, h2⟩
    obtain ⟨w, hw, h⟩ := this
    exact hw.mul_left_eq_zero.1 h
  refine ⟨AU ∪ AN, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw j hj
    rcases Finset.mem_union.1 hv with hv | hv <;> rcases Finset.mem_union.1 hw with hw | hw
    · exact iU v hv w hw j hj
    · exfalso
      have := (mN w hw).1
      rw [← hj, dI] at this
      exact mul_ne_zero (three j) (mU v hv) this
    · exfalso
      apply mU w hw
      rw [← hj, dI, (mN v hv).1, mul_zero]
    · exact iN v hv w hw j hj
  · rw [Finset.card_union_of_disjoint disj]; omega
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact prim v (Or.inl (mU v hv))
    · exact prim v (Or.inr (mN v hv).2)
  · intro v hv j hj
    apply ev
    rcases Finset.mem_union.1 hv with hv | hv
    · have := dI j v
      rw [hj] at this
      exact mul_right_cancel₀ (mU v hv) (by rw [one_mul]; exact this.symm)
    · have := yI j v (mN v hv).1
      rw [hj] at this
      exact mul_right_cancel₀ (mN v hv).2 (by rw [one_mul]; exact this.symm)

lemma unitsReps (m : ℕ) [NeZero m] (h : Nat.Coprime m 5) :
    ∃ w : (ZMod m)ˣ → ZMod m × ZMod m, (∀ r, Q (w r) = r) ∧ (∀ r, Prim (w r)) := by
  have : ∀ r : (ZMod m)ˣ, ∃ v : ZMod m × ZMod m, Q v = r := by
    intro r
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (r : ZMod m)
    have hcop : IsCoprime a (m : ℤ) := by
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective ((r⁻¹ : (ZMod m)ˣ) : ZMod m)
      have : ((1 - a * b : ℤ) : ZMod m) = 0 := by
        push_cast; rw [ha, hb, Units.mul_inv, sub_self]
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
      exact ⟨b, t, by linear_combination -ht⟩
    obtain ⟨z, hz⟩ := surj m h a hcop
    refine ⟨((z.1 : ZMod m), (z.2 : ZMod m)), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    simp only [Q] at hz ⊢
    push_cast at hz
    rw [← ha]
    exact sub_eq_zero.1 hz
  choose w hw using this
  refine ⟨w, hw, fun r c h1 h2 => ?_⟩
  have : c * Q (w r) = 0 := by
    simp only [Q]
    linear_combination ((w r).2 - (w r).1) * h2 - (w r).1 * h1
  rw [hw] at this
  exact r.isUnit.mul_left_eq_zero.1 this

lemma main_m (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (ZMod m × ZMod m), Indep S ∧ (∀ v ∈ S, Prim v) ∧ Nat.totient m ≤ 2 * S.card := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨e, m', h5, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 5 (by norm_num)
  have hcop : Nat.Coprime m' 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]; exact h5
  have hm' : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at h5)
  haveI : NeZero m' := ⟨hm'.ne'⟩
  rcases e with _ | k
  · simp only [pow_zero, one_mul] at hfac
    subst hfac
    obtain ⟨w, hw, hp⟩ := unitsReps m hcop
    let s : Setoid (ZMod m)ˣ := ⟨fun a b => a = b ∨ a = -b, by
      refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
      · rintro a b (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (neg_neg _).symm
      · rintro a b c (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)⟩
    let g : Quotient s → ZMod m × ZMod m := fun q => w q.out
    have key : ∀ q q' j, T^[j] (g q) = g q' → q = q' := by
      intro q q' j h
      have h' := congrArg Q h
      simp only [g, Q_iter, hw] at h'
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      refine Quotient.sound ?_
      show q.out = q'.out ∨ q.out = -q'.out
      rcases neg_one_pow_eq_or (ZMod m) j with hs | hs
      · rw [hs, one_mul] at h'
        exact Or.inl (Units.ext h')
      · rw [hs, neg_one_mul] at h'
        refine Or.inr (Units.ext ?_)
        rw [Units.val_neg, ← h', neg_neg]
    have ginj : Function.Injective g := fun q q' h => key q q' 0 h
    refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
    · intro a ha b hb j h
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.1 hb
      rw [key q q' j h]
    · intro a ha
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ha
      exact hp _
    · rw [Finset.card_image_of_injective _ ginj, ← ZMod.card_units_eq_totient]
      have hsub : (Finset.univ : Finset (ZMod m)ˣ) ⊆
          (Finset.univ : Finset (Quotient s)).biUnion (fun q => {q.out, -q.out}) := by
        intro a _
        rw [Finset.mem_biUnion]
        refine ⟨Quotient.mk s a, Finset.mem_univ _, ?_⟩
        have : s.r (Quotient.mk s a).out a := Quotient.exact (Quotient.out_eq _)
        rcases this with h | h
        · simp [h]
        · simp [h]
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      rw [Finset.card_univ] at this
      refine this.trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 2) fun q _ => Finset.card_le_two).trans ?_
      simp [mul_comm]
  · obtain ⟨A, iA, cA, pA, eA⟩ := five k
    obtain ⟨w, hw, hp⟩ := unitsReps m' hcop
    have hc : Nat.Coprime (5^(k+1)) m' := Nat.Coprime.pow_left _ hcop.symm
    subst hfac
    let φ := ZMod.chineseRemainder hc
    let g : A × (ZMod m')ˣ → ZMod (5^(k+1) * m') × ZMod (5^(k+1) * m') := fun p =>
      (φ.symm (p.1.1.1, (w p.2).1), φ.symm (p.1.1.2, (w p.2).2))
    let f1 : ZMod (5^(k+1) * m') →+* ZMod (5^(k+1)) := (RingHom.fst _ _).comp φ.toRingHom
    let f2 : ZMod (5^(k+1) * m') →+* ZMod m' := (RingHom.snd _ _).comp φ.toRingHom
    have g1 : ∀ p, Prod.map f1 f1 (g p) = p.1.1 := by
      intro p; ext <;> simp [g, f1]
    have g2 : ∀ p, Prod.map f2 f2 (g p) = w p.2 := by
      intro p; ext <;> simp [g, f2]
    have key : ∀ p p' j, T^[j] (g p) = g p' → p = p' := by
      intro p p' j h
      have h1 := congrArg (Prod.map f1 f1) h
      rw [← T_map, g1, g1] at h1
      have e1 := iA _ p.1.2 _ p'.1.2 j h1
      rw [← e1] at h1
      have hj := eA _ p.1.2 j h1
      have h2 := congrArg (Prod.map f2 f2) h
      rw [← T_map, g2, g2] at h2
      have h3 := congrArg Q h2
      rw [Q_iter, hj.neg_one_pow, one_mul, hw, hw] at h3
      exact Prod.ext (Subtype.ext e1) (Units.ext h3)
    have ginj : Function.Injective g := fun q q' h => key q q' 0 h
    refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
    · intro a ha b hb j h
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.1 hb
      rw [key q q' j h]
    · intro a ha c h1 h2
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ha
      have c1 : f1 c = 0 := by
        refine pA _ p.1.2 (f1 c) ?_ ?_
        · have := congrArg f1 h1
          rw [map_mul, map_zero] at this
          rwa [← g1 p]
        · have := congrArg f1 h2
          rw [map_mul, map_zero] at this
          rwa [← g1 p]
      have c2 : f2 c = 0 := by
        refine hp p.2 (f2 c) ?_ ?_
        · have := congrArg f2 h1
          rw [map_mul, map_zero] at this
          rwa [← g2 p]
        · have := congrArg f2 h2
          rw [map_mul, map_zero] at this
          rwa [← g2 p]
      apply φ.injective
      rw [map_zero]
      exact Prod.ext c1 c2
    · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, ZMod.card_units_eq_totient, Nat.totient_mul hc,
        Nat.totient_prime_pow (by norm_num) (Nat.succ_pos k)]
      calc 5 ^ k * (5 - 1) * Nat.totient m' = 2 * ((2 * 5 ^ k) * Nat.totient m') := by ring
        _ ≤ 2 * (A.card * Nat.totient m') := by gcongr

lemma le_a (n : ℕ) (hn : 0 < n) (S : Finset (ZMod n × ZMod n)) (hS : Indep S) :
    S.card ≤ a n := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  let P : ℕ → ℕ → Prop := fun x y =>
    ∀ k < n * n, x * n + y ≤ ((step n)^[k] (x, y)).1 * n + ((step n)^[k] (x, y)).2
  let F := (Finset.range n).sigma fun x => (Finset.range n).filter (P x)
  have hF : a n = F.card := by
    rw [Finset.card_sigma]
    unfold a
    rw [List.length_flatMap]
    rfl
  rw [hF]
  let cast : ℕ × ℕ → ZMod n × ZMod n := fun s => ((s.1 : ZMod n), (s.2 : ZMod n))
  have hcast : ∀ k s, cast ((step n)^[k] s) = T^[k] (cast s) := by
    intro k s
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp [cast, step, T]
  have hlt : ∀ k s, s.1 < n → s.2 < n → ((step n)^[k] s).1 < n ∧ ((step n)^[k] s).2 < n := by
    intro k s h1 h2
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.2, Nat.mod_lt _ hn⟩
  let s : ZMod n × ZMod n → ℕ × ℕ := fun v => (v.1.val, v.2.val)
  have cs : ∀ v, cast (s v) = v := fun v => by simp [cast, s]
  let key : ℕ × ℕ → ℕ := fun s => s.1 * n + s.2
  have hmin : ∀ v, ∃ j, ∀ i, key ((step n)^[j] (s v)) ≤ key ((step n)^[i] (s v)) := by
    intro v
    have hne : (Set.range fun i => key ((step n)^[i] (s v))).Nonempty := Set.range_nonempty _
    obtain ⟨j, hj⟩ := Nat.sInf_mem hne
    refine ⟨j, fun i => ?_⟩
    change (fun i => key ((step n)^[i] (s v))) j ≤ _
    rw [hj]
    exact Nat.sInf_le ⟨i, rfl⟩
  choose J hJ using hmin
  let g : ZMod n × ZMod n → (_ : ℕ) × ℕ := fun v =>
    ⟨((step n)^[J v] (s v)).1, ((step n)^[J v] (s v)).2⟩
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro v _
    have h := hlt (J v) (s v) (ZMod.val_lt _) (ZMod.val_lt _)
    refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 h.1, Finset.mem_filter.2
      ⟨Finset.mem_range.2 h.2, fun k _ => ?_⟩⟩
    have := hJ v (k + J v)
    rw [Function.iterate_add_apply] at this
    exact this
  · intro v hv w hw h
    have h' : (step n)^[J v] (s v) = (step n)^[J w] (s w) := by
      simp only [g, Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    have h2 := congrArg cast h'
    rw [hcast, hcast, cs, cs] at h2
    obtain ⟨p, hp, per⟩ := periodic n
    refine hS v hv w hw (J w * p - J w + J v) ?_
    rw [Function.iterate_add_apply, h2, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp), mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed (per w) _

lemma bound (n : ℕ) (hn : 1 ≤ n) : n + 1 ≤ 2 * a n := by
  classical
  have hn0 : 0 < n := hn
  haveI : NeZero n := ⟨hn0.ne'⟩
  have H : ∀ m : ℕ, ∃ S : Finset (ZMod m × ZMod m), 0 < m →
      Indep S ∧ (∀ v ∈ S, Prim v) ∧ Nat.totient m ≤ 2 * S.card := by
    intro m
    by_cases h : 0 < m
    · obtain ⟨S, hS⟩ := main_m m h
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using H
  let emb : (m : ℕ) → ZMod m × ZMod m → ZMod n × ZMod n := fun m w =>
    (((n / m * w.1.val : ℕ) : ZMod n), ((n / m * w.2.val : ℕ) : ZMod n))
  have facts : ∀ m ∈ n.divisors, 0 < m ∧ m * (n / m) = n ∧ 0 < n / m := by
    intro m hm
    have hd := Nat.dvd_of_mem_divisors hm
    have h0 := Nat.pos_of_mem_divisors hm
    exact ⟨h0, Nat.mul_div_cancel' hd, Nat.div_pos (Nat.le_of_dvd hn0 hd) h0⟩
  have red : ∀ m ∈ n.divisors, ∀ x : ℕ, ∀ y : ℕ,
      ((n / m * x : ℕ) : ZMod n) = ((n / m * y : ℕ) : ZMod n) → (x : ZMod m) = (y : ZMod m) := by
    intro m hm x y h
    obtain ⟨_, e, hq⟩ := facts m hm
    rw [ZMod.natCast_eq_natCast_iff] at h ⊢
    have h' : n / m * x ≡ n / m * y [MOD (n / m * m)] := by
      rwa [mul_comm (n/m) m, e]
    exact Nat.ModEq.mul_left_cancel' hq.ne' h'
  have ann : ∀ m ∈ n.divisors, ∀ w ∈ S m, ∀ c : ℕ,
      ((c : ZMod n) * (emb m w).1 = 0 ∧ (c : ZMod n) * (emb m w).2 = 0) ↔ m ∣ c := by
    intro m hm w hw c
    obtain ⟨h0, e, hq⟩ := facts m hm
    haveI : NeZero m := ⟨h0.ne'⟩
    constructor
    · rintro ⟨h1, h2⟩
      have aux : ∀ x : ℕ, (c : ZMod n) * ((n / m * x : ℕ) : ZMod n) = 0 →
          (c : ZMod m) * (x : ZMod m) = 0 := by
        intro x hx
        have := red m hm (c * x) 0 (by
          rw [mul_zero, Nat.cast_zero, ← hx]; push_cast; ring)
        simpa using this
      have p := (hS m h0).2.1 w hw (c : ZMod m)
        (by simpa using aux _ h1) (by simpa using aux _ h2)
      exact (ZMod.natCast_eq_zero_iff _ _).1 p
    · rintro ⟨t, rfl⟩
      have z : ∀ x : ℕ, ((m * t : ℕ) : ZMod n) * ((n / m * x : ℕ) : ZMod n) = 0 := by
        intro x
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        refine ⟨t * x, ?_⟩
        calc m * t * (n / m * x) = (m * (n / m)) * (t * x) := by ring
          _ = n * (t * x) := by rw [e]
      exact ⟨z _, z _⟩
  have annT : ∀ (c : ZMod n) (v : ZMod n × ZMod n) (j : ℕ),
      T^[j] (c * v.1, c * v.2) = (c * (T^[j] v).1, c * (T^[j] v).2) := by
    intro c v j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [T, mul_add]
  have zeroT : ∀ j, T^[j] (0 : ZMod n × ZMod n) = 0 := fun j =>
    Function.iterate_fixed (by simp [T]) j
  have key : ∀ m ∈ n.divisors, ∀ w ∈ S m, ∀ m' ∈ n.divisors, ∀ w' ∈ S m', ∀ j,
      T^[j] (emb m w) = emb m' w' → (⟨m, w⟩ : Σ m, ZMod m × ZMod m) = ⟨m', w'⟩ := by
    intro m hm w hw m' hm' w' hw' j h
    have d1 : m' ∣ m := by
      refine (ann m' hm' w' hw' m).1 ?_
      have a0 := (ann m hm w hw m).2 dvd_rfl
      have := annT (m : ZMod n) (emb m w) j
      rw [a0.1, a0.2, h] at this
      have z := (zeroT j).symm.trans this
      exact ⟨(congrArg Prod.fst z).symm, (congrArg Prod.snd z).symm⟩
    have d2 : m ∣ m' := by
      refine (ann m hm w hw m').1 ?_
      have a0 := (ann m' hm' w' hw' m').2 dvd_rfl
      have := annT (m' : ZMod n) (emb m w) j
      rw [h, a0.1, a0.2] at this
      have inj := (T_inj (R := ZMod n)).iterate j
      have z := inj (this.trans (zeroT j).symm)
      exact ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩
    have := Nat.dvd_antisymm d2 d1
    subst this
    obtain ⟨h0, e, hq⟩ := facts m hm
    haveI : NeZero m := ⟨h0.ne'⟩
    have : T^[j] w = w' := by
      let c : ℕ →+* ZMod n := Nat.castRingHom _
      let c' : ℕ →+* ZMod m := Nat.castRingHom _
      have lin : ∀ (z : ℕ × ℕ) (i : ℕ), T^[i] (n / m * z.1, n / m * z.2)
          = (n / m * (T^[i] z).1, n / m * (T^[i] z).2) := by
        intro z i
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [T, mul_add]
      let z : ℕ × ℕ := (w.1.val, w.2.val)
      have e1 : emb m w = Prod.map c c (n / m * z.1, n / m * z.2) := rfl
      rw [e1, T_map, lin] at h
      have r1 := red m hm _ _ (congrArg Prod.fst h)
      have r2 := red m hm _ _ (congrArg Prod.snd h)
      have e2 : w = Prod.map c' c' z := by
        ext <;> simp [c', z]
      rw [e2, T_map]
      refine Prod.ext ?_ ?_
      · simpa [c'] using r1
      · simpa [c'] using r2
    rw [(hS m h0).1 w hw w' hw' j this]
  let I := n.divisors.sigma S
  let g : (Σ m, ZMod m × ZMod m) → ZMod n × ZMod n := fun p => emb p.1 p.2
  have ginj : Set.InjOn g I := by
    rintro ⟨m, w⟩ h ⟨m', w'⟩ h' e
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 h'
    exact key m h1 w h2 m' h3 w' h4 0 e
  have hind : Indep (I.image g) := by
    intro v hv v' hv' j h
    obtain ⟨⟨m, w⟩, hm, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨⟨m', w'⟩, hm', rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hm
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 hm'
    rw [key m h1 w h2 m' h3 w' h4 j h]
  have hle := le_a n hn0 _ hind
  rw [Finset.card_image_of_injOn ginj, Finset.card_sigma] at hle
  have one_mem : 1 ∈ n.divisors := Nat.one_mem_divisors.2 hn0.ne'
  have each : ∀ m ∈ n.divisors, Nat.totient m + (if m = 1 then 1 else 0) ≤ 2 * (S m).card := by
    intro m hm
    have h0 := (facts m hm).1
    have h := (hS m h0).2.2
    split_ifs with h1
    · subst h1
      simp only [Nat.totient_one] at h ⊢
      omega
    · simpa using h
  have := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Nat.sum_totient, Finset.sum_ite_eq' n.divisors 1 (fun _ => 1),
    if_pos one_mem, ← Finset.mul_sum] at this
  omega

end Sol

theorem solution : type_of% @_root_.OeisA015134.a015134_lower_bound := by
  exact fun n hn => Sol.bound n hn
