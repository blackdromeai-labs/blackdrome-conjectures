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

public import Blackdrome.Statements.OEIS_A361884_1
import Blackdrome.Statements.OEIS_A361884_1

open Finset

namespace Sol

variable {p : ℕ} [hpf : Fact p.Prime]

noncomputable def w (j : ℕ) : ℤ_[p] := Ring.inverse (j : ℤ_[p])

lemma isU (j : ℕ) (h : ¬ p ∣ j) : IsUnit (j : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hl => h ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (j : ℤ)).mp (by simpa using hl)
  exact_mod_cast this

lemma w_mul (j : ℕ) (h : ¬ p ∣ j) : (w j : ℤ_[p]) * j = 1 :=
  Ring.inverse_mul_cancel _ (isU j h)

lemma dvd_iff (e : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ e ∣ x ↔ PadicInt.toZModPow e x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

def U (b : ℕ) : Finset ℕ := (range (p * b)).filter (fun j => ¬ p ∣ j)

noncomputable def P (b c : ℕ) : ℤ_[p] := ∏ j ∈ U (p := p) b, (1 + (p : ℤ_[p]) * (c : ℤ_[p]) * (w j : ℤ_[p]))

def G (n : ℕ) : ℕ := ∏ j ∈ range (p * n), if p ∣ j then 1 else j

lemma fact_eq (n : ℕ) : (p * n).factorial = p ^ n * n.factorial * G (p := p) n := by
  have hp := hpf.out
  induction n with
  | zero => simp [G]
  | succ n ih =>
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have h1 : (p * (n+1)).factorial = (p*n).factorial * ((∏ r ∈ range q, (p*n + r + 1)) * (p * (n+1))) := by
      have : ∀ m, (p*n + m).factorial = (p*n).factorial * ∏ r ∈ range m, (p*n + r + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [← add_assoc, Nat.factorial_succ, ihm, prod_range_succ]; ring
      rw [show p * (n+1) = p*n + p by ring, this p]
      congr 1
      rw [show range p = range (q+1) by rw [← hq], prod_range_succ]
      congr 1
      omega
    have h2 : G (p := p) (n+1) = G (p := p) n * ∏ r ∈ range q, (p*n + r + 1) := by
      unfold G
      rw [show p * (n+1) = p*n + p by ring, prod_range_add]
      congr 1
      rw [show range p = range (q+1) by rw [← hq], prod_range_succ']
      rw [if_pos (by simp), mul_one]
      refine prod_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      rw [if_neg, add_assoc]
      rw [Nat.dvd_add_right (dvd_mul_right p n)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [h1, h2, ih, Nat.factorial_succ, pow_succ]; ring

lemma G_pos (n : ℕ) : 0 < G (p := p) n := by
  refine prod_pos fun j _ => ?_
  split_ifs with h
  · exact one_pos
  · exact Nat.pos_of_ne_zero fun h0 => h (h0 ▸ dvd_zero p)

lemma choose_eq (b c : ℕ) :
    (((p*(b+c)).choose (p*b) : ℕ) : ℤ_[p]) = (((b+c).choose b : ℕ) : ℤ_[p]) * P (p := p) b c := by
  have hp := hpf.out
  have hG : ∀ n, (G (p := p) n : ℤ_[p]) = ∏ j ∈ range (p * n), if p ∣ j then 1 else (j:ℤ_[p]) := by
    intro n; unfold G; push_cast; rfl
  have hP : P (p := p) b c * G (p := p) b * G (p := p) c = G (p := p) (b+c) := by
    rw [hG (b+c), show p*(b+c) = p*c + p*b by ring, prod_range_add, ← hG c]
    rw [mul_comm (G (p := p) c : ℤ_[p])]
    congr 1
    rw [hG b, P, U, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have hiff : p ∣ p*c + j ↔ p ∣ j := Nat.dvd_add_right (dvd_mul_right p c)
    by_cases h : p ∣ j
    · simp [h, hiff]
    · simp only [h, hiff, not_false_eq_true, if_true, if_false]
      push_cast
      linear_combination ((p:ℤ_[p]) * c) * w_mul (p := p) j h
  have h3 := Nat.choose_mul_factorial_mul_factorial (show p*b ≤ p*(b+c) from Nat.mul_le_mul_left _ (by omega))
  rw [show p*(b+c) - p*b = p*c by rw [Nat.mul_add]; omega] at h3
  rw [fact_eq, fact_eq, fact_eq] at h3
  have h4 := Nat.choose_mul_factorial_mul_factorial (show b ≤ b+c by omega)
  rw [show b + c - b = c by omega] at h4
  have h5 : (p*(b+c)).choose (p*b) * (b.factorial * c.factorial * G (p := p) b * G (p := p) c)
      = (b+c).factorial * G (p := p) (b+c) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (b+c))
    rw [← mul_assoc (p^(b+c)) (b+c).factorial, ← h3, pow_add]; ring
  rw [← h4] at h5
  have h6 := congrArg (fun x : ℕ => (x : ℤ_[p])) h5
  push_cast at h6
  rw [← hP] at h6
  have hne : ((b.factorial : ℤ_[p]) * c.factorial * G (p := p) b * G (p := p) c) ≠ 0 := by
    have : b.factorial * c.factorial * G (p := p) b * G (p := p) c ≠ 0 := by
      have := G_pos (p := p) b
      have := G_pos (p := p) c
      positivity
    exact_mod_cast this
  apply mul_right_cancel₀ hne
  rw [h6]; ring

lemma prod_one_add (s : Finset ℕ) (x : ℕ → ℤ_[p]) (D : ℤ_[p]) (h : ∀ j ∈ s, D ∣ x j) :
    D^2 ∣ ∏ j ∈ s, (1 + x j) - (1 + ∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h1 := ih fun j hj => h j (mem_insert_of_mem hj)
    have h2 : D ∣ x a := h a (mem_insert_self _ _)
    have h3 : D ∣ ∑ j ∈ s, x j := dvd_sum fun j hj => h j (mem_insert_of_mem hj)
    have : (1 + x a) * ∏ j ∈ s, (1 + x j) - (1 + (x a + ∑ j ∈ s, x j))
        = (1 + x a) * (∏ j ∈ s, (1 + x j) - (1 + ∑ j ∈ s, x j)) + x a * ∑ j ∈ s, x j := by ring
    rw [this, sq]
    rw [sq] at h1
    exact dvd_add (h1.mul_left _) (mul_dvd_mul h2 h3)

lemma P_one (b c e : ℕ) (h : p^e ∣ p*c) : (p:ℤ_[p])^e ∣ P b c - 1 := by
  rw [dvd_iff, map_sub, map_one, P, map_prod, prod_eq_one, sub_self]
  intro j _
  have : PadicInt.toZModPow e ((p:ℤ_[p]) * (c:ℤ_[p])) = 0 := by
    rw [← dvd_iff]; exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) h
  rw [map_add, map_one, map_mul, this, zero_mul, add_zero]

lemma two_unit (hp5 : 5 ≤ p) : IsUnit (2 : ℤ_[p]) := by
  exact_mod_cast isU (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

lemma sum_periodic {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m q : ℕ) (h : ∀ j, f (m + j) = f j) :
    ∑ j ∈ range (m*q), f j = q • ∑ j ∈ range m, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m*(q+1) = m + m*q by ring, sum_range_add]
    simp only [h]
    rw [ih, succ_nsmul, add_comm]

lemma sq_sum (hp5 : 5 ≤ p) (s q : ℕ) :
    (p:ℤ_[p])^(s+1) ∣ ∑ j ∈ U (p := p) (p^s*q), (w j : ℤ_[p])^2 := by
  have hp := hpf.out
  set m := p^(s+1) with hm
  have hm0 : 0 < m := pow_pos hp.pos _
  have hpm : p ∣ m := dvd_pow_self p (by omega)
  let φ : ℤ_[p] →+* ZMod m := PadicInt.toZModPow (s+1)
  let g : ℕ → ZMod m := fun j => if p ∣ j then 0 else (φ (w j))^2
  have gm : ∀ j, ¬ p ∣ j → φ (w j) * (j : ZMod m) = 1 := by
    intro j hj
    have := congrArg φ (w_mul (p := p) j hj)
    rwa [map_mul, map_natCast, map_one] at this
  have per : ∀ j, g (m + j) = g j := by
    intro j
    have hiff : p ∣ m + j ↔ p ∣ j := Nat.dvd_add_right hpm
    by_cases h : p ∣ j
    · simp [g, h, hiff]
    · have h1 := gm j h
      have h2 := gm (m+j) (by rwa [hiff])
      have hc : ((m + j : ℕ) : ZMod m) = j := by rw [Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [hc] at h2
      have : φ (w (m+j)) = φ (w j) := by
        linear_combination (φ (w j)) * h2 - (φ (w (m+j))) * h1
      simp only [g, hiff, if_neg h, this]
  rw [dvd_iff, map_sum]
  have e1 : ∑ j ∈ U (p := p) (p^s*q), PadicInt.toZModPow (s+1) ((w j : ℤ_[p])^2)
      = ∑ j ∈ range (m*q), g j := by
    rw [U, sum_filter, show p*(p^s*q) = m*q by rw [hm, pow_succ]; ring]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : p ∣ j <;> simp [g, h, φ]
  rw [e1, sum_periodic g m q per]
  suffices ∑ j ∈ range m, g j = 0 by rw [this, smul_zero]
  let σ : ℕ → ℕ := fun j => 2*j % m
  have maps : Set.MapsTo σ (range m) (range m) := fun j _ => by
    simpa [σ] using Nat.mod_lt _ hm0
  have h2m : Nat.Coprime 2 m := by
    refine Nat.Coprime.pow_right _ ?_
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have inj : Set.InjOn σ (range m) := by
    intro x hx y hy hxy
    have : x ≡ y [MOD m] := Nat.ModEq.cancel_left_of_coprime (c := 2) (Nat.coprime_comm.mp h2m) hxy
    exact Nat.ModEq.eq_of_lt_of_lt this (by simpa using hx) (by simpa using hy)
  have surj : Set.SurjOn σ (range m) (range m) :=
    surjOn_of_injOn_of_card_le σ maps inj le_rfl
  have e2 : ∑ j ∈ range m, g (σ j) = ∑ j ∈ range m, g j :=
    sum_nbij σ maps inj surj (fun _ _ => rfl)
  have e3 : ∀ j, 4 * g (σ j) = g j := by
    intro j
    have hiff : p ∣ σ j ↔ p ∣ j := by
      simp only [σ]
      rw [Nat.dvd_mod_iff hpm, hp.dvd_mul]
      exact or_iff_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    by_cases h : p ∣ j
    · simp [g, h, hiff]
    · have h1 := gm j h
      have h2 := gm (σ j) (by rwa [hiff])
      have hc : ((σ j : ℕ) : ZMod m) = 2 * j := by simp [σ]
      rw [hc] at h2
      have : 2 * φ (w (σ j)) = φ (w j) := by
        linear_combination (φ (w j)) * h2 - 2 * (φ (w (σ j))) * h1
      simp only [g, hiff, if_neg h]
      rw [← this]; ring
  have e4 : 4 * ∑ j ∈ range m, g j = ∑ j ∈ range m, g j := by
    conv_lhs => rw [← e2]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => e3 j
  have h3 : IsUnit (3 : ZMod m) := by
    have : Nat.Coprime 3 m :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
    exact_mod_cast (ZMod.isUnit_iff_coprime 3 m).mpr this
  apply h3.mul_right_eq_zero.mp
  linear_combination e4

lemma jac (hp5 : 5 ≤ p) (b c s t : ℕ) (hb : p^s ∣ b) (hc : p^t ∣ c) (hst : s ≤ t) :
    (p:ℤ_[p])^(3+s+t+s) ∣ P b c - 1 := by
  have hp := hpf.out
  have mem : ∀ j ∈ U (p := p) b, p*b - j ∈ U (p := p) b ∧ j < p*b ∧ ¬ p ∣ j := by
    intro j hj
    simp only [U, mem_filter, mem_range] at hj ⊢
    have h0 : j ≠ 0 := fun h => hj.2 (h ▸ dvd_zero p)
    refine ⟨⟨by omega, fun h => hj.2 ?_⟩, hj⟩
    have := Nat.dvd_sub (dvd_mul_right p b) h
    rwa [Nat.sub_sub_self hj.1.le] at this
  have refl : P (p := p) b c = ∏ j ∈ U (p := p) b, (1 + (p : ℤ_[p]) * (c : ℤ_[p]) * (w (p*b - j) : ℤ_[p])) := by
    refine prod_nbij' (fun j => p*b - j) (fun j => p*b - j) (fun j hj => (mem j hj).1)
      (fun j hj => (mem j hj).1) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have := (mem j hj).2.1; omega
    · have := (mem j hj).2.1; omega
    · have := (mem j hj).2.1
      rw [show p*b - (p*b - j) = j by omega]
  have rel : ∀ j ∈ U (p := p) b, (w j : ℤ_[p]) + (w (p*b-j) : ℤ_[p]) = (p : ℤ_[p]) * (b : ℤ_[p]) * ((w j : ℤ_[p]) * (w (p*b-j) : ℤ_[p])) := by
    intro j hj
    have h1 := w_mul (p := p) j (mem j hj).2.2
    have h2 := w_mul (p := p) (p*b-j) (mem _ (mem j hj).1).2.2
    rw [Nat.cast_sub (mem j hj).2.1.le, Nat.cast_mul] at h2
    linear_combination (-(w j : ℤ_[p])) * h2 - (w (p*b-j) : ℤ_[p]) * h1
  let x : ℕ → ℤ_[p] := fun j => (p:ℤ_[p])^2 * (c:ℤ_[p]) * ((b:ℤ_[p])+(c:ℤ_[p])) * ((w j : ℤ_[p]) * (w (p*b-j) : ℤ_[p]))
  have sq : (P (p := p) b c)^2 = ∏ j ∈ U (p := p) b, (1 + x j) := by
    rw [pow_two]
    nth_rewrite 2 [refl]
    rw [P, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    simp only [x]
    linear_combination ((p:ℤ_[p]) * c) * rel j hj
  have hbZ : (p:ℤ_[p])^s ∣ (b:ℤ_[p]) := by exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hb
  have hcZ : (p:ℤ_[p])^t ∣ (c:ℤ_[p]) := by exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hc
  have hbc : (p:ℤ_[p])^s ∣ (b:ℤ_[p]) + c := dvd_add hbZ ((pow_dvd_pow _ hst).trans hcZ)
  have hD : (p:ℤ_[p])^(2+t+s) ∣ (p:ℤ_[p])^2 * (c:ℤ_[p]) * ((b:ℤ_[p])+(c:ℤ_[p])) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul dvd_rfl hcZ) hbc
  have h1 := prod_one_add (U (p := p) b) x ((p:ℤ_[p])^(2+t+s))
    (fun j _ => hD.mul_right _)
  have h2 : (p:ℤ_[p])^(3+s+t+s) ∣ ∑ j ∈ U (p := p) b, x j := by
    simp only [x]
    rw [← mul_sum, show 3+s+t+s = (2+t+s) + (s+1) by omega, pow_add]
    refine mul_dvd_mul hD ?_
    have h3 : (p:ℤ_[p])^(s+1) ∣ ∑ j ∈ U (p := p) b, (w j : ℤ_[p])^2 := by
      obtain ⟨q, hq⟩ := hb
      rw [hq]; exact sq_sum hp5 s q
    have h4 : (p:ℤ_[p])^(s+1) ∣ ∑ j ∈ U (p := p) b, ((w j : ℤ_[p]) * (w (p*b-j) : ℤ_[p]) + (w j : ℤ_[p])^2) := by
      refine dvd_sum fun j hj => ?_
      have : (w j : ℤ_[p]) * (w (p*b-j) : ℤ_[p]) + (w j : ℤ_[p])^2 = ((p:ℤ_[p])*(b:ℤ_[p])) * ((w j : ℤ_[p]) * ((w j : ℤ_[p]) * (w (p*b-j) : ℤ_[p]))) := by
        linear_combination (w j : ℤ_[p]) * rel j hj
      rw [this, pow_succ']
      exact (mul_dvd_mul dvd_rfl hbZ).mul_right _
    rw [sum_add_distrib] at h4
    exact (dvd_add_left h3).mp h4
  have h5 : (p:ℤ_[p])^(3+s+t+s) ∣ (P (p := p) b c)^2 - 1 := by
    have h6 := (pow_dvd_pow (p:ℤ_[p]) (show 3+s+t+s ≤ (2+t+s)*2 by omega))
    rw [pow_mul] at h6
    have := dvd_add (h6.trans h1) h2
    rw [← sq] at this
    convert this using 1; ring
  have hu : IsUnit (P (p := p) b c + 1) := by
    have h7 : (p:ℤ_[p]) ∣ P (p := p) b c - 1 := by
      simpa using P_one (p := p) b c 1 (by simp)
    obtain ⟨y, hy⟩ := h7
    have h8 : P (p := p) b c + 1 = 2 + p * y := by linear_combination hy
    rw [h8]
    by_contra hn
    have hpn : (p:ℤ_[p]) * y ∈ nonunits ℤ_[p] := by
      intro hu
      exact PadicInt.p_nonunit (isUnit_of_mul_isUnit_left hu)
    have := IsLocalRing.nonunits_add hn (show -((p:ℤ_[p])*y) ∈ nonunits ℤ_[p] by
      simpa [mem_nonunits_iff] using hpn)
    simp at this
    exact this (two_unit hp5)
  rw [show (P (p := p) b c)^2 - 1 = (P b c - 1) * (P b c + 1) by ring] at h5
  exact hu.dvd_mul_right.mp h5

noncomputable def f (j : ℕ) : ℤ_[p] := if p ∣ j then 0 else (-1)^j * (w j : ℤ_[p])^2

noncomputable def B (l q : ℕ) : ℤ_[p] := ∑ r ∈ range (p^l), f (p^l*q + r)

lemma B_dvd (hp5 : 5 ≤ p) (l q : ℕ) (hl : 0 < l) : (p:ℤ_[p])^l ∣ B (p := p) l q := by
  have hp := hpf.out
  set m := p^l with hm
  have hm0 : 0 < m := pow_pos hp.pos _
  have hpm : p ∣ m := dvd_pow_self p (by omega)
  have hodd : Odd m := (hp.odd_of_ne_two (by omega)).pow
  let φ : ℤ_[p] →+* ZMod m := PadicInt.toZModPow l
  rw [dvd_iff, B, map_sum]
  let g : ℕ → ZMod m := fun r => φ (f (m*q + r))
  change ∑ r ∈ range m, g r = 0
  have hiff : ∀ r, p ∣ m*q + r ↔ p ∣ r := fun r => Nat.dvd_add_right (hpm.mul_right q)
  have g0 : g 0 = 0 := by
    simp only [g, f, if_pos ((hiff 0).mpr (dvd_zero p)), map_zero]
  have anti : ∀ r, 0 < r → r < m → g (m - r) = - g r := by
    intro r h0 h1
    have hiff2 : p ∣ m - r ↔ p ∣ r := by
      constructor
      · intro h
        have := Nat.dvd_sub hpm h
        rwa [Nat.sub_sub_self h1.le] at this
      · intro h; exact Nat.dvd_sub hpm h
    by_cases h : p ∣ r
    · simp only [g, f, hiff, hiff2, if_pos h, map_zero, neg_zero]
    · have a1 := congrArg φ (w_mul (p := p) (m*q+r) (by rwa [hiff]))
      have a2 := congrArg φ (w_mul (p := p) (m*q+(m-r)) (by rwa [hiff, hiff2]))
      rw [map_mul, map_natCast, map_one] at a1 a2
      have c1 : ((m*q+r : ℕ) : ZMod m) = r := by simp
      have c2 : ((m*q+(m-r) : ℕ) : ZMod m) = -r := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1.le, ZMod.natCast_self]; ring
      rw [c1] at a1; rw [c2] at a2
      have hw : φ (w (m*q+(m-r))) = - φ (w (m*q+r)) := by
        linear_combination (-(φ (w (m*q+(m-r))))) * a1 - (φ (w (m*q+r))) * a2
      have hs : (-1 : ZMod m)^(m*q+(m-r)) = - (-1)^(m*q+r) := by
        have : Odd ((m*q+(m-r)) + (m*q+r)) := by
          rw [show (m*q+(m-r)) + (m*q+r) = 2*(m*q) + m by omega]
          exact (even_two_mul _).add_odd hodd
        have key : ∀ x y : ℕ, Odd (x+y) → (-1 : ZMod m)^x = - (-1)^y := by
          intro x y hxy
          have h2 : (-1 : ZMod m)^y * (-1)^y = 1 := by rw [← mul_pow]; simp
          have h3 := hxy.neg_one_pow (α := ZMod m)
          rw [pow_add] at h3
          linear_combination ((-1 : ZMod m)^y) * h3 - ((-1 : ZMod m)^x) * h2
        exact key _ _ this
      simp only [g, f, hiff, hiff2, if_neg h, map_mul, map_pow, map_neg, map_one]
      rw [hw, hs]; ring
  have e1 : ∑ r ∈ range m, g r = ∑ r ∈ range m, - g r := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
    have gen : ∀ F : ℕ → ZMod m, ∑ x ∈ range m, F x = ∑ x ∈ range n, F (x+1) + F 0 := by
      intro F
      rw [← sum_range_succ', ← hn]
    rw [gen g, gen (fun r => -g r), g0, neg_zero]
    congr 1
    rw [← sum_range_reflect (fun k => g (k+1))]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [← anti (r+1) (by omega) (by omega)]
    congr 1; omega
  rw [sum_neg_distrib] at e1
  have h2 : IsUnit (2 : ZMod m) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hodd)
  apply h2.mul_right_eq_zero.mp
  linear_combination e1

lemma choose_cong (M k q : ℕ) (h : p^k ∣ p*M) :
    (p:ℤ_[p])^k ∣ (((p*M+q).choose q : ℕ) : ℤ_[p]) - (((M+q/p).choose (q/p) : ℕ) : ℤ_[p]) := by
  have hp := hpf.out
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases hd : p ∣ q+1
    · obtain ⟨i, hi⟩ := hd
      rw [hi, Nat.mul_div_cancel_left i hp.pos, show p*M + p*i = p*(i+M) by ring, choose_eq,
        add_comm M i]
      rw [← mul_sub_one]
      exact (P_one i M k h).mul_left _
    · rw [Nat.succ_div_of_not_dvd hd]
      have h1 := Nat.add_one_mul_choose_eq (p*M+q) q
      have h2 := congrArg (fun x : ℕ => (x : ℤ_[p])) h1
      simp only [Nat.cast_mul] at h2
      rw [show p*M+q+1 = p*M+(q+1) by ring] at h2
      have hw := w_mul (p := p) (q+1) hd
      have e : (((p*M+(q+1)).choose (q+1) : ℕ) : ℤ_[p])
          = ((p*M+q).choose q : ℕ) + ((p*M : ℕ):ℤ_[p]) * ((w (q+1) : ℤ_[p]) * (((p*M+q).choose q : ℕ) : ℤ_[p])) := by
        rw [Nat.cast_add (p*M) (q+1)] at h2
        linear_combination (-(w (q+1) : ℤ_[p])) * h2 -
          ((((p*M+(q+1)).choose (q+1) : ℕ) : ℤ_[p]) - ((p*M+q).choose q : ℕ)) * hw
      rw [e, add_sub_right_comm]
      refine dvd_add ih (Dvd.dvd.mul_right ?_ _)
      exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) h

lemma sum_blocks {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m n : ℕ) :
    ∑ j ∈ range (m*n), g j = ∑ q ∈ range n, ∑ r ∈ range m, g (m*q+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

noncomputable def E (n k l : ℕ) : ℤ_[p] :=
  ∑ q ∈ range (n*p^(k-l)), (((n*p^(k-l)+q).choose q : ℕ) : ℤ_[p])^3 * B l q

lemma E_dvd (hp5 : 5 ≤ p) (n k d l : ℕ) (hl : 0 < l) (hd : l + d = k) :
    (p:ℤ_[p])^k ∣ E (p := p) n k l := by
  induction d generalizing l with
  | zero =>
    obtain rfl : l = k := by omega
    exact dvd_sum fun q _ => (B_dvd hp5 l q hl).mul_left _
  | succ d ih =>
    have h1 := ih (l+1) (by omega) (by omega)
    set M := n*p^(k-(l+1)) with hM
    have hpM : n*p^(k-l) = p*M := by
      rw [hM, show k - l = (k-(l+1)) + 1 by omega, pow_succ]; ring
    have h2 : E (p := p) n k (l+1) = ∑ q ∈ range (p*M),
        (((M+q/p).choose (q/p) : ℕ) : ℤ_[p])^3 * B l q := by
      rw [sum_blocks, E, ← hM]
      refine sum_congr rfl fun q _ => ?_
      have : B (p := p) (l+1) q = ∑ r ∈ range p, B l (p*q+r) := by
        unfold B
        rw [pow_succ, sum_blocks]
        refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
        congr 1; ring
      rw [this, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      rw [Nat.mul_add_div hpf.out.pos, Nat.div_eq_of_lt hr, add_zero]
    have h3 : (p:ℤ_[p])^k ∣ E (p := p) n k l - E n k (l+1) := by
      rw [h2, E, hpM, ← sum_sub_distrib]
      refine dvd_sum fun q _ => ?_
      rw [← sub_mul, show (p:ℤ_[p])^k = p^(k-l) * p^l by rw [← pow_add]; congr 1; omega]
      refine mul_dvd_mul ?_ (B_dvd hp5 l q hl)
      refine (choose_cong M (k-l) q ?_).trans (sub_dvd_pow_sub_pow _ _ 3)
      rw [← hpM]; exact dvd_mul_left _ _
    have := dvd_add h3 h1
    rwa [sub_add_cancel] at this

def bb (N j : ℕ) : ℤ :=
  (-1)^(N+j) * (((N+j-1).choose j : ℤ) + 2 * (if j = 0 then 0 else ((N+j-1).choose (j-1) : ℤ)))
    * ((N+j-1).choose j : ℤ)^2

lemma rel1 (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    j * (N+j-1).choose j = N * (N+j-1).choose (j-1) := by
  have h := Nat.choose_succ_right_eq (N+j-1) (j-1)
  rw [show j-1+1 = j by omega, show N+j-1-(j-1) = N by omega] at h
  rw [mul_comm, h, mul_comm]

lemma a_eq (N : ℕ) (hN : 0 < N) : OeisA361884.a N = ∑ j ∈ range (N+1), bb N j := by
  unfold OeisA361884.a
  apply Int.ediv_eq_of_eq_mul_left (by exact_mod_cast hN.ne')
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold bb
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [if_neg hj.ne']
    have h := congrArg (fun x : ℕ => (x : ℤ)) (rel1 N j hN hj)
    push_cast at h ⊢
    linear_combination (2 * (-1:ℤ)^(N+j) * ((N+j-1).choose j : ℤ)^2) * h

lemma main (hp5 : 5 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (p:ℤ_[p])^(3*k) ∣ ((OeisA361884.a (n*p^k) - OeisA361884.a (n*p^(k-1)) : ℤ) : ℤ_[p]) := by
  have hp := hpf.out
  set M := n*p^(k-1) with hM
  have hM0 : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hN : n*p^k = p*M := by
    rw [hM, show p^k = p^(k-1) * p by rw [← pow_succ]; congr 1; omega]; ring
  have hN0 : 0 < p*M := Nat.mul_pos hp.pos hM0
  rw [hN, a_eq _ hN0, a_eq _ hM0]
  have split : ∑ j ∈ range (p*M+1), bb (p*M) j
      = (∑ i ∈ range (M+1), bb (p*M) (p*i)) + ∑ j ∈ (range (p*M)).filter (fun j => ¬ p ∣ j), bb (p*M) j := by
    rw [← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j)]
    congr 1
    · symm
      refine sum_nbij (fun i => p*i) (fun i hi => ?_) (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)
        (fun j hj => ?_) (fun _ _ => rfl)
      · simp only [mem_range] at hi
        simp only [mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega)), dvd_mul_right _ _⟩
      · simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj
        obtain ⟨h1, i, rfl⟩ := hj
        refine ⟨i, ?_, rfl⟩
        have : i ≤ M := Nat.le_of_mul_le_mul_left (by omega) hp.pos
        simpa using Nat.lt_succ_of_le this
    · rw [range_add_one, filter_insert, if_neg (by simp)]
  rw [split, add_sub_right_comm, ← sum_sub_distrib, Int.cast_add, Int.cast_sum, Int.cast_sum]
  refine dvd_add (dvd_sum fun i _ => ?_) ?_
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : (-1:ℤ)^(p*M) = (-1)^M := by
        rw [pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
      simp [bb, this]
    · set t := (M+i-1).choose i with ht
      set c := (M+i-1).choose (i-1) with hc
      set T := (p*M+p*i-1).choose (p*i) with hT
      set C := (p*M+p*i-1).choose (p*i-1) with hC
      have hpi : 0 < p*i := Nat.mul_pos hp.pos hi
      have r1 : i * t = M * c := rel1 M i hM0 hi
      have r2 : i * T = M * C := by
        have := rel1 (p*M) (p*i) hN0 hpi
        rw [mul_assoc, mul_assoc] at this
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      have pas : ∀ N j : ℕ, 0 < N → 0 < j → (N+j).choose j = (N+j-1).choose (j-1) + (N+j-1).choose j := by
        intro N j hN hj
        have := Nat.choose_succ_succ (N+j-1) (j-1)
        simp only [Nat.succ_eq_add_one] at this
        rwa [show N+j-1+1 = N+j by omega, show j-1+1 = j by omega] at this
      have s1 : (M+i).choose i = c + t := pas M i hM0 hi
      have s2 : (p*M+p*i).choose (p*i) = C + T := pas (p*M) (p*i) hN0 hpi
      have ce := choose_eq (p := p) i M
      rw [show p*(i+M) = p*M+p*i by ring, add_comm i M, s2, s1] at ce
      push_cast at ce
      have r1' := congrArg (fun x : ℕ => (x : ℤ_[p])) r1
      have r2' := congrArg (fun x : ℕ => (x : ℤ_[p])) r2
      push_cast at r1' r2'
      have hMi : ((M:ℤ_[p]) + i) ≠ 0 := by
        have : M + i ≠ 0 := by omega
        exact_mod_cast this
      have hi0 : (i:ℤ_[p]) ≠ 0 := by exact_mod_cast hi.ne'
      have eC : (C:ℤ_[p]) = P (p := p) i M * (c:ℤ_[p]) := by
        apply mul_right_cancel₀ hMi
        linear_combination (i:ℤ_[p]) * ce - r2' + (P (p := p) i M) * r1'
      have eT : (T:ℤ_[p]) = P (p := p) i M * (t:ℤ_[p]) := by
        apply mul_left_cancel₀ hi0
        linear_combination r2' + (M:ℤ_[p]) * eC - (P (p := p) i M) * r1'
      have sgn : (-1:ℤ_[p])^(p*M+p*i) = (-1)^(M+i) := by
        rw [← mul_add, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
      have diff : ((bb (p*M) (p*i) - bb M i : ℤ) : ℤ_[p])
          = ((-1)^(M+i) * ((t:ℤ_[p]) + 2*(c:ℤ_[p]))) * ((t:ℤ_[p])^2 * ((P (p := p) i M)^3 - 1)) := by
        unfold bb
        rw [if_neg hpi.ne', if_neg hi.ne', ← ht, ← hc, ← hT, ← hC]
        push_cast
        rw [sgn, eC, eT]; ring
      rw [diff]
      refine Dvd.dvd.mul_left ?_ _
      have cube : P (p := p) i M - 1 ∣ (P i M)^3 - 1 := by
        simpa using sub_dvd_pow_sub_pow (P (p := p) i M) 1 3
      have hMd : p^(k-1) ∣ M := dvd_mul_left _ _
      by_cases hcase : p^k ∣ i
      · have hk1 : p^(k-1+1) ∣ i := by rwa [show k-1+1 = k by omega]
        have j1 := jac hp5 M i (k-1) (k-1+1) hMd hk1 (by omega)
        have : P (p := p) M i = P i M ∨ True := Or.inr trivial
        have sym : P (p := p) M i = P i M := by
          have c1 := choose_eq (p := p) M i
          have c2 := choose_eq (p := p) i M
          have e1 : (p*(M+i)).choose (p*M) = (p*(i+M)).choose (p*i) := by
            rw [add_comm i M, Nat.mul_add]; exact Nat.choose_symm_add
          have e2 : (M+i).choose M = (i+M).choose i := by
            rw [add_comm i M]; exact Nat.choose_symm_add
          rw [e1, e2, c2] at c1
          have hne : (((i+M).choose i : ℕ) : ℤ_[p]) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega : i ≤ i+M)).ne'
          exact (mul_left_cancel₀ hne c1).symm
        rw [sym] at j1
        exact (((pow_dvd_pow _ (by omega)).trans j1).trans cube).mul_left _
      · have hfin : FiniteMultiplicity p i := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hi⟩
        obtain ⟨v, i', hi', hv⟩ : ∃ v i', i = p^v * i' ∧ ¬ p ∣ i' := by
          obtain ⟨i', h1, h2⟩ := hfin.exists_eq_pow_mul_and_not_dvd
          exact ⟨_, i', h1, h2⟩
        have hvk : v < k := by
          by_contra h
          exact hcase (hi' ▸ (pow_dvd_pow p (by omega)).mul_right _)
        have j1 := jac hp5 i M v (k-1) ⟨i', hi'⟩ hMd (by omega)
        have ht' : p^(k-1-v) ∣ t := by
          have h1 : p^(k-1) ∣ i * t := r1 ▸ hMd.mul_right c
          rw [hi', mul_assoc, show p^(k-1) = p^v * p^(k-1-v) by rw [← pow_add]; congr 1; omega] at h1
          have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) h1
          exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hv)).dvd_of_dvd_mul_left h2
        have htZ : (p:ℤ_[p])^(k-1-v) ∣ (t:ℤ_[p]) := by
          exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) ht'
        have := mul_dvd_mul (pow_dvd_pow_of_dvd htZ 2) (j1.trans cube)
        rw [← pow_mul, ← pow_add] at this
        exact (pow_dvd_pow _ (by omega)).trans this
  · set F := (range (p*M)).filter (fun j => ¬ p ∣ j) with hF
    set c : ℕ → ℤ_[p] := fun j => (((p*M+j-1).choose (j-1) : ℕ) : ℤ_[p]) with hc
    have hNk : (p:ℤ_[p])^k ∣ ((p*M : ℕ) : ℤ_[p]) := by
      have : p^k ∣ p*M := hN ▸ dvd_mul_left _ _
      exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) this
    have term : ∀ j ∈ F, ((bb (p*M) j : ℤ) : ℤ_[p])
        = (-1)^(p*M) * ((p*M : ℕ) : ℤ_[p])^2 * (2 * (f j * c j^3)
            + ((p*M : ℕ) : ℤ_[p]) * (f j * w j * c j^3)) := by
      intro j hj
      rw [hF, mem_filter] at hj
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hj.2 (h ▸ dvd_zero p)
      have r := congrArg (fun x : ℕ => (x : ℤ_[p])) (rel1 (p*M) j hN0 hj0)
      simp only [Nat.cast_mul (m := j), Nat.cast_mul (m := p*M)] at r
      have hw := w_mul (p := p) j hj.2
      have et : (((p*M+j-1).choose j : ℕ) : ℤ_[p]) = ((p*M : ℕ) : ℤ_[p]) * w j * c j := by
        simp only [hc]
        linear_combination (w j : ℤ_[p]) * r - (((p*M+j-1).choose j : ℕ) : ℤ_[p]) * hw
      unfold bb f
      rw [if_neg hj0.ne', if_neg hj.2]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, Int.cast_ofNat]
      rw [et, pow_add]
      simp only [hc]
      ring
    rw [sum_congr rfl term, ← mul_sum, show 3*k = k*2 + k by omega, pow_add, pow_mul]
    refine mul_dvd_mul (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hNk 2) _) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine dvd_add (Dvd.dvd.mul_left ?_ _) (hNk.mul_right _)
    have h1 : (p:ℤ_[p])^k ∣ E (p := p) n k 1 := E_dvd hp5 n k (k-1) 1 one_pos (by omega)
    have h2 : E (p := p) n k 1 = ∑ j ∈ F, f j * (((M+j/p).choose (j/p) : ℕ) : ℤ_[p])^3 := by
      rw [hF, sum_filter_of_ne, sum_blocks, E, ← hM]
      · refine sum_congr rfl fun q _ => ?_
        unfold B
        rw [pow_one, mul_sum]
        refine sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero, mul_comm]
      · intro j _ h hd
        apply h
        simp [f, hd]
    have h3 : (p:ℤ_[p])^k ∣ ∑ j ∈ F, f j * c j^3 - E (p := p) n k 1 := by
      rw [h2, ← sum_sub_distrib]
      refine dvd_sum fun j hj => ?_
      rw [← mul_sub]
      refine Dvd.dvd.mul_left ?_ _
      rw [hF, mem_filter] at hj
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hj.2 (h ▸ dvd_zero p)
      have hdiv : (j-1)/p = j/p := by
        have := Nat.succ_div_of_not_dvd (a := j-1) (b := p) (by rw [show j-1+1 = j by omega]; exact hj.2)
        rw [show j-1+1 = j by omega] at this
        exact this.symm
      have := choose_cong (p := p) M k (j-1) (hN ▸ dvd_mul_left _ _)
      rw [hdiv, show p*M+(j-1) = p*M+j-1 by omega] at this
      exact this.trans (sub_dvd_pow_sub_pow _ _ 3)
    have := dvd_add h3 h1
    rwa [sub_add_cancel] at this

end Sol

public theorem solution : type_of% @_root_.OeisA361884.a_mul_prime_pow := by
  intro p n k hp hp5 hn hk
  haveI : Fact p.Prime := ⟨hp⟩
  have h := Sol.main (p := p) hp5 n k hn hk
  rw [Int.modEq_iff_dvd]
  have h2 : (p:ℤ)^(3*k) ∣ OeisA361884.a (n*p^k) - OeisA361884.a (n*p^(k-1)) := by
    rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
    exact h
  exact (dvd_sub_comm).mp h2
