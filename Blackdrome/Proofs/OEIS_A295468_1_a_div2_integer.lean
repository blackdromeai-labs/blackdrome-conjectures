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

public import Blackdrome.Statements.OEIS_A295468_1
import Blackdrome.Statements.OEIS_A295468_1

open Nat OeisA295468

lemma fac_fact (p : ℕ) (hp : p.Prime) (x B : ℕ) (h : x < B) :
    (x !).factorization p = ∑ i ∈ Finset.Ico 1 B, x / p ^ i :=
  Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self p x) h)

lemma even_dvd (m : ℕ) :
    (15*m)! * (10*m)! * (8*m)! * (6*m)! * m ! ∣ (30*m)! * (5*m)! * (3*m)! * (2*m)! := by
  have h1 : (15*m)! * (10*m)! * (8*m)! * (6*m)! * m ! ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  have h2 : (30*m)! * (5*m)! * (3*m)! * (2*m)! ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  rw [← Nat.factorization_prime_le_iff_dvd h1 h2]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, or_self,
    not_false_eq_true, Finsupp.coe_add, Pi.add_apply]
  set B := 30*m+1 with hB
  rw [fac_fact p hp (15*m) B (by omega), fac_fact p hp (10*m) B (by omega),
    fac_fact p hp (8*m) B (by omega), fac_fact p hp (6*m) B (by omega),
    fac_fact p hp m B (by omega), fac_fact p hp (30*m) B (by omega),
    fac_fact p hp (5*m) B (by omega), fac_fact p hp (3*m) B (by omega),
    fac_fact p hp (2*m) B (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hq : 0 < p ^ i := pow_pos hp.pos i
  generalize p ^ i = q at hq ⊢
  have key : ∀ k d : ℕ, k * d = 120 → k * m / q = (120 * m / q) / d := by
    intro k d hkd
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hkd)
    rw [Nat.div_div_eq_div_mul, ← hkd, show k * d * m = (k * m) * d by ring,
      Nat.mul_div_mul_right _ _ hd]
  have e1 : m / q = (120 * m / q) / 120 := by simpa using key 1 120 rfl
  rw [key 15 8 rfl, key 10 12 rfl, key 8 15 rfl, key 6 20 rfl, e1, key 30 4 rfl,
    key 5 24 rfl, key 3 40 rfl, key 2 60 rfl]
  generalize 120 * m / q = j
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 120 ∧ j = 120 * a + b :=
    ⟨j / 120, j % 120, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 120).symm⟩
  have fin : ∀ b < 120, b/8 + b/12 + b/15 + b/20 + b/120 ≤ b/4 + b/24 + b/40 + b/60 := by
    decide
  have := fin b hb
  omega

lemma odd_dvd (m : ℕ) :
    (8*m+4)! * (5*m+2)! * (3*m+1)! ∣ (15*m+7)! * m ! := by
  have h1 : (8*m+4)! * (5*m+2)! * (3*m+1)! ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  have h2 : (15*m+7)! * m ! ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  rw [← Nat.factorization_prime_le_iff_dvd h1 h2]
  intro p hp
  simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, or_self,
    not_false_eq_true, Finsupp.coe_add, Pi.add_apply]
  set B := 15*m+8 with hB
  rw [fac_fact p hp (8*m+4) B (by omega), fac_fact p hp (5*m+2) B (by omega),
    fac_fact p hp (3*m+1) B (by omega), fac_fact p hp (15*m+7) B (by omega),
    fac_fact p hp m B (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hq : 0 < p ^ i := pow_pos hp.pos i
  generalize p ^ i = q at hq ⊢
  have key : ∀ x k d : ℕ, k * d = 120 → x = k * (2*m+1) / 2 →
      x / q = (60 * (2*m+1) / q) / d := by
    intro x k d hkd hx
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hkd)
    rw [hx, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      show 60 * (2*m+1) = (k * (2*m+1)) * d / 2 by
        rw [show k * (2*m+1) * d = (k * d) * (2*m+1) by ring, hkd]; omega]
    rw [Nat.div_div_eq_div_mul, show 2 * (q * d) = (2 * q) * d by ring,
      Nat.mul_div_mul_right _ _ hd]
  rw [key (8*m+4) 8 15 rfl (by omega), key (5*m+2) 5 24 rfl (by omega),
    key (3*m+1) 3 40 rfl (by omega), key (15*m+7) 15 8 rfl (by omega),
    key m 1 120 rfl (by omega)]
  generalize 60 * (2*m+1) / q = j
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 120 ∧ j = 120 * a + b :=
    ⟨j / 120, j % 120, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 120).symm⟩
  have fin : ∀ b < 120, b/15 + b/24 + b/40 ≤ b/8 + b/120 := by
    decide
  have := fin b hb
  omega

lemma fact_nat (k : ℕ) : fact (k : ℝ) = (k ! : ℝ) := by
  unfold fact
  exact Real.Gamma_nat_eq_factorial k

lemma fact_half (k : ℕ) :
    fact ((k : ℝ) + 1/2) = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*k+1) * (k ! : ℝ)) := by
  have h := Real.Gamma_mul_Gamma_add_half ((k:ℝ)+1)
  have e1 : Real.Gamma ((k:ℝ)+1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k
  have e2 : Real.Gamma (2 * ((k:ℝ)+1)) = ((2*k+1)! : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial (2*k+1)]
    congr 1
    push_cast; ring
  have e3 : (2:ℝ) ^ (1 - 2 * ((k:ℝ)+1)) = (2^(2*k+1) : ℝ)⁻¹ := by
    rw [show (1 - 2 * ((k:ℝ)+1)) = -((2*k+1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [e1, e2, e3] at h
  have hk : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold fact
  rw [show (k:ℝ) + 1/2 + 1 = (k:ℝ) + 1 + 1/2 by ring, eq_div_iff (by positivity)]
  have h2 : (2:ℝ)^(2*k+1) ≠ 0 := by positivity
  generalize Real.Gamma ((k:ℝ) + 1 + 1/2) = G at h ⊢
  rw [show G * (2^(2*k+1) * (k ! : ℝ)) = ((k ! : ℝ) * G) * 2^(2*k+1) by ring, h]
  field_simp

public theorem solution : type_of% @_root_.OeisA295468.a_div2_integer := by
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨c, hc⟩ := even_dvd m
    refine ⟨(c : ℤ), ?_⟩
    rw [show 15*((2*m : ℕ):ℝ) = ((30*m : ℕ) : ℝ) by push_cast; ring,
      show 5*((2*m : ℕ):ℝ)/2 = ((5*m : ℕ) : ℝ) by push_cast; ring,
      show 3*((2*m : ℕ):ℝ)/2 = ((3*m : ℕ) : ℝ) by push_cast; ring,
      show ((30*m : ℕ) : ℝ)/2 = ((15*m : ℕ) : ℝ) by push_cast; ring,
      show 5*((2*m : ℕ):ℝ) = ((10*m : ℕ) : ℝ) by push_cast; ring,
      show 4*((2*m : ℕ):ℝ) = ((8*m : ℕ) : ℝ) by push_cast; ring,
      show 3*((2*m : ℕ):ℝ) = ((6*m : ℕ) : ℝ) by push_cast; ring,
      show ((2*m : ℕ):ℝ)/2 = ((m : ℕ) : ℝ) by push_cast; ring]
    simp only [fact_nat]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun x : ℕ => (x : ℝ)) hc
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨c, hc⟩ := odd_dvd m
    refine ⟨((2^(8*(2*m+1)) * c : ℕ) : ℤ), ?_⟩
    rw [show 15*((2*m+1 : ℕ):ℝ)/2 = ((15*m+7 : ℕ) : ℝ) + 1/2 by push_cast; ring,
      show 5*((2*m+1 : ℕ):ℝ)/2 = ((5*m+2 : ℕ) : ℝ) + 1/2 by push_cast; ring,
      show 3*((2*m+1 : ℕ):ℝ)/2 = ((3*m+1 : ℕ) : ℝ) + 1/2 by push_cast; ring,
      show ((2*m+1 : ℕ):ℝ)/2 = ((m : ℕ) : ℝ) + 1/2 by push_cast; ring,
      show 15*((2*m+1 : ℕ):ℝ) = ((2*(15*m+7)+1 : ℕ) : ℝ) by push_cast; ring,
      show 5*((2*m+1 : ℕ):ℝ) = ((2*(5*m+2)+1 : ℕ) : ℝ) by push_cast; ring,
      show 4*((2*m+1 : ℕ):ℝ) = ((8*m+4 : ℕ) : ℝ) by push_cast; ring,
      show 3*((2*m+1 : ℕ):ℝ) = ((2*(3*m+1)+1 : ℕ) : ℝ) by push_cast; ring]
    simp only [fact_half]
    simp only [fact_nat]
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    have hpow : (2:ℝ)^(8*(2*m+1)) * 2^(2*(5*m+2)+1) * 2^(2*(3*m+1)+1)
        = 2^(2*(15*m+7)+1) * 2^(2*m+1) := by
      simp only [← pow_add]
      congr 1
      omega
    have hc' := congrArg (fun x : ℕ => (x : ℝ)) hc
    push_cast at hc'
    have hcast : (((2^(8*(2*m+1)) * c : ℕ) : ℤ) : ℝ) = (2:ℝ)^(8*(2*m+1)) * c := by
      push_cast; ring
    have key : ∀ A C D E G M F15 F5 F3 s P15 P5 P3 P1 Q c : ℝ, A ≠ 0 → C ≠ 0 → D ≠ 0 → E ≠ 0 →
        G ≠ 0 → M ≠ 0 → F15 ≠ 0 → F5 ≠ 0 → F3 ≠ 0 → s ≠ 0 → P15 ≠ 0 → P5 ≠ 0 → P3 ≠ 0 → P1 ≠ 0 →
        Q * P5 * P3 = P15 * P1 → G * F5 * F3 * c = F15 * M →
        A * (C*s/(P5*F5)) * (D*s/(P3*F3)) * E / (A*s/(P15*F15) * C * G * D * (E*s/(P1*M))) = Q*c := by
      intro A C D E G M F15 F5 F3 s P15 P5 P3 P1 Q c _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hF
      have e1 : c = F15 * M / (G * F5 * F3) := by
        rw [eq_div_iff (by simp [*])]; linear_combination hF
      have e2 : Q = P15 * P1 / (P5 * P3) := by
        rw [eq_div_iff (by simp [*])]; linear_combination hP
      rw [e1, e2]
      field_simp
    rw [hcast]
    have nz : ∀ k : ℕ, (k ! : ℝ) ≠ 0 := fun k => by exact_mod_cast Nat.factorial_ne_zero k
    have tz : ∀ k : ℕ, (2:ℝ)^k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
    exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (nz _) (nz _) (nz _) (nz _) (nz _) (nz _) (nz _) (nz _)
      (nz _) hpi (tz _) (tz _) (tz _) (tz _) hpow hc'.symm
