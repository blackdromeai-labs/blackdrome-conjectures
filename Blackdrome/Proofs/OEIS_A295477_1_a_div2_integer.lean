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
import Blackdrome.Statements.OEIS_A295477_1

open Nat

namespace BdrA295477

lemma floor_term (n q c d a : ℕ) (hq : 0 < q) (hd : 0 < d) (h : c * d = a) :
    c * n / q = a * n / q / d := by
  rw [Nat.div_div_eq_div_mul, ← h, show c * d * n = c * n * d by ring,
    Nat.mul_div_mul_right _ _ hd]

lemma half_floor (m q : ℕ) (hq : 0 < q) : (2 * m + 1) / (2 * q) = m / q := by
  rw [← Nat.div_div_eq_div_mul, show (2 * m + 1) / 2 = m by omega]

lemma ineq_even (k q : ℕ) (hq : 0 < q) :
    12 * k / q + 8 * k / q + 5 * k / q ≤ 24 * k / q + k / q := by
  rw [floor_term k q 12 10 120 hq (by norm_num) (by norm_num),
    floor_term k q 8 15 120 hq (by norm_num) (by norm_num),
    floor_term k q 5 24 120 hq (by norm_num) (by norm_num),
    floor_term k q 24 5 120 hq (by norm_num) (by norm_num),
    show k / q = 1 * k / q by rw [one_mul],
    floor_term k q 1 120 120 hq (by norm_num) (by norm_num)]
  omega

lemma lan_odd (t : ℕ) : t / 10 + t / 15 + t / 12 + t / 120 ≤ t / 5 + t / 60 + t / 24 := by
  have h := Nat.div_add_mod t 120
  have hr := Nat.mod_lt t (show 120 > 0 by norm_num)
  generalize t / 120 = a at h
  generalize t % 120 = r at h hr
  subst h
  interval_cases r <;> omega

lemma ineq_odd (k q : ℕ) (hq : 0 < q) :
    6 * (2 * k + 1) / q + 4 * (2 * k + 1) / q + 5 * (2 * k + 1) / q + k / q ≤
      12 * (2 * k + 1) / q + (2 * k + 1) / q + (5 * k + 2) / q := by
  set n := 2 * k + 1 with hn
  have h1 : k / q = 1 * n / (2 * q) := by rw [one_mul, hn, half_floor k q hq]
  have h2 : (5 * k + 2) / q = 5 * n / (2 * q) := by
    rw [show 5 * n = 2 * (5 * k + 2) + 1 by omega, half_floor _ q hq]
  have hq2 : 0 < 2 * q := by omega
  rw [h1, h2, show n / q = 2 * n / (2 * q) by
      rw [Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)],
    show 6 * n / q = 12 * n / (2 * q) by
      rw [show 12 * n = 2 * (6 * n) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)],
    show 4 * n / q = 8 * n / (2 * q) by
      rw [show 8 * n = 2 * (4 * n) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)],
    show 5 * n / q = 10 * n / (2 * q) by
      rw [show 10 * n = 2 * (5 * n) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)],
    show 12 * n / q = 24 * n / (2 * q) by
      rw [show 24 * n = 2 * (12 * n) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)],
    floor_term n (2*q) 12 10 120 hq2 (by norm_num) (by norm_num),
    floor_term n (2*q) 8 15 120 hq2 (by norm_num) (by norm_num),
    floor_term n (2*q) 10 12 120 hq2 (by norm_num) (by norm_num),
    floor_term n (2*q) 1 120 120 hq2 (by norm_num) (by norm_num),
    floor_term n (2*q) 24 5 120 hq2 (by norm_num) (by norm_num),
    floor_term n (2*q) 2 60 120 hq2 (by norm_num) (by norm_num),
    floor_term n (2*q) 5 24 120 hq2 (by norm_num) (by norm_num)]
  have := lan_odd (120 * n / (2 * q))
  omega

lemma legendre {p : ℕ} (hp : p.Prime) (m B : ℕ) (hB : m ≤ B) :
    (m)!.factorization p = ∑ i ∈ Finset.Ico 1 (B + 1), m / p ^ i :=
  factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self p m) (by omega))

lemma dvd_even (k : ℕ) : (12 * k)! * (8 * k)! * (5 * k)! ∣ (24 * k)! * k ! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, or_self,
      not_false_eq_true, Finsupp.coe_add, Pi.add_apply]
    rw [legendre hp (12 * k) (24 * k) (by omega), legendre hp (8 * k) (24 * k) (by omega),
      legendre hp (5 * k) (24 * k) (by omega), legendre hp (24 * k) (24 * k) le_rfl,
      legendre hp k (24 * k) (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact ineq_even k (p ^ i) (pow_pos hp.pos i)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (6 * (2 * k + 1))! * (4 * (2 * k + 1))! * (5 * (2 * k + 1))! * k ! ∣
      (12 * (2 * k + 1))! * (2 * k + 1)! * (5 * k + 2)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, or_self,
      not_false_eq_true, Finsupp.coe_add, Pi.add_apply]
    set B := 12 * (2 * k + 1)
    rw [legendre hp (6 * (2 * k + 1)) B (by omega), legendre hp (4 * (2 * k + 1)) B (by omega),
      legendre hp (5 * (2 * k + 1)) B (by omega), legendre hp k B (by omega),
      legendre hp B B le_rfl, legendre hp (2 * k + 1) B (by omega),
      legendre hp (5 * k + 2) B (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact ineq_odd k (p ^ i) (pow_pos hp.pos i)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma fact_nat (m : ℕ) : OeisA295477.fact (m : ℝ) = (m ! : ℝ) := by
  unfold OeisA295477.fact
  exact Real.Gamma_nat_eq_factorial m

lemma odd_fact (j : ℕ) : ((2 * j + 1)! : ℝ) = ((2 * j + 1)‼ : ℝ) * 2 ^ j * (j ! : ℝ) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  push_cast
  ring

lemma fact_half (j : ℕ) :
    OeisA295477.fact ((2 * j + 1 : ℕ) / 2 : ℝ) = ((2 * j + 1)‼ : ℝ) * √Real.pi / 2 ^ (j + 1) := by
  unfold OeisA295477.fact
  rw [← Real.Gamma_nat_add_one_add_half j]
  congr 1
  push_cast
  ring

end BdrA295477

open BdrA295477 in
theorem solution : type_of% @_root_.OeisA295477.a_div2_integer := by
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨c, hc⟩ := dvd_even k
    refine ⟨c, ?_⟩
    have e1 : 12 * ((2 * k : ℕ) : ℝ) = ((24 * k : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * k : ℕ) : ℝ) / 2 = ((k : ℕ) : ℝ) := by push_cast; ring
    have e3 : 6 * ((2 * k : ℕ) : ℝ) = ((12 * k : ℕ) : ℝ) := by push_cast; ring
    have e4 : 4 * ((2 * k : ℕ) : ℝ) = ((8 * k : ℕ) : ℝ) := by push_cast; ring
    have e5 : 5 * ((2 * k : ℕ) : ℝ) / 2 = ((5 * k : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, e3, e4, e5, fact_nat, fact_nat, fact_nat, fact_nat, fact_nat]
    have hc' : ((24 * k)! : ℝ) * (k ! : ℝ) = ((12 * k)! : ℝ) * ((8 * k)! : ℝ) * ((5 * k)! : ℝ) * c := by
      exact_mod_cast hc
    rw [hc']
    push_cast
    field_simp
  · obtain ⟨c, hc⟩ := dvd_odd k
    refine ⟨2 ^ (8 * k + 4) * c, ?_⟩
    have e1 : 12 * (((2 * k + 1 : ℕ)) : ℝ) = ((12 * (2 * k + 1) : ℕ) : ℝ) := by push_cast; ring
    have e3 : 6 * (((2 * k + 1 : ℕ)) : ℝ) = ((6 * (2 * k + 1) : ℕ) : ℝ) := by push_cast; ring
    have e4 : 4 * (((2 * k + 1 : ℕ)) : ℝ) = ((8 * k + 4 : ℕ) : ℝ) := by push_cast; ring
    have e5 : 5 * (((2 * k + 1 : ℕ)) : ℝ) / 2 = ((2 * (5 * k + 2) + 1 : ℕ) : ℝ) / 2 := by
      push_cast; ring
    rw [e1, e3, e4, e5, fact_nat, fact_nat, fact_nat, fact_half, fact_half]
    have h5 : 5 * (2 * k + 1) = 2 * (5 * k + 2) + 1 := by omega
    have h4 : 4 * (2 * k + 1) = 8 * k + 4 := by omega
    rw [h5, h4] at hc
    have hc' : ((12 * (2 * k + 1))! : ℝ) * ((2 * k + 1)! : ℝ) * ((5 * k + 2)! : ℝ) =
        ((6 * (2 * k + 1))! : ℝ) * ((8 * k + 4)! : ℝ) * ((2 * (5 * k + 2) + 1)! : ℝ) * (k ! : ℝ) * c := by
      exact_mod_cast hc
    rw [odd_fact, odd_fact] at hc'
    have hpi : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hd1 : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    have hd2 : (0 : ℝ) < ((2 * (5 * k + 2) + 1)‼ : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    have hf1 : (0 : ℝ) < ((6 * (2 * k + 1))! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < ((8 * k + 4)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf3 : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf4 : (0 : ℝ) < ((5 * k + 2)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hP : (0 : ℝ) < 2 ^ k := by positivity
    have key : ((12 * (2 * k + 1))! : ℝ) * ((2 * k + 1)‼ : ℝ) * 2 ^ k =
        ((6 * (2 * k + 1))! : ℝ) * ((8 * k + 4)! : ℝ) * ((2 * (5 * k + 2) + 1)‼ : ℝ) *
          2 ^ (5 * k + 2) * c := by
      apply mul_right_cancel₀ (ne_of_gt (mul_pos hf3 hf4))
      linear_combination hc'
    push_cast
    simp only [show (2:ℝ) ^ (5 * k + 2) = (2 ^ k) ^ 5 * 4 by ring,
      show (2:ℝ) ^ (k + 1) = 2 ^ k * 2 by ring, show (2:ℝ) ^ (5 * k + 2 + 1) = (2 ^ k) ^ 5 * 8 by ring,
      show (2:ℝ) ^ (8 * k + 4) = (2 ^ k) ^ 8 * 16 by ring] at key ⊢
    generalize ((12 * (2 * k + 1))! : ℝ) = A at key ⊢
    generalize ((2 * k + 1)‼ : ℝ) = D1 at key hd1 ⊢
    generalize ((6 * (2 * k + 1))! : ℝ) = F1 at key hf1 ⊢
    generalize ((8 * k + 4)! : ℝ) = F2 at key hf2 ⊢
    generalize ((2 * (5 * k + 2) + 1)‼ : ℝ) = D2 at key hd2 ⊢
    generalize (2 : ℝ) ^ k = P at key hP ⊢
    have hAD : A * D1 = F1 * F2 * D2 * P ^ 4 * 4 * c := by
      apply mul_right_cancel₀ hP.ne'
      linear_combination key
    rw [show A * (D1 * √Real.pi / (P * 2)) = (A * D1) * √Real.pi / (P * 2) by ring, hAD]
    field_simp
    ring
