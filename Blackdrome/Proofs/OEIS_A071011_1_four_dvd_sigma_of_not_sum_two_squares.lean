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

public import Blackdrome.Statements.OEIS_A071011_1
import Blackdrome.Statements.OEIS_A071011_1

open ArithmeticFunction in
public theorem solution : type_of% @_root_.OeisA071011.four_dvd_sigma_of_not_sum_two_squares := by
  intro m hm h
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨q, hq, hq4, hodd⟩ := h
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  rw [Nat.not_even_iff_odd] at hodd
  have hm0 : m ≠ 0 := hm.ne'
  set e := padicValNat q m with he
  have hfac : m.factorization q = e := Nat.factorization_def m hqp
  have hsplit : q ^ e * (m / q ^ e) = m := by
    rw [← hfac]; exact Nat.ordProj_mul_ordCompl_eq_self m q
  have hcop : Nat.Coprime (q ^ e) (m / q ^ e) := by
    rw [← hfac]
    exact Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hqp hm0)
  have hsig : ∀ n, OeisA071011.sigma n = ArithmeticFunction.sigma 1 n := by
    intro n
    rw [sigma_one_apply]; rfl
  have key : 4 ∣ ArithmeticFunction.sigma 1 (q ^ e) := by
    rw [sigma_one_apply_prime_pow hqp]
    obtain ⟨k, hk⟩ := hodd
    have : ∀ k, 4 ∣ ∑ i ∈ Finset.range (2 * k + 1 + 1), q ^ i := by
      intro k
      induction k with
      | zero =>
        simp [Finset.sum_range_succ]
        omega
      | succ n ih =>
        have e2 : 2 * (n + 1) + 1 + 1 = (2 * n + 1 + 1) + 1 + 1 := by ring
        rw [e2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        refine dvd_add ih ?_
        have : q ^ (2 * n + 1 + 1) + q ^ (2 * n + 1 + 1 + 1) = q ^ (2 * n + 2) * (1 + q) := by ring
        rw [this]
        exact Dvd.dvd.mul_left (by omega) _
    rw [hk]
    exact this k
  rw [hsig, ← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact Dvd.dvd.mul_right key _
