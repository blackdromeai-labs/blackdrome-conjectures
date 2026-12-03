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
import Blackdrome.Statements.OEIS_A056789_1

namespace BdrA056789

open Finset

lemma gauss (N : ℕ) : 2 * ∑ k ∈ Icc 1 N, k = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

lemma filter_dvd_eq (p M : ℕ) (hp : 0 < p) :
    (Icc 1 (p * M)).filter (fun k => p ∣ k) = (Icc 1 M).image (fun c => p * c) := by
  ext k
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, c, rfl⟩
    refine ⟨c, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at h1
      · exact h
    · exact Nat.le_of_mul_le_mul_left h2 hp
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p c⟩
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

lemma inj {M : ℕ} (p : ℕ) (hp : 0 < p) : Set.InjOn (fun c => p * c) ↑(Icc 1 M) := by
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

lemma step (p n : ℕ) (hp : p.Prime) :
    OeisA056789.a (p ^ (n + 1)) = OeisA056789.a (p ^ n) +
      p ^ (n + 1) * ∑ k ∈ (Icc 1 (p * p ^ n)).filter (fun k => ¬ p ∣ k), k := by
  have hp0 : 0 < p := hp.pos
  unfold OeisA056789.a
  rw [pow_succ', ← Finset.sum_filter_add_sum_filter_not _ (fun k => p ∣ k),
    filter_dvd_eq p _ hp0, Finset.sum_image (inj p hp0), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro c _
    rw [Nat.lcm_mul_left, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hp0]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [mem_filter] at hk
    have hc : Nat.Coprime k (p * p ^ n) := by
      rw [← pow_succ']
      exact Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk.2))
    rw [hc.gcd_eq_one, hc.lcm_eq_mul, Nat.div_one, mul_comm]

lemma split_sum (p M : ℕ) (hp : 0 < p) :
    ∑ k ∈ (Icc 1 (p * M)).filter (fun k => ¬ p ∣ k), k + p * ∑ k ∈ Icc 1 M, k
      = ∑ k ∈ Icc 1 (p * M), k := by
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (p * M)) (fun k => p ∣ k) (fun k => k)]
  rw [add_comm, filter_dvd_eq p M hp, Finset.sum_image (inj p hp), Finset.mul_sum]

lemma closed (p n : ℕ) (hp : p.Prime) :
    (OeisA056789.a (p ^ n) : ℚ) = 1 + (1 / 2) * ((p : ℚ) - 1) * (p : ℚ) ^ 2 * ((p : ℚ) ^ (3 * n) - 1) / ((p : ℚ) ^ 3 - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hne : (p : ℚ) ^ 3 - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) ^ 3 := one_lt_pow₀ hp1 (by norm_num)
    linarith
  induction n with
  | zero =>
    simp [OeisA056789.a]
  | succ n ih =>
    rw [step p n hp]
    have hs := split_sum p (p ^ n) hp.pos
    have g1 := gauss (p ^ n)
    have g2 := gauss (p * p ^ n)
    set S := ∑ k ∈ (Icc 1 (p * p ^ n)).filter (fun k => ¬ p ∣ k), k
    have hS : (S : ℚ) = ((p:ℚ) * p ^ n) * ((p:ℚ) * p ^ n + 1) / 2 - p * ((p:ℚ)^n * ((p:ℚ)^n + 1) / 2) := by
      have hs' : (S : ℚ) + p * ((∑ k ∈ Icc 1 (p ^ n), k : ℕ) : ℚ) = ((∑ k ∈ Icc 1 (p * p ^ n), k : ℕ) : ℚ) := by
        exact_mod_cast hs
      have g1' : (2 : ℚ) * ((∑ k ∈ Icc 1 (p ^ n), k : ℕ) : ℚ) = (p:ℚ)^n * ((p:ℚ)^n + 1) := by
        exact_mod_cast g1
      have g2' : (2 : ℚ) * ((∑ k ∈ Icc 1 (p * p ^ n), k : ℕ) : ℚ) = ((p:ℚ) * p ^ n) * ((p:ℚ) * p ^ n + 1) := by
        exact_mod_cast g2
      linear_combination hs' - ((p:ℚ)/2) * g1' + (1/2 : ℚ) * g2'
    push_cast
    rw [ih, hS]
    field_simp
    ring

end BdrA056789

theorem solution : type_of% @_root_.OeisA056789.a_prime_pow := by
  intro p n hp _
  exact BdrA056789.closed p n hp
