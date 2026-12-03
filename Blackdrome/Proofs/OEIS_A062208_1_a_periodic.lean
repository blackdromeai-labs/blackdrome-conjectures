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
import Blackdrome.Statements.OEIS_A062208_1

open Finset

namespace BdrA062208

lemma euler_gen (k b n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    (k : ℤ) ∣ (b : ℤ) ^ n - (b : ℤ) ^ (n + Nat.totient k) := by
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have hle : p ^ e ≤ k := Nat.le_of_dvd hk hpe
  by_cases hpb : p ∣ b
  · have he : e ≤ n := by
      have := Nat.lt_pow_self (n := e) hp.one_lt
      omega
    have h1 : ((p ^ e : ℕ) : ℤ) ∣ (b : ℤ) ^ n := by
      have : p ^ e ∣ b ^ n := (pow_dvd_pow_of_dvd hpb e).trans (pow_dvd_pow b he)
      exact_mod_cast this
    rw [pow_add]
    exact dvd_sub h1 (h1.mul_right _)
  · have hcop : b.Coprime (p ^ e) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb))
    have h1 : b ^ Nat.totient (p ^ e) ≡ 1 [MOD p ^ e] := Nat.ModEq.pow_totient hcop
    obtain ⟨t, ht⟩ := Nat.totient_dvd_of_dvd hpe
    have h2 : b ^ Nat.totient k ≡ 1 [MOD p ^ e] := by
      rw [ht, pow_mul]; simpa using h1.pow t
    have h3 : ((p ^ e : ℕ) : ℤ) ∣ 1 - (b : ℤ) ^ Nat.totient k := by
      have := (Int.natCast_modEq_iff.mpr h2).dvd
      push_cast at this ⊢
      exact this
    rw [pow_add, show (b : ℤ) ^ n - (b : ℤ) ^ n * (b : ℤ) ^ Nat.totient k
      = (b : ℤ) ^ n * (1 - (b : ℤ) ^ Nat.totient k) by ring]
    exact h3.mul_left _

lemma geo (j : ℕ) : HasSum (fun m : ℕ => ((m.choose j : ℕ) : ℝ) / 2 ^ (m + 1)) 1 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j (r := 1 / 2)
    (by norm_num)).mul_right (1 / 2 ^ (j + 1))
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ range j, ((i.choose j : ℕ) : ℝ) / 2 ^ (i + 1) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rw [h0, sub_zero]
  have e1 : (fun n : ℕ => (((n + j).choose j : ℕ) : ℝ) / 2 ^ (n + j + 1)) =
      fun i => (((i + j).choose j : ℕ) : ℝ) * (1 / 2) ^ i * (1 / 2 ^ (j + 1)) := by
    ext n; rw [pow_add, pow_add, one_div_pow]; field_simp; ring
  have e2 : (1 : ℝ) / (1 - 1 / 2) ^ (j + 1) * (1 / 2 ^ (j + 1)) = 1 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div_pow]; field_simp
  rw [e1]; rwa [e2] at h

lemma newton_hasSum (f : ℕ → ℤ) (D : ℕ) (hD : ∀ j, D < j → (fwdDiff 1)^[j] f 0 = 0) :
    HasSum (fun m => (f m : ℝ) / 2 ^ (m + 1))
      (∑ j ∈ range (D + 1), (((fwdDiff 1)^[j] f 0 : ℤ) : ℝ)) := by
  have hf : ∀ m, f m = ∑ j ∈ range (D + 1), (m.choose j : ℤ) * (fwdDiff 1)^[j] f 0 := by
    intro m
    have h := shift_eq_sum_fwdDiff_iter 1 f m 0
    simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h
    rw [h]
    have e1 : ∑ k ∈ range (m + 1), (m.choose k : ℤ) * (fwdDiff 1)^[k] f 0
        = ∑ k ∈ range (m + D + 1), (m.choose k : ℤ) * (fwdDiff 1)^[k] f 0 := by
      apply sum_subset (by intro x; simp; omega)
      intro x hx hx'
      simp at hx hx'
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have e2 : ∑ k ∈ range (D + 1), (m.choose k : ℤ) * (fwdDiff 1)^[k] f 0
        = ∑ k ∈ range (m + D + 1), (m.choose k : ℤ) * (fwdDiff 1)^[k] f 0 := by
      apply sum_subset (by intro x; simp; omega)
      intro x hx hx'
      simp at hx hx'
      rw [hD x (by omega)]; simp
    rw [e1, e2]
  have : (fun m => (f m : ℝ) / 2 ^ (m + 1)) = fun m => ∑ j ∈ range (D + 1),
      (((fwdDiff 1)^[j] f 0 : ℤ) : ℝ) * (((m.choose j : ℕ) : ℝ) / 2 ^ (m + 1)) := by
    ext m; rw [hf m]; push_cast; rw [sum_div]; congr 1; ext j; ring
  rw [this]
  apply hasSum_sum
  intro j _
  simpa using (geo j).mul_left (((fwdDiff 1)^[j] f 0 : ℤ) : ℝ)

open Polynomial in
lemma vanish (n j : ℕ) (hj : 3 * n < j) :
    (fwdDiff 1)^[j] (fun m : ℕ => ((m.choose 3 : ℕ) : ℤ) ^ n) 0 = 0 := by
  set P : ℚ[X] := (C (1 / 6 : ℚ) * descPochhammer ℚ 3) ^ n
  have hP : P.natDegree < j := by
    have h1 : (C (1 / 6 : ℚ) * descPochhammer ℚ 3).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree])
    have h2 : P.natDegree ≤ n * 3 := natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
    omega
  have h := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at h ⊢
  have key : ∀ i : ℕ, P.eval ((0 : ℚ) + i • (1 : ℚ)) = ((((i.choose 3 : ℕ) : ℤ) ^ n : ℤ) : ℚ) := by
    intro i
    simp only [P, zero_add, nsmul_eq_mul, mul_one, eval_pow, eval_mul, eval_C,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    norm_num [Nat.factorial]
    rw [← mul_assoc]; norm_num
  simp only [key, Pi.zero_apply] at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  simpa [zsmul_eq_mul] using h

lemma a_eq (n D : ℕ) (hD : 3 * n ≤ D) :
    OeisA062208.a n = ((∑ j ∈ range (D + 1),
      (fwdDiff 1)^[j] (fun m : ℕ => ((m.choose 3 : ℕ) : ℤ) ^ n) 0 : ℤ) : ℝ) := by
  rw [OeisA062208.a]
  have := newton_hasSum (fun m : ℕ => ((m.choose 3 : ℕ) : ℤ) ^ n) D
    (fun j hj => vanish n j (by omega))
  push_cast at this ⊢
  exact this.tsum_eq

end BdrA062208

theorem solution : type_of% @_root_.OeisA062208.a_periodic := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  refine ⟨_, _, BdrA062208.a_eq (n + Nat.totient k) (3 * (n + Nat.totient k)) le_rfl,
    BdrA062208.a_eq n (3 * (n + Nat.totient k)) (by omega), ?_⟩
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  simp only [smul_eq_mul, ← mul_sub]
  exact Dvd.dvd.mul_left (BdrA062208.euler_gen k _ n hk hn) _
