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
import Blackdrome.Statements.OEIS_A292782_1

namespace BdrSol

def S (L N : ℕ) : ℤ := ∑ k ∈ Finset.range L, (-1:ℤ)^k * (k:ℤ)^N

lemma S_split (L N : ℕ) : (L:ℤ) ∣ S (2*L) N - (1 + (-1)^L) * S L N := by
  have h : S (2*L) N = S L N + ∑ x ∈ Finset.range L, (-1:ℤ)^(L+x) * ((L+x : ℕ):ℤ)^N := by
    unfold S; rw [two_mul, Finset.sum_range_add]
  have h2 : (L:ℤ) ∣ ∑ x ∈ Finset.range L, (-1:ℤ)^(L+x) * ((L+x : ℕ):ℤ)^N - (-1)^L * S L N := by
    unfold S
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    have : (L:ℤ) ∣ ((L+x:ℕ):ℤ)^N - (x:ℤ)^N := by
      have := sub_dvd_pow_sub_pow ((L+x:ℕ):ℤ) (x:ℤ) N
      simpa using this
    rw [pow_add]
    have e : (-1:ℤ)^L * (-1)^x * ((L+x:ℕ):ℤ)^N - (-1)^L * ((-1)^x * (x:ℤ)^N)
        = (-1)^L * (-1)^x * (((L+x:ℕ):ℤ)^N - (x:ℤ)^N) := by ring
    rw [e]; exact Dvd.dvd.mul_left this _
  rw [h]
  have e : S L N + ∑ x ∈ Finset.range L, (-1:ℤ)^(L+x) * ((L+x : ℕ):ℤ)^N - (1 + (-1)^L) * S L N
      = ∑ x ∈ Finset.range L, (-1:ℤ)^(L+x) * ((L+x : ℕ):ℤ)^N - (-1)^L * S L N := by ring
  rw [e]; exact h2

lemma key (N : ℕ) : ∀ L : ℕ, (L:ℤ) ∣ S (2*L) N := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.even_or_odd L with ⟨L', hL'⟩ | hodd
    · rcases Nat.eq_zero_or_pos L with h0 | hpos
      · subst h0; simp [S]
      · have hlt : L' < L := by omega
        have h1 := ih L' hlt
        have hS : S L N = S (2*L') N := by rw [hL', two_mul]
        have h3 : (L:ℤ) ∣ (1 + (-1)^L) * S L N := by
          rw [hS, Even.neg_one_pow ⟨L', hL'⟩]
          obtain ⟨c, hc⟩ := h1
          refine ⟨c, ?_⟩
          rw [hc, hL']; push_cast; ring
        have h4 := dvd_add (S_split L N) h3
        simpa using h4
    · have h4 := S_split L N
      rw [Odd.neg_one_pow hodd] at h4
      simpa using h4

lemma sq_part (n : ℕ) (ho : Odd n) : (n:ℤ)^2 ∣ 2 * S (n+1) (2*n) := by
  have hr := Finset.sum_range_reflect (fun k => (-1:ℤ)^k * (k:ℤ)^(2*n)) (n+1)
  have h2 : 2 * S (n+1) (2*n) = ∑ j ∈ Finset.range (n+1),
      ((-1:ℤ)^j * (j:ℤ)^(2*n) + (-1:ℤ)^(n+1-1-j) * ((n+1-1-j : ℕ):ℤ)^(2*n)) := by
    rw [Finset.sum_add_distrib, hr]; unfold S; ring
  rw [h2]
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_range] at hj
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  rw [show n + 1 - 1 - j = d by omega]
  have hpj : (-1:ℤ)^j * (-1)^d = -1 := by rw [← pow_add, ← hd, Odd.neg_one_pow ho]
  have hsq : (-1:ℤ)^j * (-1)^j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hdj : (-1:ℤ)^d = -(-1)^j := by linear_combination (-1:ℤ)^j * hpj - (-1:ℤ)^d * hsq
  have hdc : (d:ℤ) = n - j := by rw [hd]; push_cast; ring
  have hev : ((d:ℤ))^(2*n) = ((j:ℤ) + -(n:ℤ))^(2*n) := by
    rw [hdc, pow_mul, pow_mul]; congr 1; ring
  have hl := sq_dvd_add_pow_sub_sub (-(n:ℤ)) (j:ℤ) (2*n)
  rw [neg_sq] at hl
  have hm : (n:ℤ)^2 ∣ (j:ℤ)^(2*n-1) * -(n:ℤ) * ((2*n : ℕ):ℤ) :=
    ⟨-(2 * (j:ℤ)^(2*n-1)), by push_cast; ring⟩
  have h3 := dvd_add hl hm
  rw [hdj, hev]
  have e : (-1:ℤ)^j * (j:ℤ)^(2*n) + -(-1)^j * ((j:ℤ) + -(n:ℤ))^(2*n)
      = -(-1:ℤ)^j * (((j:ℤ) + -(n:ℤ))^(2*n) - (j:ℤ)^(2*n-1) * -(n:ℤ) * ((2*n : ℕ):ℤ) - (j:ℤ)^(2*n)
          + (j:ℤ)^(2*n-1) * -(n:ℤ) * ((2*n : ℕ):ℤ)) := by ring
  rw [e]; exact Dvd.dvd.mul_left h3 _

lemma a_eq (m : ℕ) : OeisA292782.a (2*m+1) = S (2*m+1) (2*(2*m+1)) := by
  unfold OeisA292782.a S
  rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range,
    show 2*m+1-1 = 2*m by omega, Finset.mul_sum]
  rw [Odd.neg_one_pow ⟨m, rfl⟩]
  simp only [Nat.cast_zero, zero_pow (show 2*(2*m+1) ≠ 0 by omega), mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [show 1 + k = k + 1 by omega, pow_succ]
  push_cast; ring

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA292782.dvd_sq_of_odd := by
  intro n hn ho
  obtain ⟨m, rfl⟩ := ho
  have hm : 1 ≤ m := by omega
  have hnat : (2*m+1)^2 * (2*m+1-1) / 2 = (2*m+1)^2 * m := by
    rw [show 2*m+1-1 = 2*m by omega, show (2*m+1)^2 * (2*m) = 2 * ((2*m+1)^2 * m) by ring]
    omega
  rw [hnat, a_eq]
  push_cast
  set n : ℕ := 2*m+1 with hn_def

  have hT_m : (m:ℤ) ∣ S n (2*n) := by
    have h1 := key (2*n) m
    have hS : S n (2*n) = S (2*m) (2*n) + (-1)^(2*m) * ((2*m : ℕ):ℤ)^(2*n) := by
      rw [hn_def]; unfold S; rw [Finset.sum_range_succ]
    rw [hS]
    refine dvd_add h1 (Dvd.dvd.mul_left ?_ _)
    exact Dvd.dvd.pow ⟨2, by push_cast; ring⟩ (by omega)

  have hT_n : ((n:ℤ))^2 ∣ S n (2*n) := by
    have h1 := sq_part n ⟨m, rfl⟩
    have hU : S (n+1) (2*n) = S n (2*n) + (-1)^n * (n:ℤ)^(2*n) := by
      unfold S; rw [Finset.sum_range_succ]
    have hcop : IsCoprime ((n:ℤ)^2) 2 := by
      apply IsCoprime.pow_left
      refine ⟨1, -m, ?_⟩
      rw [hn_def]; push_cast; ring
    have h2 : ((n:ℤ))^2 ∣ S (n+1) (2*n) := hcop.dvd_of_dvd_mul_left h1
    rw [hU] at h2
    have h3 : ((n:ℤ))^2 ∣ (-1)^n * (n:ℤ)^(2*n) :=
      Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    have := dvd_sub h2 h3
    simpa using this
  have hcop : IsCoprime ((n:ℤ)^2) (m:ℤ) := by
    apply IsCoprime.pow_left
    refine ⟨1, -2, ?_⟩
    rw [hn_def]; push_cast; ring
  have := hcop.mul_dvd hT_n hT_m
  simpa [hn_def] using this
