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
import Blackdrome.Statements.OEIS_A295431_1

open Finset

lemma a295431_aux (n q d e : ℕ) (hd : 0 < d) (h : d * e = 12 * n) : (e / q) = (12 * n / q) / d := by
  · have : e = 12 * n / d := by rw [← h]; exact (Nat.mul_div_cancel_left e hd).symm
    rw [this, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d q]

lemma a295431_term (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    (if q ∣ 12 * n - 1 then 1 else 0) + (6 * n / q + 4 * n / q + 3 * n / q) ≤ 12 * n / q + n / q := by
  have h6 : 6 * n / q = (12 * n / q) / 2 := by
    exact a295431_aux n q 2 (6 * n) (by norm_num) (by omega)
  have h4 : 4 * n / q = (12 * n / q) / 3 := by
    exact a295431_aux n q 3 (4 * n) (by norm_num) (by omega)
  have h3 : 3 * n / q = (12 * n / q) / 4 := by
    exact a295431_aux n q 4 (3 * n) (by norm_num) (by omega)
  have h1 : n / q = (12 * n / q) / 12 := by
    exact a295431_aux n q 12 n (by norm_num) (by omega)
  rw [h6, h4, h3, h1]
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    · have h12 : 12 * n = q * m + 1 := by omega
      have hM : 12 * n / q = m := by
        rw [h12, Nat.mul_add_div (by omega)]; simp [Nat.div_eq_of_lt (by omega : 1 < q)]
      rw [hM]
      have h2 : ¬ 2 ∣ m := fun h2 => by
        have : 2 ∣ 12 * n - 1 := hm ▸ Dvd.dvd.mul_left h2 q
        omega
      have h3 : ¬ 3 ∣ m := fun h2 => by
        have : 3 ∣ 12 * n - 1 := hm ▸ Dvd.dvd.mul_left h2 q
        omega
      omega
  · omega

theorem solution : type_of% @_root_.OeisA295431.a295431_div := by
  intro n hn
  unfold OeisA295431.a
  apply Nat.dvd_div_of_mul_dvd
  have hD : (6 * n).factorial * (4 * n).factorial * (3 * n).factorial ≠ 0 := by positivity
  have hF : (12 * n).factorial * n.factorial ≠ 0 := by positivity
  have hN : 12 * n - 1 ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) hF]
  intro p pp
  have := Fact.mk pp
  have hb : ∀ k, k ≤ 12 * n → Nat.log p k < 12 * n + 1 := fun k hk =>
    lt_of_le_of_lt (Nat.log_le_self p k) (by omega)
  have hL : ∀ k, k ≤ 12 * n → (k.factorial).factorization p = ∑ i ∈ Ico 1 (12 * n + 1), k / p ^ i :=
    fun k hk => by rw [Nat.factorization_def _ pp]; exact padicValNat_factorial (hb k hk)
  have hv : (12 * n - 1).factorization p = ∑ i ∈ Ico 1 (12 * n + 1), if p ^ i ∣ 12 * n - 1 then 1 else 0 := by
    rw [← Finset.card_filter]
    have : Finset.filter (fun i => p ^ i ∣ 12 * n - 1) (Ico 1 (12 * n + 1)) = Icc 1 ((12 * n - 1).factorization p) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      rw [pp.pow_dvd_iff_le_factorization hN]
      have h1 : (12 * n - 1).factorization p ≤ Nat.log p (12 * n - 1) := by
        rw [Nat.factorization_def _ pp]
        exact Nat.le_log_of_pow_le pp.one_lt (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
      have h2 := hb (12 * n - 1) (by omega)
      omega
    rw [this]; simp
  rw [Nat.factorization_mul hD hN, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  rw [hv, hL (6*n) (by omega), hL (4*n) (by omega), hL (3*n) (by omega), hL (12*n) le_rfl, hL n (by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have := a295431_term n (p ^ i) hn (by
    have := Finset.mem_Ico.mp hi
    calc 2 ≤ p := pp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ i := Nat.pow_le_pow_right pp.pos this.1)
  omega
