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
import Blackdrome.Statements.OEIS_A098275_1

open Finset

namespace BdrA098275

lemma key (n k : ℕ) (hk : k ≤ n) :
    (n + 1) ∣ (n + k).choose n * (2 * n - k).choose n := by
  have h1 : (n + k).choose (n + 1) * (n + 1) = (n + k).choose n * k := by
    have := Nat.choose_succ_right_eq (n + k) n
    rw [this]; congr 1; omega
  have h2 : (2 * n - k).choose (n + 1) * (n + 1) = (2 * n - k).choose n * (n - k) := by
    have := Nat.choose_succ_right_eq (2 * n - k) n
    rw [this]; congr 1; omega
  have hd : (n + 1) ∣ (n + k).choose n * (2 * n - k).choose n * n := by
    have e : (n + k).choose n * (2 * n - k).choose n * n =
        ((n + k).choose n * k) * (2 * n - k).choose n +
          (n + k).choose n * ((2 * n - k).choose n * (n - k)) := by
      have hn : k + (n - k) = n := by omega
      calc (n + k).choose n * (2 * n - k).choose n * n
          = (n + k).choose n * (2 * n - k).choose n * (k + (n - k)) := by rw [hn]
        _ = _ := by ring
    rw [e, ← h1, ← h2]
    exact dvd_add ⟨(n + k).choose (n + 1) * (2 * n - k).choose n, by ring⟩
      ⟨(n + k).choose n * (2 * n - k).choose (n + 1), by ring⟩
  have hc : Nat.Coprime (n + 1) n := by
    simp [Nat.coprime_self_add_left]
  exact hc.dvd_of_dvd_mul_right hd

lemma vand1 (n i j : ℕ) (hj : j ≤ n) :
    (i + j).choose i = ∑ k ∈ range (n + 1), i.choose k * j.choose k := by
  have h := Nat.add_choose_eq i j j
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have e1 : (i + j).choose i = (i + j).choose j := by
    rw [Nat.choose_symm_add]
  rw [e1, h]
  have : n + 1 = (j + 1) + (n - j) := by omega
  rw [this, Finset.sum_range_add]
  have hz : ∑ x ∈ range (n - j), i.choose (j + 1 + x) * j.choose (j + 1 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1 + x)]; simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp only
  rw [Nat.choose_symm (by omega : k ≤ j)]

lemma vand2 (n k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range (n + 1), n.choose j ^ 2 * j.choose k = n.choose k * (2 * n - k).choose n := by
  have hsplit : n + 1 = k + (n - k + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hz : ∑ x ∈ range k, n.choose x ^ 2 * x.choose k = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Nat.choose_eq_zero_of_lt hx]; simp
  rw [hz, zero_add]
  have hterm : ∀ t ∈ range (n - k + 1),
      n.choose (k + t) ^ 2 * (k + t).choose k =
        n.choose k * ((n - k).choose t * n.choose (n - k - t)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hcm := Nat.choose_mul (n := n) (k := k + t) (s := k) (by omega)
    have e2 : k + t - k = t := by omega
    rw [e2] at hcm
    have e3 : n.choose (n - k - t) = n.choose (k + t) := by
      apply Nat.choose_symm_of_eq_add; omega
    rw [e3, sq, mul_assoc, hcm]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have h := Nat.add_choose_eq (n - k) n (n - k)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have e4 : n - k + n = 2 * n - k := by omega
  rw [e4] at h
  rw [← h]
  have e5 : (2 * n - k).choose n = (2 * n - k).choose (n - k) := by
    apply Nat.choose_symm_of_eq_add; omega
  rw [e5]

theorem main (n : ℕ) : (n + 1) ∣ OeisA098275.a n := by
  unfold OeisA098275.a
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hrw : ∀ j ∈ range (n + 1),
      n.choose i ^ 2 * n.choose j ^ 2 * (n + i).choose n * (i + j).choose i =
        ∑ k ∈ range (n + 1),
          n.choose i ^ 2 * (n + i).choose n * i.choose k * (n.choose j ^ 2 * j.choose k) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [vand1 n i j (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
  apply Finset.dvd_sum
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Finset.mul_sum, vand2 n k (by omega)]
  by_cases hki : k ≤ i
  · have hcm := Nat.choose_mul (n := n + i) (k := n + k) (s := n) (by omega)
    have e1 : n + i - n = i := by omega
    have e2 : n + k - n = k := by omega
    rw [e1, e2] at hcm
    have hkey := key n k (by omega)
    have : n.choose i ^ 2 * (n + i).choose n * i.choose k * (n.choose k * (2 * n - k).choose n) =
        (n.choose i ^ 2 * (n + i).choose (n + k) * n.choose k) *
          ((n + k).choose n * (2 * n - k).choose n) := by
      calc n.choose i ^ 2 * (n + i).choose n * i.choose k * (n.choose k * (2 * n - k).choose n)
          = n.choose i ^ 2 * n.choose k * ((n + i).choose n * i.choose k) * (2 * n - k).choose n := by
            ring
        _ = n.choose i ^ 2 * n.choose k * ((n + i).choose (n + k) * (n + k).choose n) *
              (2 * n - k).choose n := by rw [hcm]
        _ = _ := by ring
    rw [this]
    exact Dvd.dvd.mul_left hkey _
  · rw [Nat.choose_eq_zero_of_lt (by omega : i < k)]
    simp

end BdrA098275

theorem solution : type_of% @_root_.OeisA098275.a_dvd := by
  intro n
  exact BdrA098275.main n
