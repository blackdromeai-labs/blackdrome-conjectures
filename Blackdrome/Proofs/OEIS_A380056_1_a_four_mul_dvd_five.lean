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
public import Blackdrome.Statements.OEIS_A380056_1
import Blackdrome.Statements.OEIS_A380056_1

open OeisA380056 Finset

namespace SolA380056

lemma len (n : ℕ) : ((step^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma stable (n k : ℕ) (h : k ≤ n) : ((step^[n]) [1]).getD k 0 = u k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n+1) with h' | h'
    · rw [Function.iterate_succ_apply']
      have hl := len n
      have hk := ih (by omega)
      generalize (step^[n]) [1] = L at hl hk ⊢
      unfold step
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hk
    · obtain rfl : k = n+1 := by omega
      rfl

lemma u_succ (n : ℕ) : u (n+1) = if (n+1) % 2 = 1 then 0 else
    -∑ i ∈ Finset.range ((n+1) / 2), (Nat.choose (n+1) (2 * (i + 1)) : ℤ) * (-1) ^ (i + 1) * 2 ^ (2 * (i + 1)) * u (n + 1 - 2 * (i + 1)) := by
  have e : u (n+1) = (step ((step^[n]) [1])).getD (n+1) 0 := by
    unfold u; rw [Function.iterate_succ_apply']
  have hl := len n
  have hs : ∀ k ≤ n, ((step^[n]) [1]).getD k 0 = u k := stable n
  rw [e]
  generalize (step^[n]) [1] = L at hl hs ⊢
  unfold step
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hl, Nat.sub_self, List.getD_cons_zero]
  split
  · rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hs _ (by omega)]

def v (k : ℕ) : ZMod 5 := 4 * (1 ^ k - 2 ^ k + 4 ^ k - 3 ^ k)

def w (k : ℕ) : ZMod 5 := (if k = 0 then 1 else 0) + 4 * v k

lemma pow4 (x : ZMod 5) (hx : x ^ 4 = 1) (k : ℕ) : x ^ k = x ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

lemma v_mod (k : ℕ) : v k = v (k % 4) := by
  unfold v
  rw [one_pow, one_pow, pow4 2 (by decide) k, pow4 4 (by decide) k, pow4 3 (by decide) k]

lemma w_odd (k : ℕ) (h : k % 2 = 1) : w k = 0 := by
  have h0 : k ≠ 0 := by omega
  have : k % 4 = 1 ∨ k % 4 = 3 := by omega
  unfold w
  rw [if_neg h0, v_mod]
  rcases this with h | h <;> rw [h] <;> decide

lemma binom (x : ZMod 5) (m : ℕ) :
    ∑ k ∈ range (m+1), (m.choose k : ZMod 5) * x ^ k = (x+1) ^ m := by
  rw [add_pow]
  apply sum_congr rfl
  intro k _
  rw [one_pow]; ring

lemma fullSum (h : ℕ) (hh : 1 ≤ h) :
    ∑ k ∈ range (2*h+1), ((2*h).choose k : ZMod 5) * w k = 0 := by
  have hv : ∑ k ∈ range (2*h+1), ((2*h).choose k : ZMod 5) * v k = 1 := by
    have : ∀ k, ((2*h).choose k : ZMod 5) * v k =
        4 * (((2*h).choose k : ZMod 5) * 1 ^ k - ((2*h).choose k : ZMod 5) * 2 ^ k
          + ((2*h).choose k : ZMod 5) * 4 ^ k - ((2*h).choose k : ZMod 5) * 3 ^ k) := by
      intro k; unfold v; ring
    simp only [this]
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, binom, binom, binom, binom]
    rw [pow_mul, pow_mul, pow_mul, pow_mul]
    have e1 : ((1:ZMod 5)+1)^2 = 4 := by decide
    have e2 : ((2:ZMod 5)+1)^2 = 4 := by decide
    have e3 : ((4:ZMod 5)+1)^2 = 0 := by decide
    have e4 : ((3:ZMod 5)+1)^2 = 1 := by decide
    rw [e1, e2, e3, e4, zero_pow (by omega), one_pow]
    ring_nf
    decide
  have : ∀ k, ((2*h).choose k : ZMod 5) * w k =
      (if k = 0 then 1 else 0) + 4 * (((2*h).choose k : ZMod 5) * v k) := by
    intro k
    unfold w
    split
    · subst k; simp
    · ring
  simp only [this]
  rw [sum_add_distrib, ← mul_sum, hv, sum_ite_eq']
  simp
  try decide

lemma reflSum (h : ℕ) (hh : 1 ≤ h) :
    ∑ k ∈ range (2*h+1), ((2*h).choose k : ZMod 5) * w (2*h - k) = 0 := by
  rw [← fullSum h hh, ← sum_range_reflect (fun k => ((2*h).choose k : ZMod 5) * w k)]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have e : 2*h+1-1-k = 2*h - k := by omega
  simp only [e]
  rw [Nat.choose_symm (by omega)]

lemma evens (f : ℕ → ZMod 5) (h : ℕ) (hf : ∀ i < h, f (2*i+1) = 0) :
    ∑ k ∈ range (2*h+1), f k = ∑ i ∈ range (h+1), f (2*i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)+1 = (2*h+1)+1+1 by ring, sum_range_succ, sum_range_succ,
      ih (fun i hi => hf i (by omega)), hf h (by omega), add_zero,
      sum_range_succ _ (h+1)]
    congr 1

lemma u_w (m : ℕ) : (u m : ZMod 5) = w m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      have : u 0 = 1 := by decide +kernel
      rw [this]; unfold w v; simp
    | succ n =>
      rw [u_succ]
      split
      · rename_i ho
        rw [w_odd _ ho]; simp
      · rename_i he
        obtain ⟨h, hm⟩ : ∃ h, n+1 = 2*h := ⟨(n+1)/2, by omega⟩
        have hh : 1 ≤ h := by omega
        have r := reflSum h hh
        rw [evens _ h (fun i hi => by rw [w_odd _ (by omega), mul_zero]),
          sum_range_succ'] at r
        simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at r
        rw [show (n+1)/2 = h by omega]
        rw [hm, eq_neg_of_add_eq_zero_right r]
        push_cast
        congr 1
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [ih _ (by omega)]
        have c : (-1 : ZMod 5) ^ (i+1) * 2 ^ (2*(i+1)) = 1 := by
          rw [pow_mul, ← mul_pow]
          have : (-1 : ZMod 5) * 2^2 = 1 := by decide
          rw [this, one_pow]
        rw [mul_assoc ((Nat.choose (2*h) (2*(i+1)) : ZMod 5)), c, mul_one]

end SolA380056

open SolA380056 in
public theorem solution : type_of% @_root_.OeisA380056.a_four_mul_dvd_five := by
  intro n hn
  have key : ((a (4*n) : ℤ) : ZMod 5) = 0 := by
    have r := reflSum (2*n) (by omega)
    rw [show 2*(2*n) = 4*n by ring, sum_range_succ'] at r
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at r
    have h0 : w (4*n) = 0 := by
      unfold w
      rw [if_neg (by omega), v_mod, Nat.mul_mod_right]
      decide
    rw [h0, add_zero] at r
    unfold a
    push_cast
    rw [← r, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    apply sum_congr (by simp)
    intro k _
    rw [u_w, Nat.add_comm 1 k]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp key
