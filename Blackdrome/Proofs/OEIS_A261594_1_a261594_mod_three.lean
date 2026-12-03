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
import Blackdrome.Statements.OEIS_A261594_1

namespace OeisA261594Sol
open OeisA261594 Finset

lemma a_zero : a 0 = 1 := rfl

lemma aux_getD (n m : ℕ) (h : m ≤ n) : (aux n).getD (n - m) 0 = a m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      rw [Nat.sub_self]
      unfold a
      generalize aux (n+1) = l
      cases l <;> rfl
    · have : n + 1 - m = (n - m) + 1 := by omega
      rw [this, aux]
      simp only [List.getD_cons_succ]
      exact ih (by omega)

def T (n : ℕ) : ℤ := ∑ i ∈ range n, a (i+1) * a (n-i)

lemma a_succ (n : ℕ) : a (n+1) = (b (n+1) - T n) / 2 := by
  have h : a (n+1) = (b (n + 1) - ∑ i ∈ Finset.range n,
      (aux n).getD (n - (i + 1)) 0 * (aux n).getD (n - (n - i)) 0) / 2 := by
    simp only [a, aux, List.headD_cons]
  rw [h]
  unfold T
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [aux_getD n (i+1) (by omega), aux_getD n (n-i) (by omega)]

lemma T_mod4 (n : ℕ) (hodd : ∀ j, 1 ≤ j → j ≤ n → a j % 2 = 1) :
    (4:ℤ) ∣ T n - n := by
  set e : ℕ → ℤ := fun j => a j / 2 with he
  have ha : ∀ j, 1 ≤ j → j ≤ n → a j = 2 * e j + 1 := by
    intro j h1 h2
    have := hodd j h1 h2
    simp only [he]; omega
  have hT : T n = ∑ i ∈ range n, (4 * (e (i+1) * e (n-i)) + 2 * e (i+1) + 2 * e (n-i) + 1) := by
    unfold T
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ha (i+1) (by omega) (by omega), ha (n-i) (by omega) (by omega)]
    ring
  have hr : ∑ i ∈ range n, e (n - i) = ∑ i ∈ range n, e (i+1) := by
    rw [← Finset.sum_range_reflect (fun i => e (i+1)) n]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1; omega
  rw [hT, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hr]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ⟨(∑ i ∈ range n, e (i+1) * e (n-i)) + ∑ i ∈ range n, e (i+1), by ring⟩

lemma b_mod4 (n : ℕ) : (4:ℤ) ∣ b (n+1) - (n + 2) := by
  unfold b
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hs : (4:ℤ) ∣ ∑ i ∈ range n,
      ((n+1).choose (i+1+1) : ℤ) * 2 ^ ((i+1+1) * ((i+1+1) - 1)) := by
    apply Finset.dvd_sum
    intro i _
    apply Dvd.dvd.mul_left
    have : (i+1+1) * ((i+1+1) - 1) = 2 + (i * i + 3 * i) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [this, pow_add]; exact ⟨2 ^ (i * i + 3 * i), by norm_num⟩
  obtain ⟨c, hc⟩ := hs
  rw [hc]
  simp
  exact ⟨c, by ring⟩

def S (m : ℕ) : ℤ := ∑ j ∈ range (m+1), a j * a (m - j)

lemma S_succ (n : ℕ) : S (n+1) = 2 * a (n+1) + T n := by
  unfold S T
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, a_zero, Nat.add_sub_add_right]
  ring

lemma main_parity (n : ℕ) : (∀ j, 1 ≤ j → j ≤ n → a j % 2 = 1) ∧
    (∀ j, j ≤ n → S j = b j) := by
  induction n with
  | zero =>
    refine ⟨fun j h1 h2 => by omega, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; decide +kernel
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hT := T_mod4 n h1
    have hb := b_mod4 n
    have hsucc := a_succ n
    obtain ⟨c1, hc1⟩ := hT
    obtain ⟨c2, hc2⟩ := hb
    have hR : b (n+1) - T n = 2 * (2 * (c2 - c1) + 1) := by linarith
    have ha : a (n+1) = 2 * (c2 - c1) + 1 := by rw [hsucc, hR]; omega
    refine ⟨fun j hj1 hj2 => ?_, fun j hj => ?_⟩
    · rcases Nat.eq_or_lt_of_le hj2 with h | h
      · subst h; rw [ha]; omega
      · exact h1 j hj1 (by omega)
    · rcases Nat.eq_or_lt_of_le hj with h | h
      · subst h; rw [S_succ, ha]; linarith
      · exact h2 j (by omega)

lemma S_eq_b (m : ℕ) : S m = b m := (main_parity m).2 m le_rfl

lemma b_mod3 (m : ℕ) : ((b m : ℤ) : ZMod 3) = (-1) ^ m := by
  unfold b
  push_cast
  have : ∀ k ∈ range (m+1), ((m.choose k : ℕ) : ZMod 3) * (2:ZMod 3) ^ (k * (k-1))
      = ((m.choose k : ℕ) : ZMod 3) := by
    intro k _
    obtain ⟨t, ht⟩ := Nat.even_mul_pred_self k
    rw [ht, ← two_mul, pow_mul]
    have : (2:ZMod 3)^2 = 1 := by decide
    rw [this, one_pow, mul_one]
  rw [Finset.sum_congr rfl this, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  have : (2:ZMod 3) = -1 := by decide
  rw [this]

def M : ℕ → ℕ
  | 0 => 0
  | N + 1 => 3 * M N + 1

lemma two_M (N : ℕ) : M N + M N + 1 = 3 ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [M, pow_succ]; omega

lemma choose_pow_sub_one (N m : ℕ) (hm : m < 3 ^ N) :
    (((3 ^ N - 1).choose m : ℕ) : ZMod 3) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have hpos : 0 < 3 ^ N := by positivity
    have hc : (3 ^ N).choose (m+1) = (3^N - 1).choose m + (3^N-1).choose (m+1) := by
      have : 3 ^ N = (3 ^ N - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.choose_succ_succ]
    have hd : 3 ∣ (3 ^ N).choose (m+1) :=
      Nat.Prime.dvd_choose_pow Nat.prime_three (by omega) (by omega)
    have h0 : (((3 ^ N).choose (m+1) : ℕ) : ZMod 3) = 0 := by
      obtain ⟨t, ht⟩ := hd
      rw [ht]; push_cast
      have h3 : (3:ZMod 3) = 0 := by decide
      rw [h3, zero_mul]
    rw [hc] at h0
    push_cast at h0
    rw [ih] at h0
    rw [pow_succ]
    linear_combination h0

def c (N j : ℕ) : ℤ := ((M N).choose j : ℕ)

lemma conv_c (N m : ℕ) (hm : m < 3 ^ N) :
    ((∑ j ∈ range (m+1), c N j * c N (m - j) : ℤ) : ZMod 3) = (-1) ^ m := by
  have h1 : (∑ j ∈ range (m+1), c N j * c N (m - j) : ℤ) = (((M N + M N).choose m : ℕ) : ℤ) := by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (M N).choose i * (M N).choose j)]
    unfold c; push_cast; rfl
  rw [h1]
  have : M N + M N = 3 ^ N - 1 := by have := two_M N; omega
  rw [this]
  push_cast
  exact_mod_cast choose_pow_sub_one N m hm

lemma a_eq_c (N n : ℕ) (hn : n < 3 ^ N) : ((a n : ℤ) : ZMod 3) = ((c N n : ℤ) : ZMod 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [a_zero, c]
    · have hS := S_eq_b (m+1)
      rw [S_succ] at hS
      have hcv := conv_c N (m+1) hn
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hcv
      simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right] at hcv
      have hc0 : c N 0 = 1 := by simp [c]
      rw [hc0] at hcv
      have hb := b_mod3 (m+1)
      rw [← hS] at hb
      unfold T at hb
      push_cast at hb hcv
      have hT : ∑ i ∈ range m, ((a (i+1) : ℤ) : ZMod 3) * ((a (m-i) : ℤ) : ZMod 3)
          = ∑ i ∈ range m, ((c N (i+1) : ℤ) : ZMod 3) * ((c N (m-i) : ℤ) : ZMod 3) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [ih (i+1) (by omega) (by omega), ih (m-i) (by omega) (by omega)]
      rw [hT] at hb
      have h2 : (2:ZMod 3) * ((a (m+1) : ℤ) : ZMod 3) = 2 * ((c N (m+1) : ℤ) : ZMod 3) := by
        linear_combination hb - hcv
      have h4 : (2:ZMod 3) * 2 = 1 := by decide
      calc ((a (m+1) : ℤ) : ZMod 3) = (2 * 2) * ((a (m+1) : ℤ) : ZMod 3) := by rw [h4, one_mul]
        _ = 2 * (2 * ((a (m+1) : ℤ) : ZMod 3)) := by ring
        _ = 2 * (2 * ((c N (m+1) : ℤ) : ZMod 3)) := by rw [h2]
        _ = _ := by rw [← mul_assoc, h4, one_mul]

def good (n : ℕ) : Prop := (Nat.digits 3 n).all (· ≠ 2) = true

instance (n : ℕ) : Decidable (good n) := by unfold good; infer_instance

lemma good_iff (n : ℕ) : good n ↔ n % 3 ≠ 2 ∧ good (n / 3) := by
  unfold good
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Nat.digits_def' (by norm_num) h]
    simp

lemma c_mod (N n : ℕ) (hn : n < 3 ^ N) :
    (((M N).choose n : ℕ) : ZMod 3) = if good n then 1 else 0 := by
  induction N generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this
    simp [M, good]
  | succ N ih =>
    have hl : (M (N+1)).choose n ≡ ((M (N+1)) % 3).choose (n % 3) *
        ((M (N+1)) / 3).choose (n / 3) [MOD 3] :=
      @Choose.choose_modEq_choose_mod_mul_choose_div_nat _ _ 3 ⟨Nat.prime_three⟩
    have h1 : M (N+1) % 3 = 1 := by simp only [M]; omega
    have h2 : M (N+1) / 3 = M N := by simp only [M]; omega
    rw [h1, h2] at hl
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hl]
    push_cast
    rw [ih (n/3) (by rw [pow_succ] at hn; omega)]
    have hgi := good_iff n
    by_cases hg : good (n / 3)
    · by_cases h3 : n % 3 = 2
      · have : ¬ good n := by rw [hgi]; tauto
        rw [if_pos hg, if_neg this, h3]; decide
      · have : good n := hgi.mpr ⟨h3, hg⟩
        rw [if_pos hg, if_pos this]
        have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h : n % 3 <;> first | exact absurd rfl h3 | simp
    · have : ¬ good n := by rw [hgi]; tauto
      rw [if_neg hg, if_neg this, mul_zero]

end OeisA261594Sol

open OeisA261594 OeisA261594Sol in
theorem solution : type_of% @_root_.OeisA261594.a261594_mod_three := by
  intro k
  have hk : k < 3 ^ (k+1) := by
    have : k + 1 < 3 ^ (k+1) := Nat.lt_pow_self (by norm_num)
    omega
  have h := a_eq_c (k+1) k hk
  unfold c at h
  push_cast at h
  rw [c_mod (k+1) k hk] at h
  have hcond : ((Nat.digits 3 (k / 9)).all (· ≠ 2) = true ∧ k % 9 ∈ [0, 1, 3, 4]) ↔ good k := by
    rw [good_iff k, good_iff (k/3), Nat.div_div_eq_div_mul]
    unfold good
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨by omega, by omega, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h3, by omega⟩
  by_cases hg : good k
  · rw [if_pos (hcond.mpr hg)]
    rw [if_pos hg] at h
    have := (ZMod.intCast_eq_intCast_iff' (a k) 1 3).mp (by simpa using h)
    simpa using this
  · rw [if_neg (fun h' => hg (hcond.mp h'))]
    rw [if_neg hg] at h
    have := (ZMod.intCast_eq_intCast_iff' (a k) 0 3).mp (by simpa using h)
    simpa using this
