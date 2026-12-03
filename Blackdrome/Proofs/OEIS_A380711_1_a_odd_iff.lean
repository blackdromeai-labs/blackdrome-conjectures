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
import Blackdrome.Statements.OEIS_A380711_1

open PowerSeries OeisA380711

namespace BdrSol

theorem coeff_sq (f : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff m (f ^ 2) = if 2 ∣ m then coeff (m / 2) f else 0 := by
  rw [pow_two, coeff_mul_eq_coeff_trunc_mul_trunc (n := m + 1) f f (Nat.lt_succ_self m),
    ← Polynomial.coe_mul, Polynomial.coeff_coe, ← pow_two, ← ZMod.expand_card,
    Polynomial.coeff_expand (by norm_num), coeff_trunc]
  split_ifs with h1 h2 <;> first | rfl | omega

def P (k : ℕ) : Prop := k &&& (k >>> 1) = 0

theorem P_iff (k : ℕ) : P k ↔ ∀ i, ¬ (k.testBit i = true ∧ k.testBit (i + 1) = true) := by
  unfold P
  constructor
  · intro h i hi
    have := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at this
    rw [hi.1, show 1 + i = i + 1 by omega, hi.2] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
    rw [show 1 + i = i + 1 by omega]
    cases h1 : k.testBit i <;> cases h2 : k.testBit (i + 1) <;> all_goals (try simp_all)

theorem tb2 (k i : ℕ) : (2 * k).testBit (i + 1) = k.testBit i := by
  rw [Nat.testBit_succ, show 2 * k / 2 = k by omega]

theorem tb41 (k i : ℕ) : (4 * k + 1).testBit (i + 2) = k.testBit i := by
  rw [Nat.testBit_succ, Nat.testBit_succ, show (4 * k + 1) / 2 / 2 = k by omega]

theorem P_two_mul (k : ℕ) : P (2 * k) ↔ P k := by
  rw [P_iff, P_iff]
  constructor
  · intro h i hi
    apply h (i + 1)
    rw [tb2, tb2]
    exact hi
  · intro h i hi
    cases i with
    | zero => simp [Nat.testBit_zero] at hi
    | succ i =>
      apply h i
      rw [tb2, tb2] at hi
      exact hi

theorem P_four_mul_one (k : ℕ) : P (4 * k + 1) ↔ P k := by
  rw [P_iff, P_iff]
  constructor
  · intro h i hi
    apply h (i + 2)
    rw [tb41, show i + 2 + 1 = (i + 1) + 2 by omega, tb41]
    exact hi
  · intro h i hi
    match i with
    | 0 =>
      rw [Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero] at hi
      simp at hi; omega
    | 1 =>
      rw [Nat.testBit_succ, Nat.testBit_zero] at hi
      simp at hi; omega
    | i + 2 =>
      apply h i
      rw [tb41, show i + 2 + 1 = (i + 1) + 2 by omega, tb41] at hi
      exact hi

theorem not_P_four_mul_three (k : ℕ) : ¬ P (4 * k + 3) := by
  rw [P_iff]
  intro h
  apply h 0
  rw [Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero]
  simp; omega

open Classical in
noncomputable def fb (k : ℕ) : ZMod 2 := if P k then 1 else 0

theorem fb_of_iff {a b : ℕ} (h : P a ↔ P b) : fb a = fb b := by
  unfold fb; split_ifs <;> tauto

noncomputable def F : PowerSeries (ZMod 2) := mk fb

theorem F_eq : F = F ^ 2 + X * (F ^ 2) ^ 2 := by
  ext m
  rw [map_add, coeff_sq]
  cases m with
  | zero =>
    simp [F]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_sq, coeff_sq]
    simp only [F, coeff_mk]
    obtain ⟨j, hj | hj | hj | hj⟩ : ∃ j, m + 1 = 4 * j ∨ m + 1 = 4 * j + 1 ∨
        m + 1 = 4 * j + 2 ∨ m + 1 = 4 * j + 3 := ⟨(m + 1) / 4, by omega⟩
    · rw [if_pos (by omega), if_neg (by omega), show (m + 1) / 2 = 2 * j by omega, hj,
        show 4 * j = 2 * (2 * j) by ring]
      simp only [add_zero, zero_add]; exact fb_of_iff (P_two_mul _)
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega),
        show m / 2 / 2 = j by omega, hj]
      simp only [add_zero, zero_add]; exact fb_of_iff (P_four_mul_one _)
    · rw [if_pos (by omega), if_neg (by omega), show (m + 1) / 2 = 2 * j + 1 by omega, hj,
        show 4 * j + 2 = 2 * (2 * j + 1) by ring]
      simp only [add_zero, zero_add]; exact fb_of_iff (P_two_mul _)
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), hj]
      simp [fb, not_P_four_mul_three]

theorem F_ne : F ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [F, fb, P] at this

theorem F_eqn : F * (1 + X * F ^ 2) = 1 := by
  have h := F_eq
  have h2 : F * (F * (1 + X * F ^ 2) - 1) = 0 := by
    have : F * (F * (1 + X * F ^ 2) - 1) = F ^ 2 + X * (F ^ 2) ^ 2 - F := by ring
    rw [this, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 F_ne
  · exact sub_eq_zero.mp h3

theorem unique (I : PowerSeries (ZMod 2)) (hI : I * (1 + X * I ^ 2) = 1) : I = F := by
  have h : (I - F) * (1 + X * (I ^ 2 + I * F + F ^ 2)) = 0 := by
    linear_combination hI - F_eqn
  rcases mul_eq_zero.mp h with h3 | h3
  · exact sub_eq_zero.mp h3
  · have := congrArg constantCoeff h3
    simp at this

def S (n : ℕ) := (step^[n]) ([1], [1], [1], [1], [1])

theorem S_succ (n : ℕ) : S (n + 1) = step (S n) := Function.iterate_succ_apply' _ _ _

theorem len (n : ℕ) : (S n).1.length = n + 1 ∧ (S n).2.1.length = n + 1 ∧
    (S n).2.2.1.length = n + 1 ∧ (S n).2.2.2.1.length = n + 1 ∧
    (S n).2.2.2.2.length = n + 1 := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ]; simp [step, ih]

theorem stab (L : ℕ → List ℤ) (hl : ∀ n, (L n).length = n + 1)
    (hs : ∀ n, ∃ x, L (n + 1) = L n ++ [x]) : ∀ m k, k ≤ m → (L m).getD k 0 = (L k).getD k 0 := by
  intro m
  induction m with
  | zero => intro k hk; rw [show k = 0 by omega]
  | succ m ih =>
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h]
    · obtain ⟨x, hx⟩ := hs m
      rw [hx, List.getD_append _ _ _ _ (by rw [hl]; omega), ih k (by omega)]

theorem st1 (_n m k : ℕ) (h : k ≤ m) : (S m).1.getD k 0 = (S k).1.getD k 0 :=
  stab (fun n => (S n).1) (fun n => (len n).1)
    (fun n => ⟨_, by rw [S_succ]; rfl⟩) m k h
theorem st2 (m k : ℕ) (h : k ≤ m) : (S m).2.1.getD k 0 = (S k).2.1.getD k 0 :=
  stab (fun n => (S n).2.1) (fun n => (len n).2.1)
    (fun n => ⟨_, by rw [S_succ]; rfl⟩) m k h
theorem st3 (m k : ℕ) (h : k ≤ m) : (S m).2.2.1.getD k 0 = (S k).2.2.1.getD k 0 :=
  stab (fun n => (S n).2.2.1) (fun n => (len n).2.2.1)
    (fun n => ⟨_, by rw [S_succ]; rfl⟩) m k h
theorem st4 (m k : ℕ) (h : k ≤ m) : (S m).2.2.2.1.getD k 0 = (S k).2.2.2.1.getD k 0 :=
  stab (fun n => (S n).2.2.2.1) (fun n => (len n).2.2.2.1)
    (fun n => ⟨_, by rw [S_succ]; rfl⟩) m k h
theorem st5 (m k : ℕ) (h : k ≤ m) : (S m).2.2.2.2.getD k 0 = (S k).2.2.2.2.getD k 0 :=
  stab (fun n => (S n).2.2.2.2) (fun n => (len n).2.2.2.2)
    (fun n => ⟨_, by rw [S_succ]; rfl⟩) m k h

def al (k : ℕ) : ℤ := (S k).1.getD k 0
def io (k : ℕ) : ℤ := (S k).2.1.getD k 0
def i2 (k : ℕ) : ℤ := (S k).2.2.1.getD k 0
def i3 (k : ℕ) : ℤ := (S k).2.2.2.1.getD k 0
def qq (k : ℕ) : ℤ := (S k).2.2.2.2.getD k 0

theorem al_zero : al 0 = 1 := rfl
theorem io_zero : io 0 = 1 := rfl

theorem al_succ (n : ℕ) : al (n + 1) = ∑ i ∈ Finset.range (n + 1), al i * qq (n - i) := by
  have e : (S (n + 1)).1 = (S n).1 ++ [cv (S n).1 (S n).2.2.2.2 ((S n).1.length - 1)] := by
    rw [S_succ]; rfl
  unfold al
  rw [e, List.getD_append_right _ _ _ _ (by rw [(len n).1]), (len n).1]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero, cv]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [st1 0 n i (by omega), st5 n (n - i) (by omega)]
  rfl

theorem io_succ (n : ℕ) :
    io (n + 1) = -∑ i ∈ Finset.range (n + 1), al (i + 1) * io (n - i) := by
  have e : (S (n + 1)).2.1 = (S n).2.1 ++ [-∑ i ∈ Finset.range (S n).1.length,
      (S (n + 1)).1.getD (i + 1) 0 * (S n).2.1.getD ((S n).1.length - 1 - i) 0] := by
    rw [S_succ]; rfl
  unfold io
  rw [e, List.getD_append_right _ _ _ _ (by rw [(len n).2.1]), (len n).2.1, (len n).1]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [st1 0 (n + 1) (i + 1) (by omega), st2 n (n - i) (by omega)]
  rfl

theorem i2_eq (n : ℕ) : i2 n = ∑ i ∈ Finset.range (n + 1), io i * io (n - i) := by
  cases n with
  | zero => rfl
  | succ n =>
    have e : (S (n + 1)).2.2.1 = (S n).2.2.1 ++ [cv (S (n + 1)).2.1 (S (n + 1)).2.1 (S n).1.length] := by
      rw [S_succ]; rfl
    unfold i2
    rw [e, List.getD_append_right _ _ _ _ (by rw [(len n).2.2.1]), (len n).2.2.1, (len n).1]
    simp only [Nat.sub_self, List.getD_cons_zero, cv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [st2 (n + 1) i (by omega), st2 (n + 1) (n + 1 - i) (by omega)]
    rfl

theorem i3_eq (n : ℕ) : i3 n = ∑ i ∈ Finset.range (n + 1), i2 i * io (n - i) := by
  cases n with
  | zero => rfl
  | succ n =>
    have e : (S (n + 1)).2.2.2.1 = (S n).2.2.2.1 ++ [cv (S (n + 1)).2.2.1 (S (n + 1)).2.1 (S n).1.length] := by
      rw [S_succ]; rfl
    unfold i3
    rw [e, List.getD_append_right _ _ _ _ (by rw [(len n).2.2.2.1]), (len n).2.2.2.1, (len n).1]
    simp only [Nat.sub_self, List.getD_cons_zero, cv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [st3 (n + 1) i (by omega), st2 (n + 1) (n + 1 - i) (by omega)]
    rfl

theorem qq_eq (n : ℕ) : qq n = |i3 n| := by
  cases n with
  | zero => rfl
  | succ n =>
    have e : (S (n + 1)).2.2.2.2 = (S n).2.2.2.2 ++ [|(S (n + 1)).2.2.2.1.getD (S n).1.length 0|] := by
      rw [S_succ]; rfl
    unfold qq
    rw [e, List.getD_append_right _ _ _ _ (by rw [(len n).2.2.2.2]), (len n).2.2.2.2, (len n).1]
    simp only [Nat.sub_self, List.getD_cons_zero]
    rfl

noncomputable def ps (c : ℕ → ℤ) : PowerSeries (ZMod 2) := mk fun n => (c n : ZMod 2)

theorem coeff_ps_mul (c d : ℕ → ℤ) (n : ℕ) :
    coeff n (ps c * ps d) = ((∑ i ∈ Finset.range (n + 1), c i * d (n - i) : ℤ) : ZMod 2) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  simp [ps]

theorem hA : ps al = 1 + X * (ps al * ps qq) := by
  ext n
  cases n with
  | zero => simp [ps, al_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_ps_mul, ← al_succ]
    simp [ps, coeff_one]

theorem hAI : ps al * ps io = 1 := by
  ext n
  rw [coeff_ps_mul]
  cases n with
  | zero => simp [al_zero, io_zero]
  | succ n =>
    have : ∑ i ∈ Finset.range (n + 1 + 1), al i * io (n + 1 - i) = 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero, al_zero, one_mul]
      rw [io_succ]
      ring
    rw [this]; simp [coeff_one]

theorem hI2 : ps i2 = ps io * ps io := by
  ext n; rw [coeff_ps_mul, ← i2_eq]; simp [ps]

theorem hI3 : ps i3 = ps i2 * ps io := by
  ext n; rw [coeff_ps_mul, ← i3_eq]; simp [ps]

theorem cast_abs (z : ℤ) : ((|z| : ℤ) : ZMod 2) = (z : ZMod 2) := by
  rcases abs_choice z with h | h <;> rw [h]
  push_cast; exact ZMod.neg_eq_self_mod_two _

theorem hQ : ps qq = ps i3 := by
  ext n; simp only [ps, coeff_mk, qq_eq, cast_abs]

theorem hIF : ps io = F := by
  apply unique
  have h1 := hA
  rw [hQ, hI3, hI2] at h1
  have h2 := hAI
  have : ps al = 1 + X * ps io ^ 2 := by
    rw [h1]; linear_combination X * ps io ^ 2 * h2
  rw [← this, mul_comm]; exact h2

theorem coeff_al (m : ℕ) : ((al (m + 1) : ℤ) : ZMod 2) = if 2 ∣ m then fb (m / 2) else 0 := by
  have h1 := hA
  rw [hQ, hI3, hI2] at h1
  have : ps al = 1 + X * F ^ 2 := by
    rw [← hIF, h1]; linear_combination X * ps io ^ 2 * hAI
  have h := congrArg (coeff (m + 1)) this
  rw [map_add, coeff_succ_X_mul, coeff_sq] at h
  simpa [ps, coeff_one, F] using h

theorem mod_two_iff (z : ℤ) : z % 2 = 1 ↔ (z : ZMod 2) = 1 := by
  have e : (z : ZMod 2) = ((z % 2 : ℤ) : ZMod 2) := (ZMod.intCast_mod z 2).symm
  rw [e]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> rw [h] <;> decide

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA380711.a_odd_iff := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha : a (m + 1) = al (m + 1) := rfl
  rw [ha, mod_two_iff, coeff_al]
  by_cases hm : 2 ∣ m
  · obtain ⟨f, rfl⟩ := hm
    rw [if_pos (dvd_mul_right 2 f), show 2 * f / 2 = f by omega]
    constructor
    · intro h
      refine ⟨f, ?_, rfl⟩
      show P f
      unfold fb at h
      split_ifs at h with hP
      · exact hP
      · exact absurd h (by decide)
    · rintro ⟨g, hg, hfg⟩
      obtain rfl : g = f := by omega
      simp [fb, show P g from hg]
  · rw [if_neg hm]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨g, -, hg⟩; exact absurd ⟨g, by omega⟩ hm
