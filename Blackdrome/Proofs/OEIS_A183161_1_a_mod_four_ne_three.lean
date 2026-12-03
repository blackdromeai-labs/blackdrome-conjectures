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

public import Blackdrome.Statements.OEIS_A183161_1
import Blackdrome.Statements.OEIS_A183161_1

open Finset OeisA183161

namespace BdrSol

lemma two_zmod (x y : ℕ) (h : x % 2 = y % 2) : (2 : ZMod 4) * x = 2 * y := by
  have : ((2 * x : ℕ) : ZMod 4) = ((2 * y : ℕ) : ZMod 4) := by
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by omega)
  simpa using this

lemma lucas (n k : ℕ) :
    n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 :=
  Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

lemma lucas' (n k a b c d : ℕ) (h1 : n % 2 = a) (h2 : k % 2 = b) (h3 : n / 2 = c)
    (h4 : k / 2 = d) : n.choose k % 2 = (a.choose b * c.choose d) % 2 := by
  rw [lucas, h1, h2, h3, h4]

lemma even_odd (a b : ℕ) : (2 * a).choose (2 * b + 1) % 2 = 0 := by
  rw [lucas' _ _ 0 1 a b (by omega) (by omega) (by omega) (by omega)]
  simp

lemma choose_two (a b : ℕ) : (((2 * a).choose (2 * b) : ℕ) : ZMod 4) = (a.choose b : ℕ) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt, Nat.mul_add]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have e : (2 * (a + 1)).choose (2 * (b + 1)) =
          (2 * a).choose (2 * b) + 2 * (2 * a).choose (2 * b + 1)
            + (2 * a).choose (2 * (b + 1)) := by
        rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
          Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ']
        ring
      have z : (2 : ZMod 4) * ((2 * a).choose (2 * b + 1) : ℕ) = 0 := by
        rw [two_zmod _ 0 (by simpa using even_odd a b)]; simp
      rw [e, Nat.choose_succ_succ' a b]
      push_cast [Nat.cast_add, Nat.cast_mul]
      rw [z, ih b, ih (b + 1)]
      ring

def c4 (i : ℕ) : ZMod 4 := ((2 * i).choose i : ℕ)

lemma c4_even (i : ℕ) : c4 (2 * i) = c4 i := by
  unfold c4; exact choose_two (2 * i) i

lemma c4_odd (i : ℕ) (hi : i ≠ 0) : c4 (2 * i + 1) = 0 := by
  unfold c4
  have e : (2 * (2 * i + 1)).choose (2 * i + 1) = 2 * (4 * i + 1).choose (2 * i) := by
    have h := Nat.add_one_mul_choose_eq (4 * i + 1) (2 * i)
    rw [show 2 * (2 * i + 1) = 4 * i + 1 + 1 by ring]
    have : (4 * i + 1 + 1) = 2 * (2 * i + 1) := by ring
    rw [this] at h ⊢
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * i + 1 by omega)
    rw [← h]; ring
  have p : (4 * i + 1).choose (2 * i) % 2 = 0 := by
    rw [lucas' _ _ 1 0 (2 * i) i (by omega) (by omega) (by omega) (by omega)]
    have : (2 * i).choose i % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h := Nat.add_one_mul_choose_eq (2 * j + 1) j
      have h2 : (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1).choose j := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < j + 1 by omega)
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, ← h]; ring
      omega
    simpa using this
  rw [e, Nat.cast_mul, Nat.cast_two, two_zmod _ 0 (by simpa using p)]
  simp

lemma sum_split (f : ℕ → ZMod 4) (M : ℕ) :
    ∑ i ∈ range (2 * M), f i = ∑ i ∈ range M, (f (2 * i) + f (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ M]
    ring

lemma sum_c4 (N : ℕ) (w : ℕ → ZMod 4) :
    ∑ i ∈ range (2 ^ N), w i * c4 i = w 0 + 2 * ∑ j ∈ range N, w (2 ^ j) := by
  induction N generalizing w with
  | zero => simp [c4]
  | succ N ih =>
    rw [pow_succ', sum_split, sum_add_distrib]
    simp only [c4_even]
    rw [ih (fun i => w (2 * i))]
    have h : ∑ i ∈ range (2 ^ N), w (2 * i + 1) * c4 (2 * i + 1) = w 1 * 2 := by
      rw [sum_eq_single 0]
      · have : c4 1 = 2 := by
          show (((2 * 1).choose 1 : ℕ) : ZMod 4) = 2
          rw [mul_one, Nat.choose_one_right, Nat.cast_ofNat]
        simp [this]
      · intro b _ hb; rw [c4_odd b hb, mul_zero]
      · intro h; exact absurd (mem_range.2 (Nat.two_pow_pos N)) h
    rw [h, sum_range_succ' _ N]
    simp only [pow_succ', mul_zero, pow_zero]
    ring

lemma tri_mod (k n : ℕ) (hk : k ≤ n) :
    ((tri k : ℕ) : ZMod 4) = 1 + 2 * ∑ j ∈ range n, ((k.choose (2 ^ (j + 1)) : ℕ) : ZMod 4) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have h : ((tri k : ℕ) : ZMod 4) = ∑ i ∈ range (2 ^ n), ((k.choose (2 * i) : ℕ) : ZMod 4) * c4 i := by
    unfold tri c4
    push_cast
    apply sum_subset
    · intro x hx
      rw [mem_range] at hx ⊢; omega
    · intro x _ hx
      rw [mem_range] at hx
      rw [Nat.choose_eq_zero_of_lt (show k < 2 * x by omega)]; simp
  rw [h, sum_c4 n (fun i => ((k.choose (2 * i) : ℕ) : ZMod 4))]
  simp [pow_succ']

lemma conv (r M n : ℕ) :
    ∑ k ∈ range (n + 1), k.choose r * (M + (n - k)).choose M = (n + M + 1).choose (M + r + 1) := by
  induction M generalizing n with
  | zero =>
    induction n with
    | zero =>
      cases r with
      | zero => simp
      | succ r => simp [Nat.choose_eq_zero_of_lt]
    | succ n ih =>
      rw [sum_range_succ]
      simp only [Nat.choose_zero_right, mul_one] at ih ⊢
      rw [ih]
      simp only [Nat.add_zero, Nat.zero_add]
      rw [Nat.choose_succ_succ' (n + 1) r]
      ring
  | succ M ihM =>
    induction n with
    | zero =>
      cases r with
      | zero => simp
      | succ r =>
        simp [Nat.choose_eq_zero_of_lt (show M + 1 + 1 < M + 1 + (r + 1) + 1 by omega)]
    | succ n ih =>
      have key : ∑ k ∈ range (n + 1 + 1), k.choose r * (M + 1 + (n + 1 - k)).choose (M + 1)
          = ∑ k ∈ range (n + 1 + 1), k.choose r * (M + (n + 1 - k)).choose M
            + ∑ k ∈ range (n + 1), k.choose r * (M + 1 + (n - k)).choose (M + 1) := by
        have h1 : ∀ k ∈ range (n + 1 + 1),
            k.choose r * (M + 1 + (n + 1 - k)).choose (M + 1)
            = k.choose r * (M + (n + 1 - k)).choose M
              + k.choose r * (M + (n + 1 - k)).choose (M + 1) := by
          intro k _
          rw [show M + 1 + (n + 1 - k) = (M + (n + 1 - k)) + 1 by omega,
            Nat.choose_succ_succ', mul_add]
        rw [sum_congr rfl h1, sum_add_distrib]
        congr 1
        rw [sum_range_succ _ (n + 1)]
        rw [show (M + (n + 1 - (n + 1))).choose (M + 1) = 0 from
          Nat.choose_eq_zero_of_lt (by omega), mul_zero, add_zero]
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        rw [show M + (n + 1 - k) = M + 1 + (n - k) by omega]
      rw [key, ihM, ih]
      rw [show n + 1 + (M + 1) + 1 = (n + M + 2) + 1 by omega,
        show M + 1 + r + 1 = (M + r + 1) + 1 by omega,
        Nat.choose_succ_succ' (n + M + 2) (M + r + 1)]
      congr 2 <;> omega

def f (n r : ℕ) : ℕ := if r ≤ n then (3 * n).choose (n - r) else 0

def Q (n N : ℕ) : ℕ := ∑ j ∈ range N, f n (2 ^ (j + 1))

lemma Q_stable (n N : ℕ) (h : n ≤ N) : Q n N = Q n n := by
  unfold Q
  symm
  apply sum_subset (range_mono h)
  intro x _ hx
  rw [mem_range] at hx
  have : x < 2 ^ x := Nat.lt_two_pow_self
  have : 2 ^ x ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold f
  rw [if_neg (by omega)]

lemma formula (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℕ) : ZMod 4) = (2 * n + 1) * ((3 * n).choose n : ℕ) + 2 * (Q n n : ℕ) := by
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = 2 * n := ⟨2 * n - 1, by omega⟩
  let A : ℕ → ℕ := fun m => (M + m).choose M
  let B : ℕ → ℕ := fun m => if m = 0 then 0 else (M + m).choose (M + 1)
  have term : ∀ k ∈ range (n + 1),
      ((tri k * (3 * n - k).choose (n - k) * (2 * k) / (3 * n - k) : ℕ) : ℤ)
        = (tri k : ℤ) * ((A (n - k) : ℤ) - 2 * (B (n - k) : ℤ)) := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨m, hm⟩ : ∃ m, m = n - k := ⟨_, rfl⟩
    have hN : 3 * n - k = M + m + 1 := by omega
    have hk2 : (k : ℤ) = n - m := by omega
    have hMz : (M : ℤ) = 2 * n - 1 := by omega
    rw [← hm, hN]
    have key : (((M + m + 1).choose m : ℕ) : ℤ) * (2 * k)
        = ((A m : ℤ) - 2 * (B m : ℤ)) * (M + m + 1 : ℕ) := by
      rcases m with _ | p
      · have : k = n := by omega
        subst this
        simp [A, B]
        omega
      · have hB : B (p + 1) = (M + p + 1).choose p := by
          simp only [B, if_neg (Nat.succ_ne_zero p)]
          rw [show M + (p + 1) = M + p + 1 by omega]
          exact Nat.choose_symm_of_eq_add (by omega)
        have hA : A (p + 1) = (M + p + 1).choose (p + 1) := by
          simp only [A]
          rw [show M + (p + 1) = M + p + 1 by omega]
          exact Nat.choose_symm_of_eq_add (by omega)
        have h1 : (M + (p + 1) + 1).choose (p + 1) = B (p + 1) + A (p + 1) := by
          rw [hA, hB, show M + (p + 1) + 1 = (M + p + 1) + 1 by omega, Nat.choose_succ_succ']
        have h2 : (M + (p + 1) + 1) * B (p + 1) = (M + (p + 1) + 1).choose (p + 1) * (p + 1) := by
          rw [hB]
          exact Nat.add_one_mul_choose_eq (M + p + 1) p
        have h1z := congrArg (fun x : ℕ => (x : ℤ)) h1
        have h2z := congrArg (fun x : ℕ => (x : ℤ)) h2
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h1z h2z ⊢
        rw [hk2]
        push_cast
        linear_combination (3 : ℤ) * h2z + ((M : ℤ) + p + 2) * h1z
          - (((M + (p + 1) + 1).choose (p + 1) : ℕ) : ℤ) * hMz
    have hpos : ((M + m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    rw [Int.natCast_div]
    have : ((tri k * (M + m + 1).choose m * (2 * k) : ℕ) : ℤ)
        = (tri k : ℤ) * ((A m : ℤ) - 2 * (B m : ℤ)) * (M + m + 1 : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
      congr 1
    rw [this, Int.mul_ediv_cancel _ hpos]
  have hz : ((a n : ℕ) : ZMod 4) = ∑ k ∈ range (n + 1),
      (tri k : ZMod 4) * ((A (n - k) : ZMod 4) - 2 * (B (n - k) : ZMod 4)) := by
    have : ((a n : ℕ) : ℤ) = ∑ k ∈ range (n + 1),
        (tri k : ℤ) * ((A (n - k) : ℤ) - 2 * (B (n - k) : ℤ)) := by
      unfold a
      rw [if_neg (by omega), Nat.cast_sum]
      exact sum_congr rfl term
    have := congrArg (fun x : ℤ => (x : ZMod 4)) this
    simpa using this
  have expand : ∀ k ∈ range (n + 1),
      (tri k : ZMod 4) * ((A (n - k) : ZMod 4) - 2 * (B (n - k) : ZMod 4))
      = ((A (n - k) : ZMod 4) - 2 * (B (n - k) : ZMod 4))
        + 2 * ∑ j ∈ range n, ((k.choose (2 ^ (j + 1)) * A (n - k) : ℕ) : ZMod 4) := by
    intro k hk
    rw [mem_range] at hk
    rw [tri_mod k n (by omega)]
    simp only [Nat.cast_mul]
    rw [← sum_mul]
    have four : (4 : ZMod 4) = 0 := by decide
    linear_combination (-(∑ j ∈ range n, ((k.choose (2 ^ (j + 1)) : ℕ) : ZMod 4))
      * (B (n - k) : ZMod 4)) * four
  have sA : ∑ k ∈ range (n + 1), A (n - k) = (3 * n).choose n := by
    have h := conv 0 M n
    simp only [Nat.choose_zero_right, one_mul, Nat.add_zero] at h
    rw [show (∑ k ∈ range (n + 1), A (n - k)) = ∑ k ∈ range (n + 1), (M + (n - k)).choose M from rfl,
      h, show n + M + 1 = 3 * n by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have sB : ∑ k ∈ range (n + 1), B (n - k) = (3 * n).choose (n - 1) := by
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ]
    have h0 : B (p + 1 - (p + 1)) = 0 := by simp [B]
    rw [h0, add_zero]
    have h1 : ∀ k ∈ range (p + 1), B (p + 1 - k) = k.choose 0 * (M + 1 + (p - k)).choose (M + 1) := by
      intro k hk
      rw [mem_range] at hk
      simp only [B]
      rw [if_neg (by omega), Nat.choose_zero_right, one_mul,
        show M + (p + 1 - k) = M + 1 + (p - k) by omega]
    rw [sum_congr rfl h1, conv, show p + (M + 1) + 1 = 3 * (p + 1) by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have sC : ∀ r, ∑ k ∈ range (n + 1), k.choose r * A (n - k) = f n r := by
    intro r
    rw [show (∑ k ∈ range (n + 1), k.choose r * A (n - k))
      = ∑ k ∈ range (n + 1), k.choose r * (M + (n - k)).choose M from rfl, conv,
      show n + M + 1 = 3 * n by omega]
    unfold f
    split_ifs with h
    · exact Nat.choose_symm_of_eq_add (by omega)
    · exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hz, sum_congr rfl expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have e3 : (∑ j ∈ range n, ∑ k ∈ range (n + 1), ((k.choose (2 ^ (j + 1)) * A (n - k) : ℕ) : ZMod 4))
      = (Q n n : ZMod 4) := by
    unfold Q
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [← Nat.cast_sum, sC]
  rw [e3, ← Nat.cast_sum, ← Nat.cast_sum, sA, sB]
  congr 1
  have h : (3 * n).choose n * n = (3 * n).choose (n - 1) * (2 * n + 1) := by
    have h := Nat.choose_succ_right_eq (3 * n) (n - 1)
    rw [show n - 1 + 1 = n by omega, show 3 * n - (n - 1) = 2 * n + 1 by omega] at h
    exact h
  have hc := congrArg (fun x : ℕ => (x : ZMod 4)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hc
  have four : (4 : ZMod 4) = 0 := by decide
  linear_combination (2 : ZMod 4) * hc
    + ((((3 * n).choose (n - 1) : ℕ) : ZMod 4) * (n : ZMod 4)
      - (((3 * n).choose n : ℕ) : ZMod 4) * (n : ZMod 4)) * four

lemma odd_sq (n : ℕ) : (2 * (n : ZMod 4) + 1) * (2 * n + 1) = 1 := by
  have four : (4 : ZMod 4) = 0 := by decide
  linear_combination ((n : ZMod 4) * n + n) * four

lemma main (n : ℕ) : (3 * n).choose n % 2 = 1 →
    (2 * (n : ZMod 4) + 1) * ((3 * n).choose n : ℕ) + 2 * (Q n n : ℕ) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hodd
    have four : (4 : ZMod 4) = 0 := by decide
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [Q]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : m < 2 * m := by omega
      have hp : (3 * m).choose m % 2 = 1 := by
        rw [lucas' _ _ 0 0 (3 * m) m (by omega) (by omega) (by omega) (by omega)] at hodd
        simpa using hodd
      have IH := ih m hm hp
      have hC : (((3 * (2 * m)).choose (2 * m) : ℕ) : ZMod 4) = ((3 * m).choose m : ℕ) := by
        rw [show 3 * (2 * m) = 2 * (3 * m) by ring]; exact choose_two _ _
      have hf : ∀ j, f (2 * m) (2 ^ (j + 1)) % 2 = f m (2 ^ j) % 2 := by
        intro j
        unfold f
        rw [pow_succ']
        by_cases h : 2 ^ j ≤ m
        · rw [if_pos h, if_pos (by omega),
            lucas' _ _ 0 0 (3 * m) (m - 2 ^ j) (by omega) (by omega) (by omega) (by omega)]
          simp
        · rw [if_neg h, if_neg (by omega)]
      have hQ : Q (2 * m) (2 * m + 1) % 2 = (Q m (2 * m) + f m 1) % 2 := by
        have : f m 1 + Q m (2 * m) = ∑ j ∈ range (2 * m + 1), f m (2 ^ j) := by
          rw [sum_range_succ', add_comm]; simp [Q]
        rw [add_comm (Q m (2 * m)), this]
        unfold Q
        rw [sum_nat_mod]
        conv_rhs => rw [sum_nat_mod]
        simp only [hf]
      rw [Q_stable _ _ (by omega), Q_stable m _ (by omega)] at hQ
      have hf1 : f m 1 % 2 = m % 2 := by
        unfold f
        rw [if_pos (by omega)]
        have h := Nat.choose_succ_right_eq (3 * m) (m - 1)
        rw [show m - 1 + 1 = m by omega, show 3 * m - (m - 1) = 2 * m + 1 by omega] at h
        have h' := congrArg (· % 2) h
        simp only [Nat.mul_mod ((3 * m).choose m), Nat.mul_mod ((3 * m).choose (m - 1)), hp] at h'
        have e : (2 * m + 1) % 2 = 1 := by omega
        rw [e] at h'
        omega
      have h2 : (2 : ZMod 4) * (Q (2 * m) (2 * m) : ℕ) = 2 * ((Q m m + m : ℕ)) :=
        two_zmod _ _ (by omega)
      have h3 : (2 : ZMod 4) * ((m * (3 * m).choose m : ℕ)) = 2 * (m : ℕ) :=
        two_zmod _ _ (by rw [Nat.mul_mod, hp]; omega)
      rw [hC, h2]
      push_cast at IH h3 ⊢
      linear_combination IH + h3 + (m : ZMod 4) * four
    · rcases Nat.even_or_odd' m with ⟨m, rfl | rfl⟩
      swap
      · exfalso
        rw [lucas' _ _ 1 1 (6 * m + 4) (2 * m + 1) (by omega) (by omega) (by omega) (by omega),
          Nat.mul_mod,
          lucas' (6 * m + 4) _ 0 1 (3 * m + 2) m (by omega) (by omega) (by omega) (by omega)] at hodd
        simp at hodd
      rw [show 2 * (2 * m) + 1 = 4 * m + 1 by ring] at hodd ih ⊢
      have hm : m < 4 * m + 1 := by omega
      have hp : (3 * m).choose m % 2 = 1 := by
        rw [lucas' _ _ 1 1 (6 * m + 1) (2 * m) (by omega) (by omega) (by omega) (by omega),
          Nat.mul_mod,
          lucas' (6 * m + 1) _ 1 0 (3 * m) m (by omega) (by omega) (by omega) (by omega)] at hodd
        simpa using hodd
      have IH := ih m hm hp
      have h1 : (3 * (4 * m + 1)).choose (4 * m + 1) * (4 * m + 1)
          = (12 * m + 3) * (2 * (6 * m + 1)).choose (2 * (2 * m)) := by
        rw [show 3 * (4 * m + 1) = (12 * m + 2) + 1 by ring,
          show 2 * (6 * m + 1) = 12 * m + 2 by ring, show 2 * (2 * m) = 4 * m by ring,
          ← Nat.add_one_mul_choose_eq]
      have h2 : (2 * (3 * m)).choose (2 * m) * (6 * m + 1)
          = (6 * m + 1).choose (2 * m) * (4 * m + 1) := by
        have h := Nat.choose_mul_succ_eq (6 * m) (2 * m)
        rw [show 6 * m + 1 - 2 * m = 4 * m + 1 by omega] at h
        rw [show 2 * (3 * m) = 6 * m by ring]; exact h
      have c1 := congrArg (fun x : ℕ => (x : ZMod 4)) h1
      have c2 := congrArg (fun x : ℕ => (x : ZMod 4)) h2
      simp only [Nat.cast_mul (α := ZMod 4), choose_two] at c1 c2
      push_cast at c1 c2
      have hf : ∀ j, f (4 * m + 1) (2 ^ (j + 1 + 1)) % 2 = f m (2 ^ j) % 2 := by
        intro j
        unfold f
        rw [pow_succ', pow_succ']
        by_cases h : 2 ^ j ≤ m
        · rw [if_pos h, if_pos (by omega),
            lucas' _ _ 1 1 (6 * m + 1) (2 * (m - 2 ^ j)) (by omega) (by omega) (by omega) (by omega),
            Nat.mul_mod,
            lucas' (6 * m + 1) _ 1 0 (3 * m) (m - 2 ^ j) (by omega) (by omega) (by omega) (by omega)]
          simp
        · rw [if_neg h, if_neg (by omega)]
      have hf0 : f (4 * m + 1) (2 ^ (0 + 1)) % 2 = f m 1 % 2 := by
        unfold f
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp
        rw [if_pos (by omega), if_pos (by omega),
          show 4 * m + 1 - 2 ^ (0 + 1) = 4 * m - 1 by norm_num; omega,
          lucas' _ _ 1 1 (6 * m + 1) (2 * m - 1) (by omega) (by omega) (by omega) (by omega),
          Nat.mul_mod,
          lucas' (6 * m + 1) _ 1 1 (3 * m) (m - 1) (by omega) (by omega) (by omega) (by omega)]
        simp
      have hQ : Q (4 * m + 1) (4 * m + 1 + 1 + 1) % 2 = (Q m (4 * m + 1) + 2 * f m 1) % 2 := by
        have e1 : f m 1 + Q m (4 * m + 1) = ∑ j ∈ range (4 * m + 1 + 1), f m (2 ^ j) := by
          rw [sum_range_succ' _ (4 * m + 1), add_comm]; simp [Q]
        have e2 : Q (4 * m + 1) (4 * m + 1 + 1 + 1)
            = (∑ j ∈ range (4 * m + 1 + 1), f (4 * m + 1) (2 ^ (j + 1 + 1)))
              + f (4 * m + 1) (2 ^ (0 + 1)) := by
          unfold Q; rw [sum_range_succ']
        have e3 : (∑ j ∈ range (4 * m + 1 + 1), f (4 * m + 1) (2 ^ (j + 1 + 1))) % 2
            = (∑ j ∈ range (4 * m + 1 + 1), f m (2 ^ j)) % 2 := by
          rw [sum_nat_mod]
          conv_rhs => rw [sum_nat_mod]
          simp only [hf]
        omega
      rw [Q_stable _ _ (by omega), Q_stable m _ (by omega)] at hQ
      have h4 : (2 : ZMod 4) * (Q (4 * m + 1) (4 * m + 1) : ℕ) = 2 * (Q m m : ℕ) :=
        two_zmod _ _ (by omega)
      rw [h4]
      have goal1 : (2 * ((4 * m + 1 : ℕ) : ZMod 4) + 1)
            * ((3 * (4 * m + 1)).choose (4 * m + 1) : ℕ)
          = (2 * (m : ZMod 4) + 1) * ((3 * m).choose m : ℕ) := by
        set X : ZMod 4 := (((3 * (4 * m + 1)).choose (4 * m + 1) : ℕ) : ZMod 4)
        set Y : ZMod 4 := (((6 * m + 1).choose (2 * m) : ℕ) : ZMod 4)
        set Z : ZMod 4 := (((3 * m).choose m : ℕ) : ZMod 4)
        have e1 : X = 3 * Y := by
          linear_combination c1 + (-(m : ZMod 4) * X + 3 * (m : ZMod 4) * Y) * four
        have e2 : Y = (2 * (m : ZMod 4) + 1) * Z := by
          linear_combination -c2 + ((m : ZMod 4) * Z - (m : ZMod 4) * Y) * four
        push_cast
        rw [e1, e2]
        linear_combination ((2 * (m : ZMod 4) + 1) * Z * (6 * m + 2)) * four
      rw [goal1]; exact IH

end BdrSol

public theorem solution : type_of% @_root_.OeisA183161.a_mod_four_ne_three := by
  intro n h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [a_0] at h; omega
  have h3 : ((a n : ℕ) : ZMod 4) = 3 := by
    have : ((a n : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by omega)
    simpa using this
  rw [BdrSol.formula n hn] at h3
  rcases Nat.mod_two_eq_zero_or_one ((3 * n).choose n) with he | ho
  · obtain ⟨t, ht⟩ : ∃ t, (3 * n).choose n = 2 * t := ⟨(3 * n).choose n / 2, by omega⟩
    rw [ht] at h3
    have k2 : ∀ x y z : ZMod 4, x * (2 * y) + 2 * z ≠ 3 := by decide
    push_cast at h3
    exact k2 _ _ _ h3
  · rw [BdrSol.main n ho] at h3
    exact absurd h3 (by decide)
