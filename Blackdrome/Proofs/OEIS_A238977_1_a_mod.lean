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
import Blackdrome.Statements.OEIS_A238977_1

namespace BdSol
open OeisA238977 Finset

lemma inv_rec (m : ℕ) : inv (m + 2) = inv (m + 1) + (m + 1) * inv m := by
  simp only [inv, invPair]

lemma inv_zero : inv 0 = 1 := rfl
lemma inv_one : inv 1 = 1 := rfl

def dd : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * dd k

def f (m k : ℕ) : ℕ := m.choose (2 * k) * dd k

def S (m : ℕ) : ℕ := ∑ k ∈ range (m + 1), f m k

lemma f_rec (m k : ℕ) : f (m + 2) (k + 1) = f (m + 1) (k + 1) + (m + 1) * f m k := by
  have h1 : (m + 2).choose (2 * (k + 1)) = (m + 1).choose (2 * k + 1) + (m + 1).choose (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ']
  have h2 := Nat.add_one_mul_choose_eq m (2 * k)
  simp only [f, dd, h1]
  have : (m + 1).choose (2 * k + 1) * ((2 * k + 1) * dd k) = (m + 1) * (m.choose (2 * k) * dd k) := by
    rw [← mul_assoc, ← h2]; ring
  rw [add_mul, this]; ring

lemma f_zero (m : ℕ) : f m 0 = 1 := by simp [f, dd]

lemma f_big (m k : ℕ) (h : m < 2 * k) : f m k = 0 := by
  simp [f, Nat.choose_eq_zero_of_lt h]

lemma S_rec (m : ℕ) : S (m + 2) = S (m + 1) + (m + 1) * S m := by
  have hL : S (m + 2) = 1 + ∑ k ∈ range (m + 2), f (m + 2) (k + 1) := by
    rw [S, Finset.sum_range_succ', f_zero]; ring
  have hA : S (m + 1) = 1 + ∑ k ∈ range (m + 1), f (m + 1) (k + 1) := by
    rw [S, Finset.sum_range_succ', f_zero]; ring
  have hB : ∑ k ∈ range (m + 2), f (m + 1) (k + 1) = ∑ k ∈ range (m + 1), f (m + 1) (k + 1) := by
    rw [Finset.sum_range_succ, f_big (m + 1) (m + 1 + 1) (by omega)]; simp
  have hC : ∑ k ∈ range (m + 2), f m k = S m := by
    rw [S, Finset.sum_range_succ (f m) (m + 1), f_big m (m + 1) (by omega)]; simp
  rw [hL, hA]
  simp only [f_rec, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hB, hC]; ring

lemma invPair_eq (m : ℕ) : invPair m = (S m, S (m + 1)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [invPair, ih, Prod.mk.injEq, true_and]
    rw [S_rec]

lemma inv_eq (m : ℕ) : inv m = S m := by simp [inv, invPair_eq]

lemma dd_dvd (k j : ℕ) (hj : j < k) : (2 * j + 1) ∣ dd k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [dd]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact Dvd.dvd.mul_left (ih h) _
    · subst h; exact Dvd.intro _ rfl

lemma n_dvd_f (n k : ℕ) (hn : Odd n) : n ∣ f n (k + 1) := by
  have hn0 : 0 < n := hn.pos
  set C := n.choose (2 * (k + 1))
  have h1 : n ∣ C * (2 * (k + 1)) := by
    obtain ⟨n0, hn0'⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
    have := Nat.add_one_mul_choose_eq n0 (2 * k + 1)
    refine ⟨n0.choose (2 * k + 1), ?_⟩
    have e : C = (n0 + 1).choose (2 * k + 1 + 1) := by
      simp only [C, hn0']; ring_nf
    rw [e, hn0', this]; ring
  have hc2 : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hn
  have h2 : n ∣ C * (k + 1) := by
    have : C * (2 * (k + 1)) = 2 * (C * (k + 1)) := by ring
    rw [this] at h1
    exact hc2.dvd_of_dvd_mul_left h1
  set g := Nat.gcd n (k + 1) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  have hcop := Nat.coprime_div_gcd_div_gcd (m := n) (n := k + 1) hgpos
  have hn' : n = (n / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n (k + 1))).symm
  have hk' : k + 1 = ((k + 1) / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n (k + 1))).symm
  have h3 : n / g ∣ C := by
    have : (n / g) * g ∣ (C * ((k + 1) / g)) * g := by
      rw [← hn', mul_assoc, ← hk']; exact h2
    have := Nat.dvd_of_mul_dvd_mul_right hgpos this
    exact hcop.dvd_of_dvd_mul_right this
  have hgodd : Odd g := Odd.of_dvd_nat hn (Nat.gcd_dvd_left n (k + 1))
  have hgle : g ≤ k + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n (k + 1))
  obtain ⟨j, hj⟩ := hgodd
  have h4 : g ∣ dd (k + 1) := by
    rw [hj]; exact dd_dvd (k + 1) j (by omega)
  have := mul_dvd_mul h3 h4
  rw [← hn'] at this
  exact this

lemma inv_modn (n : ℕ) (hn : Odd n) : ∃ q, inv n = 1 + n * q := by
  rw [inv_eq, S, Finset.sum_range_succ', f_zero]
  have : n ∣ ∑ k ∈ range n, f n (k + 1) := Finset.dvd_sum (fun k _ => n_dvd_f n k hn)
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by rw [hq]; ring⟩

lemma inv_mod3 (t : ℕ) : inv (3 * t) % 3 = 1 ∧ inv (3 * t + 1) % 3 = 1 ∧ inv (3 * t + 2) % 3 = 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e3 : inv (3 * (t + 1)) = inv (3 * t + 2) + (3 * t + 2) * inv (3 * t + 1) := by
      rw [show 3 * (t + 1) = (3 * t + 1) + 2 by ring, inv_rec]
    have e4 : inv (3 * (t + 1) + 1) = inv (3 * (t + 1)) + (3 * t + 3) * inv (3 * t + 2) := by
      rw [show 3 * (t + 1) + 1 = (3 * t + 2) + 2 by ring, inv_rec]
      rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring]
    have e5 : inv (3 * (t + 1) + 2) = inv (3 * (t + 1) + 1) + (3 * t + 4) * inv (3 * (t + 1)) := by
      rw [inv_rec]; ring_nf
    have m2 : (3 * t + 2) % 3 = 2 := by omega
    have m3 : (3 * t + 3) % 3 = 0 := by omega
    have m4 : (3 * t + 4) % 3 = 1 := by omega
    have r3 : inv (3 * (t + 1)) % 3 = 1 := by
      rw [e3, Nat.add_mod, Nat.mul_mod, m2, h1, h2]; (try simp)
    have r4 : inv (3 * (t + 1) + 1) % 3 = 1 := by
      rw [e4, Nat.add_mod, Nat.mul_mod, m3, r3]; (try simp)
    have r5 : inv (3 * (t + 1) + 2) % 3 = 2 := by
      rw [e5, Nat.add_mod, Nat.mul_mod, m4, r3, r4]; (try simp)
    exact ⟨r3, r4, r5⟩

lemma inv_mod3' (j : ℕ) : inv (j + 3) % 3 = inv j % 3 := by
  obtain ⟨t, rfl | rfl | rfl⟩ : ∃ t, j = 3 * t ∨ j = 3 * t + 1 ∨ j = 3 * t + 2 :=
    ⟨j / 3, by omega⟩
  · rw [show 3 * t + 3 = 3 * (t + 1) by ring, (inv_mod3 _).1, (inv_mod3 _).1]
  · rw [show 3 * t + 1 + 3 = 3 * (t + 1) + 1 by ring, (inv_mod3 _).2.1, (inv_mod3 _).2.1]
  · rw [show 3 * t + 2 + 3 = 3 * (t + 1) + 2 by ring, (inv_mod3 _).2.2, (inv_mod3 _).2.2]

lemma inv_even (j : ℕ) : inv (j + 2) % 2 = 0 ∧ inv (j + 3) % 2 = 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by simpa using h1, ?_⟩
    rw [show j + 1 + 3 = (j + 2) + 2 by ring, inv_rec, Nat.add_mod, Nat.mul_mod,
      show j + 2 + 1 = j + 3 by ring, h1, h0]
    simp

lemma inv_mono (j : ℕ) : inv j ≤ inv (j + 1) := by
  cases j with
  | zero => decide
  | succ j => rw [inv_rec]; omega

lemma key (m : ℕ) : 3 * a (m + 1 + 3) = (2 * (m + 1) + 3) * inv (m + 1) + (m + 1) * (m + 1 + 3) * inv m := by
  have e2 : inv (m + 2) = inv (m + 1) + (m + 1) * inv m := inv_rec m
  have e3 : inv (m + 3) = inv (m + 2) + (m + 2) * inv (m + 1) := inv_rec (m + 1)
  have e4 : inv (m + 4) = inv (m + 3) + (m + 3) * inv (m + 2) := inv_rec (m + 2)
  have hD : inv (m + 4) = inv (m + 1) + ((2 * (m + 1) + 3) * inv (m + 1) + (m + 1) * (m + 1 + 3) * inv m) := by
    rw [e4, e3, e2]; ring
  have h3 := inv_mod3' (m + 1)
  have ha : a (m + 1 + 3) = (inv (m + 4) - inv (m + 1)) / 3 := by
    simp only [a, show m + 1 + 3 - 3 = m + 1 by omega, show m + 1 + 3 = m + 4 by ring]
  rw [ha, hD]
  rw [show m + 1 + 3 = m + 4 by ring, hD] at h3
  generalize (2 * (m + 1) + 3) * inv (m + 1) + (m + 1) * (m + 4) * inv m = E at *
  generalize inv (m + 1) = X at *
  omega

end BdSol

open BdSol OeisA238977 in
theorem solution : type_of% @_root_.OeisA238977.a_mod := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk := key m
  generalize hY : inv m = Y at hk
  generalize hN : m + 1 = n at hk ⊢
  generalize hAA : OeisA238977.a (n + 3) = A at hk ⊢
  have hn1 : 1 ≤ n := by omega
  rcases Nat.even_or_odd n with hev | hodd
  ·
    obtain ⟨r, rfl⟩ := hev
    have hr : 1 ≤ r := by omega
    obtain ⟨x, hx⟩ : ∃ x, inv (r + r) = 2 * x := by
      have := (inv_even (r + r - 2)).1
      rw [show r + r - 2 + 2 = r + r by omega] at this
      exact ⟨inv (r + r) / 2, by omega⟩
    rw [hx] at hk
    have hk2 : 3 * A = 2 * ((2 * (r + r) + 3) * x + r * (r + r + 3) * Y) := by rw [hk]; ring
    generalize (2 * (r + r) + 3) * x + r * (r + r + 3) * Y = K at hk2
    constructor
    · intro h
      have h2 : A ≡ 1 [MOD 2] := Nat.ModEq.of_mul_right r (by rwa [show 2 * r = r + r by ring])
      unfold Nat.ModEq at h2
      omega
    · intro h
      have : 2 ∣ Nat.gcd (r + r) 6 := Nat.dvd_gcd ⟨r, by ring⟩ (by norm_num)
      rw [h] at this
      omega
  · obtain ⟨q, hq⟩ := inv_modn n hodd
    rw [hq] at hk
    have hkz : (3 : ℤ) * A = (2 * n + 3) * (1 + n * q) + n * (n + 3) * Y := by
      have := congrArg (Nat.cast : ℕ → ℤ) hk
      push_cast at this
      linear_combination this
    by_cases h3 : 3 ∣ n
    · obtain ⟨t, rfl⟩ := h3
      have ht : 1 ≤ t := by omega
      constructor
      · intro h
        rw [Nat.modEq_iff_dvd] at h
        push_cast at h hkz
        have hA : (A : ℤ) = (2 * t + 1) * (1 + 3 * t * q) + t * (3 * t + 3) * Y := by
          have h0 : (3 : ℤ) * ((A : ℤ) - ((2 * t + 1) * (1 + 3 * t * q) + t * (3 * t + 3) * Y)) = 0 := by
            linear_combination hkz
          have := (mul_eq_zero.mp h0).resolve_left (by norm_num)
          linear_combination this
        have h2 : (3 * (t : ℤ)) ∣ 2 * t := by
          have e : (2 * (t : ℤ)) = -(1 - (A : ℤ)) - 3 * t * ((2 * t + 1) * q + (t + 1) * Y) := by
            linear_combination (-1 : ℤ) * hA
          rw [e]
          exact dvd_sub (dvd_neg.mpr h) (dvd_mul_right _ _)
        have := Int.le_of_dvd (by positivity) h2
        have : (1 : ℤ) ≤ t := by exact_mod_cast ht
        linarith
      · intro h
        have : 3 ∣ Nat.gcd (3 * t) 6 := Nat.dvd_gcd ⟨t, by ring⟩ (by norm_num)
        rw [h] at this
        omega
    · have hc3 : Nat.Coprime n 3 := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
      have hc2 : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
      constructor
      · intro _
        exact Nat.Coprime.mul_right hc2 hc3
      · intro _
        rw [Nat.modEq_iff_dvd]
        have hic : IsCoprime (n : ℤ) ((3 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc3
        push_cast at hic
        apply hic.dvd_of_dvd_mul_right
        refine ⟨-(2 + (2 * n + 3) * q + (n + 3) * Y), ?_⟩
        push_cast
        linear_combination (-1 : ℤ) * hkz
