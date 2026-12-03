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
import Blackdrome.Statements.OEIS_A000071_1

namespace BdrA000071

theorem key {R : Type*} [CommRing R] (A B u v : R) (hAB : A * B = 1) (hd : A - B = 1)
    (huv : u * v = 1) (hs : u + v = A + B) (j : ℕ) : u ^ j + v ^ j = A ^ j + B ^ j := by
  have he : (u - B) * (u - B) = u - B := by
    linear_combination -huv + u * hs + hAB + (u - B) * hd
  have hA : A = B + 1 := by linear_combination hd
  subst hA
  obtain ⟨e, rfl⟩ : ∃ e, u = B + e := ⟨u - B, by ring⟩
  have hv : v = B + 1 - e := by linear_combination hs
  subst hv
  have he' : e * e = e := by linear_combination he
  have h1 : ∀ j : ℕ, (B + e) ^ j = (B + 1) ^ j * e + B ^ j * (1 - e) := by
    intro j
    induction j with
    | zero => ring
    | succ j ih =>
      rw [pow_succ, ih]
      linear_combination ((B + 1) ^ j - B ^ j) * he'
  have h2 : ∀ j : ℕ, (B + 1 - e) ^ j = (B + 1) ^ j * (1 - e) + B ^ j * e := by
    intro j
    induction j with
    | zero => ring
    | succ j ih =>
      rw [pow_succ, ih]
      linear_combination ((B + 1) ^ (j + 1) + B ^ (j + 1) - (B + 1) ^ j * B
        - B ^ j * (B + 1)) * he'
  rw [h1, h2]
  ring

theorem fib_formula {R : Type*} [CommRing R] (α : R) (hα : α * α = α + 1) (N : ℕ) :
    α ^ N - (1 - α) ^ N = (Nat.fib N : R) * (2 * α - 1) := by
  have : ∀ N, (α ^ N - (1 - α) ^ N = (Nat.fib N : R) * (2 * α - 1)) ∧
      (α ^ (N + 1) - (1 - α) ^ (N + 1) = (Nat.fib (N + 1) : R) * (2 * α - 1)) := by
    intro N
    induction N with
    | zero => constructor <;> simp <;> ring
    | succ N ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two]
      push_cast
      linear_combination ih.1 + ih.2 + (α ^ N - (1 - α) ^ N) * hα
  exact (this N).1

theorem main (k : ℕ) (hk : Odd k) (n m g : ℕ) :
    (g ∣ OeisA000071.a (k ^ n) ∧ g ∣ OeisA000071.a (k ^ m)) ↔
      g ∣ OeisA000071.a (k ^ Nat.gcd n m) := by
  let α : QuadraticAlgebra (ZMod g) 1 1 := ⟨0, 1⟩
  have hα : α * α = α + 1 := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, α]
  let f : ℕ → QuadraticAlgebra (ZMod g) 1 1 := fun N => α ^ N + (α - 1) ^ N
  have hodd : ∀ N, Odd N → f N = (Nat.fib N : QuadraticAlgebra (ZMod g) 1 1) * (2 * α - 1) := by
    intro N hN
    have h := fib_formula α hα N
    have : (α - 1) ^ N = -(1 - α) ^ N := by
      rw [← hN.neg_pow]; ring
    simp only [f]
    rw [this, ← h]; ring
  have hf1 : f 1 = 2 * α - 1 := by simp only [f]; ring
  have hiff : ∀ N, Odd N → (f N = f 1 ↔ g ∣ Nat.fib N - 1) := by
    intro N hN
    have hpos : 1 ≤ Nat.fib N := Nat.fib_pos.mpr hN.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero, hodd N hN, hf1]
    constructor
    · intro h
      have h2 := congrArg QuadraticAlgebra.re h
      simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, α] at h2
      exact h2
    · intro h
      have : (Nat.fib N : QuadraticAlgebra (ZMod g) 1 1) = 1 := by
        ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, h]
      rw [this, one_mul]
  have hkodd : ∀ t, Odd (k ^ t) := fun t => hk.pow
  let Q : ℕ → Prop := fun t => f (k ^ t) = f 1
  have hQ : ∀ t, Q t ↔ g ∣ OeisA000071.a (k ^ t) := fun t => hiff _ (hkodd t)
  have hAB : α * (α - 1) = 1 := by linear_combination hα
  have hmul : ∀ t, Q t → ∀ j, f (k ^ t * j) = f j := by
    intro t ht j
    have := key α (α - 1) (α ^ (k ^ t)) ((α - 1) ^ (k ^ t)) hAB (by ring)
      (by rw [← mul_pow, hAB, one_pow]) (by
        have h' : f (k ^ t) = f 1 := ht
        simp only [f, pow_one] at h'
        exact h') j
    simp only [f]
    rw [pow_mul, pow_mul]
    exact this
  have hQmul : ∀ t, Q t → ∀ s, Q (t * s) := by
    intro t ht s
    induction s with
    | zero => simp [Q]
    | succ s ih =>
      show f (k ^ (t * (s + 1))) = f 1
      rw [Nat.mul_succ, Nat.add_comm, pow_add, hmul t ht]
      exact ih
  have hQmod : ∀ m n, Q m → Q n → Q (n % m) := by
    intro m n hm hn
    show f (k ^ (n % m)) = f 1
    rw [← hmul (m * (n / m)) (hQmul m hm _), ← pow_add, Nat.div_add_mod]
    exact hn
  have hQgcd : ∀ m n, Q m → Q n → Q (Nat.gcd m n) := by
    intro m n
    induction m, n using Nat.gcd.induction with
    | H0 n => intro _ hn; simpa using hn
    | H1 m n _ ih =>
      intro hm hn
      rw [Nat.gcd_rec]
      exact ih (hQmod m n hm hn) hm
  rw [← hQ, ← hQ, ← hQ]
  constructor
  · rintro ⟨h1, h2⟩
    exact hQgcd n m h1 h2
  · intro h
    refine ⟨?_, ?_⟩
    · have := hQmul _ h (n / Nat.gcd n m)
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)] at this
    · have := hQmul _ h (m / Nat.gcd n m)
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)] at this

end BdrA000071

theorem solution : type_of% @_root_.OeisA000071.a_strong_divisibility := by
  intro k hk n m _ _
  apply Nat.dvd_antisymm
  · exact ((BdrA000071.main k hk n m _).1
      ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)
  · exact Nat.dvd_gcd ((BdrA000071.main k hk n m _).2 dvd_rfl).1
      ((BdrA000071.main k hk n m _).2 dvd_rfl).2
