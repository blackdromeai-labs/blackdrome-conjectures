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
import Blackdrome.Statements.OEIS_A062205_1

open Finset
open scoped fwdDiff

namespace BdrSol

def G : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, j => ∑ t ∈ range 5, (Nat.choose 4 t : ℤ) * ((j+4-t).choose 4 : ℤ) * G n (j+4-t)

lemma prod_id (k j : ℕ) :
    k.choose j * k.choose 4
      = ∑ t ∈ range 5, Nat.choose 4 t * (j+4-t).choose 4 * k.choose (j+4-t) := by
  have h : ∑ t ∈ range 5, Nat.choose 4 t * (j+4-t).choose 4 * k.choose (j+4-t)
      = ∑ s ∈ range 5, Nat.choose 4 s * (j+s).choose 4 * k.choose (j+s) := by
    rw [← Finset.sum_range_reflect (fun s => Nat.choose 4 s * (j+s).choose 4 * k.choose (j+s)) 5]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' : t ≤ 4 := by rw [mem_range] at ht; omega
    have e1 : j + (5 - 1 - t) = j + 4 - t := by omega
    have e2 : 5 - 1 - t = 4 - t := by omega
    simp only [e1]
    rw [e2, Nat.choose_symm ht']
  rw [h]
  rcases lt_or_ge k j with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [Nat.choose_eq_zero_of_lt (show k < j + s by omega), mul_zero]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have v : (j+d).choose 4 = ∑ s ∈ range 5, d.choose s * j.choose (4-s) := by
      rw [add_comm j d, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => d.choose x * j.choose y)]
    rw [v, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs' : s ≤ 4 := by rw [mem_range] at hs; omega
    have h1 := Nat.choose_mul (n := j+s) (k := 4) (s := s) hs'
    have h2 := Nat.choose_mul (n := j+d) (k := j+s) (s := j) (Nat.le_add_right j s)
    simp only [Nat.add_sub_cancel] at h1
    simp only [Nat.add_sub_cancel_left] at h2
    have h3 : (j+s).choose s = (j+s).choose j := (Nat.choose_symm_add).symm
    rw [mul_comm (Nat.choose 4 s), h1, h3]
    calc (j+d).choose j * (d.choose s * j.choose (4-s))
        = ((j+d).choose j * d.choose s) * j.choose (4-s) := by ring
      _ = ((j+d).choose (j+s) * (j+s).choose j) * j.choose (4-s) := by rw [h2]
      _ = (j+s).choose j * j.choose (4-s) * (j+d).choose (j+s) := by ring

def L (N : ℕ) (f : ℕ → ℤ) : ℤ := ∑ m ∈ range N, ((fwdDiff (1:ℕ))^[m] f) 0

lemma L_eq (N : ℕ) (f : ℕ → ℤ) :
    L N f = ∑ m ∈ range N, ∑ k ∈ range (m+1), ((-1:ℤ)^(m-k) * m.choose k) * f k := by
  unfold L
  refine sum_congr rfl (fun m _ => ?_)
  rw [fwdDiff_iter_eq_sum_shift]
  simp

lemma L_lin (N : ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (s : Finset ℕ) :
    L N (fun k => ∑ t ∈ s, c t * f t k) = ∑ t ∈ s, c t * L N (f t) := by
  simp only [L_eq, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  refine sum_congr rfl (fun t _ => ?_)
  ring

lemma key (N n : ℕ) : ∀ j, j + 4*n < N →
    L N (fun k => (k.choose 4 : ℤ)^n * (k.choose j : ℤ)) = G n j := by
  induction n with
  | zero =>
    intro j hj
    simp only [pow_zero, one_mul, G, L]
    simp only [fwdDiff_iter_choose_zero]
    rw [Finset.sum_ite_eq' (range N) j (fun _ => (1:ℤ))]
    rw [if_pos (mem_range.2 (by omega))]
  | succ n ih =>
    intro j hj
    have e : (fun k : ℕ => (k.choose 4 : ℤ)^(n+1) * (k.choose j : ℤ))
        = fun k => ∑ t ∈ range 5, ((Nat.choose 4 t : ℤ) * ((j+4-t).choose 4 : ℤ))
            * ((k.choose 4 : ℤ)^n * (k.choose (j+4-t) : ℤ)) := by
      funext k
      have h := congrArg (fun x : ℕ => (x : ℤ)) (prod_id k j)
      push_cast at h
      rw [pow_succ, mul_assoc, mul_comm (k.choose 4 : ℤ), h, Finset.mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      ring
    rw [e, L_lin N _ (fun t k => (k.choose 4 : ℤ)^n * (k.choose (j+4-t) : ℤ))]
    simp only [G]
    refine sum_congr rfl (fun t _ => ?_)
    rw [ih (j+4-t) (by omega)]

lemma a_eq (n : ℕ) : OeisA062205.a n = G n 0 := by
  unfold OeisA062205.a
  split
  · subst n; rfl
  · rw [← key (4*n+1) n 0 (by omega), L_eq]
    refine sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ m := by rw [mem_range] at hk; omega
    have e1 : m + 1 - 1 - k = m - k := by omega
    have e2 : m - (m - k) = k := by omega
    rw [e1, e2, Nat.choose_symm hk']
    simp

lemma per (m : ℕ) : (((m+64).choose 4 : ℕ) : ZMod 16) = ((m.choose 4 : ℕ) : ZMod 16) := by
  rw [add_comm, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => Nat.choose 64 x * m.choose y)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_add, Nat.cast_mul]
  have h1 : ((Nat.choose 64 1 : ℕ) : ZMod 16) = 0 := by decide +kernel
  have h2 : ((Nat.choose 64 2 : ℕ) : ZMod 16) = 0 := by decide +kernel
  have h3 : ((Nat.choose 64 3 : ℕ) : ZMod 16) = 0 := by decide +kernel
  have h4 : ((Nat.choose 64 4 : ℕ) : ZMod 16) = 0 := by decide +kernel
  rw [h1, h2, h3, h4]
  simp

lemma per' (m : ℕ) : ((m.choose 4 : ℕ) : ZMod 16) = (((m % 64).choose 4 : ℕ) : ZMod 16) := by
  conv_lhs => rw [← Nat.mod_add_div m 64]
  generalize m % 64 = r
  generalize m / 64 = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, per, ih]

def h (j : ℕ) : ZMod 16 := if j % 4 = 0 ∨ j % 4 = 3 then 1 else 9

lemma h_mod (m : ℕ) : h m = h (m % 64) := by
  unfold h
  rw [Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 64)]

lemma reduce (g : ℕ → ZMod 16) (hg : ∀ m, g m = g (m % 64)) (j : ℕ) :
    (∑ t ∈ range 5, (Nat.choose 4 t : ZMod 16) * ((j+4-t).choose 4 : ZMod 16) * g (j+4-t))
    = ∑ t ∈ range 5, (Nat.choose 4 t : ZMod 16) * ((j%64+4-t).choose 4 : ZMod 16) * g (j%64+4-t) := by
  refine sum_congr rfl (fun t ht => ?_)
  have ht' : t ≤ 4 := by rw [mem_range] at ht; omega
  have e : (j+4-t) % 64 = (j%64+4-t) % 64 := by omega
  rw [per' (j+4-t), per' (j%64+4-t), hg (j+4-t), hg (j%64+4-t), e]

lemma T1 : ∀ r < 64, (∑ t ∈ range 5, (Nat.choose 4 t : ZMod 16) * ((r+4-t).choose 4 : ZMod 16) * 1)
    = h r := by decide +kernel

lemma Th : ∀ r < 64, (∑ t ∈ range 5, (Nat.choose 4 t : ZMod 16) * ((r+4-t).choose 4 : ZMod 16) * h (r+4-t))
    = 1 := by decide +kernel

lemma mod16 (n : ℕ) :
    (∀ j, (G (2*n) j : ZMod 16) = 1) ∧ (∀ j, (G (2*n+1) j : ZMod 16) = h j) := by
  have step1 : ∀ k, (∀ j, (G k j : ZMod 16) = 1) → ∀ j, (G (k+1) j : ZMod 16) = h j := by
    intro k hk j
    simp only [G]
    push_cast
    simp only [hk]
    rw [reduce (fun _ => 1) (fun _ => rfl) j, T1 _ (Nat.mod_lt _ (by norm_num)), ← h_mod]
  have step2 : ∀ k, (∀ j, (G k j : ZMod 16) = h j) → ∀ j, (G (k+1) j : ZMod 16) = 1 := by
    intro k hk j
    simp only [G]
    push_cast
    simp only [hk]
    rw [reduce h h_mod j, Th _ (Nat.mod_lt _ (by norm_num))]
  induction n with
  | zero =>
    have h0 : ∀ j, (G 0 j : ZMod 16) = 1 := by intro j; simp [G]
    exact ⟨h0, step1 0 h0⟩
  | succ n ih =>
    have h0 := step2 _ ih.2
    exact ⟨h0, step1 _ h0⟩

lemma G16 (n : ℕ) : (G n 0 : ZMod 16) = 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact (mod16 k).1 0
  · rw [(mod16 k).2 0]; rfl

lemma G5_4 (n : ℕ) : (G n 4 : ZMod 5) = 1 := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    simp only [G, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    have c0 : ((Nat.choose 4 0 : ℕ) : ZMod 5) * ((Nat.choose (4+4-0) 4 : ℕ) : ZMod 5) = 0 := by decide +kernel
    have c1 : ((Nat.choose 4 1 : ℕ) : ZMod 5) * ((Nat.choose (4+4-1) 4 : ℕ) : ZMod 5) = 0 := by decide +kernel
    have c2 : ((Nat.choose 4 2 : ℕ) : ZMod 5) * ((Nat.choose (4+4-2) 4 : ℕ) : ZMod 5) = 0 := by decide +kernel
    have c3 : ((Nat.choose 4 3 : ℕ) : ZMod 5) * ((Nat.choose (4+4-3) 4 : ℕ) : ZMod 5) = 0 := by decide +kernel
    have c4 : ((Nat.choose 4 4 : ℕ) : ZMod 5) * ((Nat.choose (4+4-4) 4 : ℕ) : ZMod 5) = 1 := by decide +kernel
    rw [c0, c1, c2, c3, c4]
    simpa using ih

lemma G5 (n : ℕ) : (G n 0 : ZMod 5) = 1 := by
  cases n with
  | zero => simp [G]
  | succ n =>
    simp only [G, Finset.sum_range_succ, Finset.sum_range_zero]
    simpa [Nat.choose_eq_zero_of_lt] using G5_4 n

end BdrSol

theorem solution : type_of% @_root_.OeisA062205.a062205_mod_eighty := by
  intro n
  rw [BdrSol.a_eq]
  have h16 : BdrSol.G n 0 % 16 = 1 := by
    have : ((BdrSol.G n 0 : ℤ) : ZMod 16) = ((1 : ℤ) : ZMod 16) := by
      rw [BdrSol.G16]; simp
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 this
  have h5 : BdrSol.G n 0 % 5 = 1 := by
    have : ((BdrSol.G n 0 : ℤ) : ZMod 5) = ((1 : ℤ) : ZMod 5) := by
      rw [BdrSol.G5]; simp
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 this
  omega
