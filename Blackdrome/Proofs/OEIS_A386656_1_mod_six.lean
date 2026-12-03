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
import Blackdrome.Statements.OEIS_A386656_1

open OeisA386656 PowerSeries Finset

namespace BdrSol

def A (x : ℚ) (j : ℕ) : ℚ := if j = 0 then 1 else x * (x + j) ^ (j - 1)

lemma inner (x : ℚ) (N : ℕ) :
    ∑ j ∈ range (N + 1), (N.choose j : ℚ) * A x j * (-(x + j)) ^ (N - j) = if N = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [A]
  rw [if_neg h.ne']
  have key := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun r : ℚ => r ^ (N - 1)) N x
  rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega : N - 1 < N)] at key
  have : ∑ j ∈ range (N + 1), (N.choose j : ℚ) * A x j * (-(x + j)) ^ (N - j)
      = x * ∑ k ∈ range (N + 1), ((-1 : ℤ) ^ (N - k) * N.choose k) • (x + k • (1:ℚ)) ^ (N - 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ N := by simp at hj; omega
    have e : A x j * (x + j) ^ (N - j) = x * (x + j) ^ (N - 1) := by
      unfold A
      split_ifs with h0
      · subst h0
        simp only [Nat.cast_zero, add_zero, Nat.sub_zero, one_mul]
        rw [← pow_succ']; congr 1; omega
      · rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [neg_pow]
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    linear_combination ((N.choose j : ℚ) * (-1) ^ (N - j)) * e
  rw [this, ← key]; simp

lemma abel (x z : ℚ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℚ) * A x j * (z - j) ^ (n - j) = (x + z) ^ n := by
  have h1 : ∀ j ∈ range (n + 1), (n.choose j : ℚ) * A x j * (z - j) ^ (n - j)
      = ∑ l ∈ range (n + 1 - j), (n.choose l : ℚ) * (x+z)^l *
          (((n-l).choose j : ℚ) * A x j * (-(x + j)) ^ (n - l - j)) := by
    intro j hj
    have hj' : j ≤ n := by simp at hj; omega
    have : z - j = (x + z) + (-(x + j)) := by ring
    rw [this, add_pow, mul_sum, show n - j + 1 = n + 1 - j by omega]
    apply sum_congr rfl
    intro l hl
    have hl' : l ≤ n - j := by simp at hl; omega
    have c : n.choose j * (n - j).choose l = n.choose l * (n - l).choose j := by
      have a1 := Nat.choose_mul (n := n) (k := j + l) (s := j) (by omega)
      have a2 := Nat.choose_mul (n := n) (k := j + l) (s := l) (by omega)
      rw [show j + l - j = l by omega] at a1
      rw [show j + l - l = j by omega] at a2
      rw [← a1, ← a2, Nat.choose_symm_add]
    have c' : (n.choose j : ℚ) * ((n - j).choose l : ℚ) = (n.choose l : ℚ) * ((n - l).choose j : ℚ) := by
      exact_mod_cast c
    rw [show n - l - j = n - j - l by omega]
    linear_combination (A x j * (x+z)^l * (-(x+j))^(n-j-l)) * c'
  rw [sum_congr rfl h1]
  rw [sum_comm' (t' := range (n+1)) (s' := fun l => range (n + 1 - l))]
  swap
  · intro j l; simp only [mem_range]; omega
  have h2 : ∀ l ∈ range (n+1), ∑ j ∈ range (n + 1 - l), (n.choose l : ℚ) * (x+z)^l *
          (((n-l).choose j : ℚ) * A x j * (-(x + j)) ^ (n - l - j))
        = if l = n then (x+z)^n else 0 := by
    intro l hl
    have hl' : l ≤ n := by simp at hl; omega
    rw [← mul_sum, show n + 1 - l = (n - l) + 1 by omega, inner]
    by_cases h : l = n
    · subst h; simp
    · rw [if_neg h, if_neg (by omega), mul_zero]
  rw [sum_congr rfl h2]
  simp

def H : PowerSeries ℚ := mk fun j => (-1)^j * A 1 j / j.factorial
def G (k : ℕ) : PowerSeries ℚ := mk fun m => (-((m:ℚ)+k))^m / m.factorial
def W : PowerSeries ℚ := mk fun k => if k = 0 then 0 else ((-(k : ℤ)) ^ (k - 1) : ℚ) / (k.factorial : ℚ)

lemma HG (k : ℕ) : H * G k = G (k+1) := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [H, G, coeff_mk]
  have := abel 1 ((n:ℚ)+k) n
  rw [show (-((n:ℚ)+((k+1 : ℕ):ℚ)))^n = (-1)^n * (1 + ((n:ℚ)+k))^n by
    rw [neg_pow]; push_cast; ring, ← this, mul_sum, sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simp at hj; omega
  rw [Nat.cast_choose ℚ hj']
  have e : (-(((n-j : ℕ):ℚ)+k))^(n-j) = (-1)^(n-j) * ((n:ℚ)+k - j)^(n-j) := by
    rw [neg_pow]; push_cast [hj']; ring
  have s : (-1:ℚ)^n = (-1)^j * (-1)^(n-j) := by rw [← pow_add]; congr 1; omega
  rw [e, s]
  have f1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have f2 : (j.factorial : ℚ) ≠ 0 := by positivity
  have f3 : ((n-j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma W_eq : W = X * H := by
  ext n
  cases n with
  | zero => simp [W]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [W, H, coeff_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    unfold A
    rcases n with _ | n
    · simp
    rw [if_neg (Nat.succ_ne_zero _), Nat.factorial_succ (n+1)]
    have f1 : ((n+1).factorial : ℚ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [neg_pow, pow_succ ((n:ℚ)+1+1)]
    rw [show (1:ℚ) + (n+1) = n+1+1 by ring]
    field_simp

lemma G0 : G 0 + X * G 1 = 1 := by
  ext n
  cases n with
  | zero => simp [G]
  | succ n =>
    rw [map_add, coeff_succ_X_mul]
    simp only [G, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, Nat.cast_zero, add_zero, Nat.cast_one]
    rw [Nat.factorial_succ]
    have f1 : (n.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    rw [pow_succ]
    field_simp
    ring

lemma W_pow (k : ℕ) : W ^ k = X ^ k * (G k + X * G (k+1)) := by
  induction k with
  | zero => simp [G0]
  | succ k ih =>
    rw [pow_succ, ih, W_eq, ← HG (k+1), ← HG k]
    ring

def E (d : ℕ) (t : ℤ) : ℤ := if d = 0 then 1 else t * (t - d)^(d-1)

lemma Esum (d : ℕ) (t : ℤ) :
    ∑ k ∈ range (d+1), (d.factorial : ℚ) / k.factorial * (t:ℚ)^k * coeff d (W^k) = (E d t : ℚ) := by
  rcases d with _ | d
  · simp [E]
  have h : ∀ k ∈ range (d+1+1), ((d+1).factorial : ℚ) / k.factorial * (t:ℚ)^k * coeff (d+1) (W^k)
     = (t:ℚ)^k * (-((d:ℚ)+1))^(d+1-k) * ((d+1).choose k)
       + (if k < d+1 then ((d:ℚ)+1) * ((t:ℚ)^k * (-((d:ℚ)+1))^(d-k) * (d.choose k)) else 0) := by
    intro k hk
    have hk' : k ≤ d+1 := by simp at hk; omega
    rw [W_pow, coeff_X_pow_mul', if_pos hk', map_add]
    by_cases h : k < d+1
    · have hkd : k ≤ d := by omega
      rw [if_pos h, show d + 1 - k = (d-k)+1 by omega, coeff_succ_X_mul]
      simp only [G, coeff_mk]
      have e1 : (((d-k+1 : ℕ)):ℚ) + k = d+1 := by push_cast [hkd]; ring
      have e2 : (((d-k : ℕ)):ℚ) + ((k+1 : ℕ):ℚ) = d+1 := by push_cast [hkd]; ring
      rw [e1, e2, Nat.cast_choose ℚ hk', Nat.cast_choose ℚ hkd, show d + 1 - k = (d-k)+1 by omega,
        Nat.factorial_succ d]
      have f1 : (d.factorial : ℚ) ≠ 0 := by positivity
      have f2 : (k.factorial : ℚ) ≠ 0 := by positivity
      have f3 : ((d-k).factorial : ℚ) ≠ 0 := by positivity
      have f4 : ((d-k+1).factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    · have : k = d+1 := by omega
      subst this
      have f2 : ((d+1).factorial : ℚ) ≠ 0 := by positivity
      simp [G, f2]
  rw [sum_congr rfl h, sum_add_distrib, ← add_pow, sum_range_succ _ (d+1), if_neg (lt_irrefl _), add_zero]
  have h2 : ∑ k ∈ range (d+1), (if k < d+1 then ((d:ℚ)+1) * ((t:ℚ)^k * (-((d:ℚ)+1))^(d-k) * (d.choose k)) else 0)
      = ((d:ℚ)+1) * ((t:ℚ) + (-((d:ℚ)+1)))^d := by
    rw [add_pow, mul_sum]
    exact sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
  rw [h2]
  simp only [E, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  push_cast
  rw [pow_succ]
  ring

lemma getD_map_range (N k : ℕ) (f : ℕ → ℚ) (h : k ≤ N) : ((List.range (N+1)).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma powT_coeff (N : ℕ) (b : List ℚ) (F : PowerSeries ℚ) (hF : ∀ k ≤ N, b.getD k 0 = coeff k F) (m : ℕ) :
    ∀ k ≤ N, (powT N b m).getD k 0 = coeff k (F^m) := by
  induction m with
  | zero =>
    intro k hk
    cases k with
    | zero => simp [powT]
    | succ k =>
      simp only [powT, pow_zero, coeff_one, Nat.succ_ne_zero, if_false, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
  | succ m ih =>
    intro k hk
    rw [powT, mulT, getD_map_range N k _ hk, pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i hi
    have : i ≤ k := by simp at hi; omega
    rw [ih i (by omega), hF (k-i) (by omega)]

def S (n : ℕ) : ℤ := ∑ j ∈ range (n+1), (n.choose j : ℤ) * 3^(j*j) * E (n-j) (3^j)

lemma a_eq (n : ℕ) : a n = (S n : ℚ) := by
  have h1 : ∀ m ∈ range (n+1),
      (powT n ((lambertW n).zipWith (· + ·) ((List.range (n + 1)).map (fun j => if j = 1 then (3 : ℚ) ^ m else 0))) m).getD n 0
      = coeff n ((C ((3:ℚ)^m) * X + W)^m) := by
    intro m _
    apply powT_coeff n _ _ _ m n le_rfl
    intro k hk
    unfold lambertW
    rw [List.zipWith_map, List.zipWith_self, getD_map_range n k _ hk, map_add, coeff_C_mul, coeff_X]
    simp only [W, coeff_mk, mul_ite, mul_one, mul_zero]
    exact add_comm _ _
  have h2 : ∀ m ∈ range (n+1), coeff n ((C ((3:ℚ)^m) * X + W)^m) / (m.factorial : ℚ)
      = ∑ j ∈ range (m+1), (fun j k => (3:ℚ)^((j+k)*j) / (j.factorial * k.factorial) * coeff (n-j) (W^k)) j (m-j) := by
    intro m hm
    have hm' : m ≤ n := by simp at hm; omega
    rw [add_pow, map_sum, sum_div]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by simp at hj; omega
    have : (C ((3:ℚ)^m) * X)^j * W^(m-j) * (m.choose j : PowerSeries ℚ)
        = C ((3:ℚ)^(m*j) * (m.choose j)) * (X^j * W^(m-j)) := by
      rw [mul_pow, ← map_pow, ← pow_mul, map_mul C, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega : j ≤ n)]
    simp only []
    rw [show j + (m - j) = m by omega, Nat.cast_choose ℚ hj']
    have f1 : (m.factorial : ℚ) ≠ 0 := by positivity
    have f2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have f3 : ((m-j).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  unfold a
  rw [sum_congr rfl (fun m hm => by rw [h1 m hm, h2 m hm])]
  rw [sum_range_diag_flip (n+1) (fun j k => (3:ℚ)^((j+k)*j) / (j.factorial * k.factorial) * coeff (n-j) (W^k))]
  unfold S
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simp at hj; omega
  have := Esum (n-j) (3^j)
  rw [← this, mul_sum, mul_sum, show n + 1 - j = n - j + 1 by omega]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_choose ℚ hj', add_mul, pow_add, mul_comm k j, pow_mul (3:ℚ) j k]
  have f1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have f2 : (j.factorial : ℚ) ≠ 0 := by positivity
  have f3 : ((n-j).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  try ring

lemma S3 (n : ℕ) (hn : 1 ≤ n) : (S n : ZMod 3) = (1 - (n:ZMod 3))^(n-1) := by
  unfold S
  push_cast
  rw [sum_eq_single 0]
  · simp [E, show n ≠ 0 by omega]
  · intro j _ hj
    have : (3 : ZMod 3) = 0 := by decide
    rw [this, zero_pow (Nat.mul_ne_zero hj hj)]; ring
  · simp

lemma evenSum (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ range (n+1), (if Even d then (n.choose d : ℤ) else 0) = 2^(n-1) := by
  have h1 : ∑ d ∈ range (n+1), (n.choose d : ℤ) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  have h2 := Int.alternating_sum_range_choose_of_ne (n := n) (by omega)
  have : 2 * ∑ d ∈ range (n+1), (if Even d then (n.choose d : ℤ) else 0) = 2^n := by
    have h3 : 2 * ∑ d ∈ range (n+1), (if Even d then (n.choose d : ℤ) else 0)
        = ∑ d ∈ range (n+1), ((n.choose d : ℤ) + (-1)^d * (n.choose d : ℤ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      rcases Nat.even_or_odd d with h | h
      · rw [if_pos h, h.neg_one_pow]; ring
      · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]; ring
    rw [h3, sum_add_distrib, h1, h2, add_zero]
  have p : (2:ℤ)^n = 2 * 2^(n-1) := by rw [← pow_succ']; congr 1; omega
  omega

lemma E2 (d : ℕ) : (E d 1 : ZMod 2) = (if Even d then 1 else 0) + (if d = 1 then 1 else 0) := by
  unfold E
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  rw [if_neg h.ne']
  push_cast
  have two : (2 : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : (d : ZMod 2) = 0 := by
      rw [hr]; push_cast; rw [← two_mul, two, zero_mul]
    rw [if_pos ⟨r, hr⟩, if_neg (by omega), this]; simp
  · have : (d : ZMod 2) = 1 := by
      rw [hr]; push_cast; rw [two]; ring
    rw [if_neg (Nat.not_even_iff_odd.mpr ⟨r, hr⟩), this]
    by_cases h1 : d = 1
    · subst h1; simp
    · rw [if_neg h1, sub_self, zero_pow (by omega)]; ring

lemma S2 (n : ℕ) (hn : 2 ≤ n) : (S n : ZMod 2) = (n : ZMod 2) := by
  have h : (S n : ZMod 2) = ∑ j ∈ range (n+1), (n.choose j : ZMod 2) * (E (n-j) 1 : ZMod 2) := by
    unfold S
    push_cast
    apply sum_congr rfl
    intro j _
    have t : (3 : ZMod 2) = 1 := by decide
    have : (E (n-j) (3^j) : ZMod 2) = (E (n-j) 1 : ZMod 2) := by
      unfold E; split_ifs <;> push_cast <;> simp [t]
    rw [this, t, one_pow, mul_one]
  rw [h, ← sum_range_reflect]
  have h' : ∀ d ∈ range (n+1), (n.choose (n + 1 - 1 - d) : ZMod 2) * (E (n-(n+1-1-d)) 1 : ZMod 2)
      = ((if Even d then (n.choose d : ℤ) else 0 : ℤ) : ZMod 2) + (if d = 1 then (n : ZMod 2) else 0) := by
    intro d hd
    have hd' : d ≤ n := by simp at hd; omega
    rw [show n + 1 - 1 - d = n - d by omega, show n - (n-d) = d by omega, Nat.choose_symm hd', E2, mul_add]
    congr 1
    · split_ifs <;> simp
    · split_ifs with h1
      · subst h1; simp
      · simp
  rw [sum_congr rfl h', sum_add_distrib, ← Int.cast_sum, evenSum n (by omega), sum_ite_eq']
  have two : (2 : ZMod 2) = 0 := by decide
  rw [if_pos (by simp; omega)]
  push_cast
  rw [two, zero_pow (by omega), zero_add]

lemma per (x : ZMod 3) (q r : ℕ) : x^(6*q+5+r) = x^(5+r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : ∀ y : ZMod 3, y^11 = y^5 := by decide
    rw [show 6*(q+1)+5+r = (6*q+5+r) + 6 by ring, pow_add, ih, ← pow_add,
      show 5+r+6 = 11+r by ring, pow_add, h, ← pow_add]

lemma final (n : ℕ) (hn : 6 ≤ n) : S n % 6 = ([4, 3, 2, 1, 0, 1] : List ℤ).getD ((n - 6) % 6) 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6*q+6+r :=
    ⟨(n-6)/6, (n-6)%6, Nat.mod_lt _ (by omega), by omega⟩
  have e : (6*q+6+r - 6) % 6 = r := by omega
  rw [e]
  have h2 := S2 (6*q+6+r) (by omega)
  have h3 := S3 (6*q+6+r) (by omega)
  rw [show 6*q+6+r-1 = 6*q+5+r by omega, per] at h3
  have c2 : ((6*q+6+r : ℕ) : ZMod 2) = (r : ZMod 2) := by
    have z : (6 : ZMod 2) = 0 := by decide
    push_cast; rw [z]; ring
  have c3 : ((6*q+6+r : ℕ) : ZMod 3) = (r : ZMod 3) := by
    have z : (6 : ZMod 3) = 0 := by decide
    push_cast; rw [z]; ring
  rw [c2] at h2
  rw [c3] at h3
  generalize S (6*q+6+r) = s at h2 h3 ⊢
  have k2 : ∀ v : ℤ, (s : ZMod 2) = (v : ZMod 2) → s % 2 = v % 2 := fun v h =>
    (ZMod.intCast_eq_intCast_iff' s v 2).mp h
  have k3 : ∀ v : ℤ, (s : ZMod 3) = (v : ZMod 3) → s % 3 = v % 3 := fun v h =>
    (ZMod.intCast_eq_intCast_iff' s v 3).mp h
  have m2 := k2 r (by simpa using h2)
  have m3 := k3 ((1 - (r:ℤ))^(5+r)) (by push_cast; exact h3)
  interval_cases r <;> norm_num at m2 m3 ⊢ <;> omega

end BdrSol

theorem solution : type_of% @_root_.OeisA386656.mod_six := by
  intro n hn
  exact ⟨BdrSol.S n, BdrSol.a_eq n, BdrSol.final n hn⟩
