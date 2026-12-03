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
import Blackdrome.Statements.OEIS_A007820_1

namespace BdrA007820

def hL : List ℤ → ℕ → ℤ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | x :: l, k + 1 => hL l (k + 1) + x * hL (x :: l) k
termination_by l k => (l.length, k)

@[simp] lemma hL_nil_zero : hL [] 0 = 1 := by simp [hL]
@[simp] lemma hL_nil_succ (k : ℕ) : hL [] (k + 1) = 0 := by simp [hL]
@[simp] lemma hL_cons_zero (x : ℤ) (l : List ℤ) : hL (x :: l) 0 = 1 := by simp [hL]
lemma hL_cons_succ (x : ℤ) (l : List ℤ) (k : ℕ) :
    hL (x :: l) (k + 1) = hL l (k + 1) + x * hL (x :: l) k := by
  rw [hL]
@[simp] lemma hL_zero (l : List ℤ) : hL l 0 = 1 := by cases l <;> simp

lemma hL_diff (x y : ℤ) (l : List ℤ) (k : ℕ) :
    (x - y) * hL (x :: y :: l) k = hL (x :: l) (k + 1) - hL (y :: l) (k + 1) := by
  induction k with
  | zero => simp [hL_cons_succ]
  | succ k ih =>
    rw [hL_cons_succ x (y :: l), hL_cons_succ x l (k + 1), hL_cons_succ y l (k + 1)]
    linear_combination x * ih

lemma hL_swap (x y : ℤ) (l : List ℤ) (k : ℕ) :
    hL (x :: y :: l) k = hL (y :: x :: l) k := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have h1 := hL_diff x y l k
    have h2 := hL_diff y x l k
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    apply mul_left_cancel₀ hne
    linear_combination h1 + h2

lemma hL_perm {l1 l2 : List ℤ} (h : l1.Perm l2) : ∀ k, hL l1 k = hL l2 k := by
  induction h with
  | nil => intro k; rfl
  | cons x _ ih =>
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [hL_cons_succ, hL_cons_succ, ih, ihk]
  | swap x y l => intro k; exact hL_swap y x l k
  | trans _ _ ih1 ih2 => intro k; rw [ih1, ih2]

def E (l : List ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => hL l k

@[simp] lemma E_succ (l : List ℤ) (k : ℕ) : E l (k + 1) = hL l k := rfl
@[simp] lemma E_zero (l : List ℤ) : E l 0 = 0 := rfl

lemma hL_cons_E (x : ℤ) (l : List ℤ) (k : ℕ) : hL (x :: l) k = hL l k + x * E (x :: l) k := by
  cases k with
  | zero => simp [E]
  | succ k => simp [E, hL_cons_succ]

lemma shift (c : ℤ) (l : List ℤ) (k : ℕ) :
    ∃ q, hL (l.map (fun x => c - x)) k =
      (-1) ^ k * (hL l k - c * ((l.length : ℤ) + k - 1) * E l k) + c ^ 2 * q := by
  induction l generalizing k with
  | nil =>
    refine ⟨0, ?_⟩
    cases k with
    | zero => simp [E]
    | succ k => cases k <;> simp [E]
  | cons x l ih =>
    induction k with
    | zero => exact ⟨0, by simp [E]⟩
    | succ k ihk =>
      obtain ⟨q1, h1⟩ := ih (k + 1)
      obtain ⟨q2, h2⟩ := ihk
      have h3 := hL_cons_E x l k
      refine ⟨q1 + (c - x) * q2 + (-1) ^ (k + 1) * ((l.length : ℤ) + k) * E (x :: l) k, ?_⟩
      simp only [List.map_cons] at h2 ⊢
      rw [hL_cons_succ, h1, h2, hL_cons_succ x l k]
      simp only [E_succ, List.length_cons] at h2 ⊢
      rw [h3]
      push_cast
      ring

def L : ℕ → List ℤ
  | 0 => []
  | j + 1 => ((j : ℤ) + 1) :: L j

def Sh (c : ℤ) : ℕ → List ℤ
  | 0 => []
  | j + 1 => Sh c j ++ [c + j + 1]

lemma Sh_succ' (c : ℤ) (j : ℕ) : Sh c (j + 1) = (c + 1) :: Sh (c + 1) j := by
  induction j with
  | zero => simp [Sh]
  | succ j ih =>
    rw [Sh, ih, Sh]
    simp only [List.cons_append, List.cons.injEq, List.append_cancel_left_eq, List.cons.injEq,
      and_true, true_and]
    push_cast; ring

lemma map_L (c : ℤ) (j : ℕ) : (L j).map (fun x => c - x) = Sh (c - j - 1) j := by
  induction j with
  | zero => simp [L, Sh]
  | succ j ih =>
    rw [Sh_succ']
    simp only [L, List.map_cons, ih]
    push_cast
    congr 1 <;> ring_nf

lemma Sh0 (j : ℕ) : Sh 0 j = (L j).reverse := by
  induction j with
  | zero => simp [Sh, L]
  | succ j ih => simp [Sh, L, ih]

lemma S_lt : ∀ n k, n < k → OeisA007820.S n k = 0
  | 0, k + 1, _ => by simp [OeisA007820.S]
  | n + 1, k + 1, h => by
    simp only [OeisA007820.S]
    rw [S_lt n (k + 1) (by omega), S_lt n k (by omega)]; simp

lemma S_self : ∀ n, OeisA007820.S n n = 1
  | 0 => by simp [OeisA007820.S]
  | n + 1 => by
    simp only [OeisA007820.S]
    rw [S_lt n (n + 1) (by omega), S_self n]; simp

lemma S_eq (j k : ℕ) : (OeisA007820.S (j + k) j : ℤ) = hL (L j) k := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp [OeisA007820.S, L]
  | succ j ihj =>
    induction k with
    | zero => simp [S_self, L]
    | succ k ihk =>
      have : j + 1 + (k + 1) = (j + 1 + k) + 1 := by omega
      rw [this, OeisA007820.S, L, hL_cons_succ, ← L, ← ihk]
      have h2 : j + 1 + k = j + (k + 1) := by omega
      rw [h2, ← ihj (k + 1)]
      push_cast; ring

theorem key (m : ℕ) (hm : Odd m) : (m : ℤ) ^ 2 ∣ hL (L m) m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by obtain ⟨t, ht⟩ := hm; omega⟩
  obtain ⟨q, hq⟩ := shift ((j : ℤ) + 1) (L (j + 1)) (j + 1)
  have hB : (L (j + 1)).map (fun x => ((j : ℤ) + 1) - x) = 0 :: (L j).reverse := by
    have := map_L ((j : ℤ) + 1) (j + 1)
    push_cast at this
    rw [this, show (j : ℤ) + 1 - (j + 1) - 1 = -1 by ring, Sh_succ']
    simp [Sh0]
  push_cast at hq
  rw [hB, hL_cons_succ, zero_mul, add_zero, hL_perm (List.reverse_perm _)] at hq
  have hlen : ((L (j + 1)).length : ℤ) = j + 1 := by
    have : ∀ i, (L i).length = i := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => simp [L, ih]
    rw [this]; push_cast; ring
  rw [hlen] at hq
  have hA : hL (L (j + 1)) (j + 1) = hL (L j) (j + 1) + ((j : ℤ) + 1) * hL (L (j + 1)) j := by
    rw [L, hL_cons_succ]
  have hodd : (-1 : ℤ) ^ (j + 1) = -1 := by
    have : Odd (j + 1) := hm
    exact this.neg_one_pow
  simp only [E_succ] at hq
  rw [hodd] at hq
  set H := hL (L (j + 1)) (j + 1)
  have h2 : ((j : ℤ) + 1) ^ 2 ∣ 2 * H := by
    refine ⟨2 * hL (L (j + 1)) j + q, ?_⟩
    linear_combination hA + hq
  obtain ⟨t, ht⟩ := hm
  have hsq : ((j : ℤ) + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 := by
    have : (j : ℤ) + 1 = 2 * t + 1 := by exact_mod_cast ht
    rw [this]; ring
  have : H = ((j : ℤ) + 1) ^ 2 * H - (2 * t ^ 2 + 2 * t) * (2 * H) := by
    rw [hsq]; ring
  rw [this]
  exact (dvd_mul_right _ _).sub (h2.mul_left _)

end BdrA007820

theorem solution : type_of% @_root_.OeisA007820.a007820_dvd := by
  intro n
  have h := BdrA007820.key (2 * n + 1) ⟨n, rfl⟩
  rw [← BdrA007820.S_eq] at h
  unfold OeisA007820.a
  rw [two_mul (2 * n + 1)]
  exact_mod_cast h
