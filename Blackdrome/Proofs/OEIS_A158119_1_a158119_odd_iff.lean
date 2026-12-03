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
import Blackdrome.Statements.OEIS_A158119_1

namespace A158119Sol
open OeisA158119

lemma getD_map_range {α : Type*} (N i : ℕ) (f : ℕ → α) (d : α) (h : i < N) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

def nxt (n : ℕ) (a r : List ℤ) : ℤ :=
  if n = 0 then 1 else -∑ k ∈ Finset.range n, a.getD (k + 1) 0 * r.getD (n - 1 - k) 0

lemma sinv_succ (N : ℕ) (a : List ℤ) : sinv (N + 1) a = sinv N a ++ [nxt N a (sinv N a)] := by
  unfold sinv
  rw [List.range_succ, List.foldl_append]
  rfl

lemma sinv_length (N : ℕ) (a : List ℤ) : (sinv N a).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sinv_succ]; simp [ih]

lemma sinv_getD_stable (N n : ℕ) (a : List ℤ) (h : n < N) :
    (sinv N a).getD n 0 = (sinv (n + 1) a).getD n 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [sinv_succ, List.getD_append _ _ _ _ (by rw [sinv_length]; exact h'), ih h']
    · subst h'; rfl

lemma sinv_getD (N n : ℕ) (a : List ℤ) (h : n < N) :
    (sinv N a).getD n 0 = nxt n a (sinv N a) := by
  rw [sinv_getD_stable N n a h, sinv_succ,
    List.getD_append_right _ _ _ _ (by rw [sinv_length])]
  simp only [sinv_length, Nat.sub_self]
  simp only [List.getD_cons_zero]
  unfold nxt
  split_ifs with h0
  · rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    rw [sinv_getD_stable n (n - 1 - k) a (by omega), sinv_getD_stable N (n - 1 - k) a (by omega)]

def Ag (m : ℕ) (u : List ℤ) (f : ℕ → ZMod 2) : Prop := ∀ i < m, ((u.getD i 0 : ℤ) : ZMod 2) = f i

lemma sinv_ag (N m : ℕ) (a : List ℤ) (f g : ℕ → ZMod 2) (ha : Ag m a f)
    (hg0 : g 0 = 1)
    (hg : ∀ n, 0 < n → g n = -∑ k ∈ Finset.range n, f (k + 1) * g (n - 1 - k)) :
    ∀ n, n < m → n < N → (((sinv N a).getD n 0 : ℤ) : ZMod 2) = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hm hN
    rw [sinv_getD N n a hN]
    unfold nxt
    split_ifs with h0
    · subst h0; simp [hg0]
    · rw [hg n (by omega)]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ha (k + 1) (by omega), ih (n - 1 - k) (by omega) (by omega) (by omega)]

def cfo (N : ℕ) (A : List ℤ) : List ℤ :=
  (List.range (N - 1)).foldl (fun cf j =>
    let k := N - j
    let sh := sshift N (sinv N cf)
    (List.range N).map fun i => A.getD i 0 - (k * k : ℤ) * sh.getD i 0) A

lemma step_eq (N : ℕ) (A : List ℤ) :
    step N A = (List.range N).map fun i => (if i = 0 then 1 else (sshift N (sinv N (cfo N A))).getD i 0) := rfl

lemma cfo_ag (N : ℕ) (A : List ℤ) : ∀ i < N, (((cfo N A).getD i 0 : ℤ) : ZMod 2) = A.getD i 0 := by
  intro i hi
  rcases N with _ | _ | M
  · omega
  · rfl
  · unfold cfo
    have : M + 1 + 1 - 1 = M + 1 := rfl
    rw [this, List.range_succ (n := M), List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_map_range _ _ _ _ hi]
    have h2 : M + 1 + 1 - M = 2 := by omega
    rw [h2]
    push_cast
    have : (4 : ZMod 2) = 0 := rfl
    rw [this]; ring

noncomputable def t (i : ℕ) : ZMod 2 := by
  classical
  exact if i = 0 ∨ ∃ k, i = 2 ^ k then 1 else 0

lemma sum_symm (n : ℕ) (g : ℕ → ZMod 2) (hg : ∀ k < n, g k = g (n - 1 - k)) :
    ∑ k ∈ Finset.range n, g k = if n % 2 = 1 then g (n / 2) else 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [if_neg (by omega), two_mul, Finset.sum_range_add]
    have : ∑ k ∈ Finset.range q, g (q + k) = ∑ k ∈ Finset.range q, g k := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [hg _ (by omega)]; congr 1; omega
    rw [this, ← two_mul, h2, zero_mul]
  · rw [if_pos (by omega), show 2 * q + 1 = q + 1 + q by ring, Finset.sum_range_add,
      Finset.sum_range_succ]
    have : ∑ k ∈ Finset.range q, g (q + 1 + k) = ∑ k ∈ Finset.range q, g k := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [hg _ (by omega)]; congr 1; omega
    rw [this, show (q + 1 + q) / 2 = q by omega]
    rw [add_comm (∑ k ∈ Finset.range q, g k) (g q), add_assoc, ← two_mul, h2, zero_mul, add_zero]

lemma pow_two_double (m : ℕ) : (∃ k, 2 * (m + 1) = 2 ^ k) ↔ ∃ k, m + 1 = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [pow_succ, ← hk]; ring⟩

lemma t_sq (i : ℕ) : t i * t i = t i := by
  unfold t; split_ifs <;> simp

lemma t_double (m : ℕ) : t (2 * (m + 1)) = t (m + 1) := by
  have : (2 * (m + 1) = 0 ∨ ∃ k, 2 * (m + 1) = 2 ^ k) ↔ (m + 1 = 0 ∨ ∃ k, m + 1 = 2 ^ k) := by
    rw [pow_two_double]
    constructor <;> rintro (h | h) <;> first | omega | exact Or.inr h
  unfold t; split_ifs <;> tauto

lemma t_odd (q : ℕ) (hq : 0 < q) : t (2 * q + 1) = 0 := by
  unfold t
  rw [if_neg]
  rintro (h | ⟨k, hk⟩)
  · omega
  · rcases k with _ | k
    · simp at hk; omega
    · rw [pow_succ] at hk; omega

lemma t_rec (n : ℕ) (hn : 0 < n) :
    t (n + 1) = -∑ k ∈ Finset.range n, t (k + 1) * t (n - 1 - k + 1) := by
  rw [ZMod.neg_eq_self_mod_two]
  rw [sum_symm n (fun k => t (k + 1) * t (n - 1 - k + 1)) (by
    intro k hk
    rw [mul_comm]; congr 2 <;> omega)]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [if_neg (by omega)]
    exact t_odd q (by omega)
  · rw [if_pos (by omega), show (2 * q + 1) / 2 = q by omega,
      show 2 * q + 1 - 1 - q + 1 = q + 1 by omega,
      t_sq, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, t_double]

lemma step_ag (N m : ℕ) (B : List ℤ) (hm : m ≤ N) (hB : Ag m B t) :
    Ag (min (m + 1) N) (step N B) t := by
  intro i hi
  have hiN : i < N := by omega
  rw [step_eq, getD_map_range _ _ _ _ hiN]
  split_ifs with h0
  · subst h0; simp [t]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hcf : Ag m (cfo N B) t := by
      intro i' hi'
      rw [cfo_ag N B i' (by omega), hB i' hi']
    have := sinv_ag N m (cfo N B) t (fun n => t (n + 1)) hcf (by simp only [t]; rw [if_pos (Or.inr ⟨0, rfl⟩)]) t_rec j (by omega) (by omega)
    unfold sshift
    rw [List.getD_eq_getElem?_getD, List.getElem?_take]
    simp only [show j + 1 < N from hiN, if_true, List.getElem?_cons_succ]
    rw [← List.getD_eq_getElem?_getD]
    exact this

lemma series_ag (N : ℕ) : ∀ j, Ag (min j N) ((List.range j).foldl (fun A _ => step N A)
    ((1 : ℤ) :: List.replicate (N - 1) 0)) t := by
  intro j
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have := step_ag N (min j N) _ (by omega) ih
    intro i hi
    exact this i (by omega)

lemma int_mod_two (z : ℤ) : z % 2 = 1 ↔ (z : ZMod 2) = 1 := by
  have := ZMod.intCast_eq_intCast_iff' z 1 2
  push_cast at this
  rw [this]

end A158119Sol

open A158119Sol in
theorem solution : type_of% @_root_.OeisA158119.a158119_odd_iff := by
  intro m
  have h := series_ag (m + 1) (m + 1) m (by omega)
  have ha : OeisA158119.a m = (OeisA158119.series (m + 1)).getD m 0 := rfl
  rw [int_mod_two, ha]
  unfold OeisA158119.series
  rw [h]
  unfold t
  split_ifs with hc <;> simp [hc]
