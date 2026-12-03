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
import Blackdrome.Statements.OEIS_A396804_1

namespace BdrSol
open OeisA396804 Finset

def E : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, k => ∑ i ∈ (range (m+1)).attach,
      m.choose i.1 * (∑ j ∈ Icc 1 k, (i.1+1) * E i.1 (j+3)) * E (m - i.1) k
  termination_by m => m
  decreasing_by
    · have := mem_range.1 i.2; omega
    · omega

def S (i k : ℕ) : ℕ := ∑ j ∈ Icc 1 k, i * E (i-1) (j+3)

lemma E_succ (m k : ℕ) : E (m+1) k = ∑ i ∈ range (m+1), m.choose i * S (i+1) k * E (m-i) k := by
  rw [E]
  exact sum_attach (range (m+1)) (fun i => m.choose i * (∑ j ∈ Icc 1 k, (i+1) * E i (j+3)) * E (m - i) k)

lemma key (m k : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ Ico 1 (m+1), s * (m+1).choose s * ((m+1-s) * E (m+1-s-1) k) * S s k
      = ((m+1) * E m k) * m := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p+1 := ⟨m-1, by omega⟩
  rw [sum_Ico_eq_sum_range, E_succ, mul_sum, sum_mul]
  refine sum_congr (by congr 1) (fun i hi => ?_)
  have hi' : i ≤ p := by have := mem_range.1 hi; omega
  have h1 : (p+1+1).choose (1+i) * (p+1+1 - (1+i)) = (p+1+1) * (p+1).choose (1+i) := by
    have := Nat.choose_mul_succ_eq (p+1) (1+i)
    rw [← this, mul_comm]
  have h2 : (p+1).choose (1+i) * (1+i) = (p+1) * p.choose i := by
    have := Nat.add_one_mul_choose_eq p i
    rw [add_comm 1 i]; exact this.symm
  have e1 : p+1+1-(1+i)-1 = p - i := by omega
  have e2 : 1+i = i+1 := by omega
  rw [e1]
  calc (1+i) * (p+1+1).choose (1+i) * ((p+1+1-(1+i)) * E (p-i) k) * S (1+i) k
      = ((p+1+1).choose (1+i) * (p+1+1-(1+i))) * (1+i) * E (p-i) k * S (1+i) k := by ring
    _ = (p+1+1) * ((p+1).choose (1+i) * (1+i)) * E (p-i) k * S (1+i) k := by rw [h1]; ring
    _ = _ := by rw [h2, e2]; ring

def step (K : ℕ) (T : List (List ℕ)) (i : ℕ) : List (List ℕ) :=
    T ++ [(List.range (K + 1)).map (fun k =>
      (∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * ((T[i + 2 - s]!).getD k 0) *
        (∑ j ∈ Finset.Icc 1 k, (T[s]!).getD (j + ell - 1) 0)) / (i + 1))]

def F (K t : ℕ) := (List.range t).foldl (step K) [[], List.replicate (K + 1) 1]

lemma F_succ (K t : ℕ) : F K (t+1) = step K (F K t) t := by
  simp [F, List.range_succ, List.foldl_append]

lemma F_len (K t : ℕ) : (F K t).length = t+2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [F_succ]; simp [step, ih]

lemma F_spec (K t : ℕ) : ∀ n k, 1 ≤ n → n ≤ t+1 → k + 3*(n-1) ≤ K →
    ((F K t)[n]!).getD k 0 = n * E (n-1) k := by
  induction t with
  | zero =>
    intro n k h1 h2 h3
    have : n = 1 := by omega
    subst this
    have hk : k < K+1 := by omega
    simp [F, E, List.getD_eq_getElem?_getD, hk]
  | succ t ih =>
    intro n k h1 h2 h3
    rw [F_succ]
    unfold step
    have hl := F_len K t
    by_cases hn : n ≤ t+1
    · have : n < (F K t).length := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this,
        ← List.getElem!_eq_getElem?_getD]
      exact ih n k h1 hn h3
    · have hn' : n = t+2 := by omega
      subst hn'
      have hk : k < K+1 := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      simp only [Option.map_some, Option.getD_some]
      have : ∑ s ∈ Finset.Ico 1 (t + 2), s * (t + 2).choose s * (((F K t)[t + 2 - s]!).getD k 0) *
            (∑ j ∈ Finset.Icc 1 k, ((F K t)[s]!).getD (j + ell - 1) 0)
          = ((t+2) * E (t+1) k) * (t+1) := by
        rw [← key (t+1) k (by omega)]
        refine sum_congr rfl (fun s hs => ?_)
        have hs' := mem_Ico.1 hs
        rw [ih (t+2-s) k (by omega) (by omega) (by omega)]
        congr 1
        unfold S
        refine sum_congr rfl (fun j hj => ?_)
        have hj' := mem_Icc.1 hj
        have e : j + ell - 1 = j+3 := by unfold ell; omega
        rw [e, ih s (j+3) (by omega) (by omega) (by omega)]
      rw [this, Nat.mul_div_cancel _ (by omega)]
      rfl

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = n * E (n-1) 1 := by
  have : a n = ((F (ell + (n - 1) * (ell - 1) + 2) (n-1))[n]!).getD 1 0 := rfl
  rw [this]
  exact F_spec _ _ n 1 hn (by omega) (by unfold ell; omega)

def red (n : ℕ) : ℕ := if n < 9 then n else (n-3) % 6 + 3
def Ht : List (List (ZMod 3)) := [[1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 0, 1, 2, 0, 1, 2], [0, 0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 2, 0, 1, 2, 0, 1, 2], [0, 2, 1, 0, 2, 1, 0, 2, 1], [0, 0, 2, 0, 0, 2, 0, 0, 2], [0, 1, 1, 0, 1, 1, 0, 1, 1], [0, 1, 1, 2, 0, 0, 1, 2, 2], [0, 1, 0, 2, 2, 0, 1, 0, 0]]
def Gt : List (List (ZMod 3)) := [[0, 1, 2, 0, 1, 2, 0, 1, 2], [0, 2, 0, 0, 2, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 2, 0, 1, 1, 2, 0], [0, 0, 0, 2, 0, 1, 1, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def h (n k : ℕ) : ZMod 3 := (Ht[red n]!)[k % 9]!
def g (n k : ℕ) : ZMod 3 := (Gt[red n]!)[k % 9]!

def nx (a : Fin 9) : Fin 9 := if h : a.val = 8 then 3 else ⟨a.val+1, by omega⟩

lemma red_lt (n : ℕ) : red n < 9 := by unfold red; split <;> omega

def rd (n : ℕ) : Fin 9 := ⟨red n, red_lt n⟩

lemma rd_succ (n : ℕ) : rd (n+1) = nx (rd n) := by
  apply Fin.ext
  unfold nx rd
  dsimp only
  split
  · rename_i h; unfold red at h ⊢; show _ = 3; split at h <;> split <;> omega
  · rename_i h; dsimp only; unfold red at h ⊢; split at h <;> split <;> omega

def stp (c : Fin 9 → Fin 9 → ZMod 3) : Fin 9 → Fin 9 → ZMod 3 :=
  fun a b => c (nx a) b + c a (nx b)

def c0 (k : ℕ) : Fin 9 → Fin 9 → ZMod 3 := fun a b => (Gt[a.val]!)[k % 9]! * (Ht[b.val]!)[k % 9]!

def C (k M : ℕ) := stp^[M] (c0 k)

lemma C_sum (k M : ℕ) : ∀ x y : ℕ, C k M (rd x) (rd y)
    = ∑ j ∈ range (M+1), (M.choose j : ZMod 3) * (g (j+x) k * h (M-j+y) k) := by
  induction M with
  | zero => intro x y; simp [C, c0, g, h, rd]
  | succ M ih =>
    intro x y
    have : C k (M+1) = stp (C k M) := by
      unfold C; rw [Function.iterate_succ_apply']
    rw [this]
    unfold stp
    rw [← rd_succ, ← rd_succ, ih, ih]
    rw [sum_range_succ' _ (M+1)]
    have e1 : ∑ i ∈ range (M+1), ((M+1).choose (i+1) : ZMod 3) * (g (i+1+x) k * h (M+1-(i+1)+y) k)
        = ∑ i ∈ range (M+1), (M.choose i : ZMod 3) * (g (i+(x+1)) k * h (M-i+y) k)
          + ∑ i ∈ range (M+1), (M.choose (i+1) : ZMod 3) * (g (i+1+x) k * h (M-i+y) k) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Nat.choose_succ_succ', Nat.succ_sub_succ, show i+1+x = i+(x+1) by omega]
      push_cast; ring
    have e2 : ∑ j ∈ range (M+1), (M.choose j : ZMod 3) * (g (j+x) k * h (M-j+(y+1)) k)
        = ∑ i ∈ range (M+1), (M.choose (i+1) : ZMod 3) * (g (i+1+x) k * h (M-i+y) k)
          + ((M+1).choose 0 : ZMod 3) * (g (0+x) k * h (M+1-0+y) k) := by
      rw [sum_range_succ' _ M, sum_range_succ _ M, Nat.choose_succ_self]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.sub_zero]
      congr 1
      · refine sum_congr rfl (fun i hi => ?_)
        have := mem_range.1 hi
        rw [show M-(i+1)+(y+1) = M-i+y by omega]
      · rw [show M+(y+1) = M+1+y by omega]
    rw [e1, e2, add_assoc]

lemma C_mod (k M : ℕ) : C (k % 9) M = C k M := by
  unfold C c0; rw [Nat.mod_mod]

lemma rd_val (a : Fin 9) : rd a.val = a := by
  apply Fin.ext; show red a.val = a.val; unfold red; rw [if_pos a.isLt]

lemma baseS : ∀ k a b : Fin 9,
    ∑ j ∈ range 10, (Nat.choose 9 j : ZMod 3) * (g (j+a.val) k.val * h (9-j+b.val) k.val)
    = ∑ j ∈ range 4, (Nat.choose 3 j : ZMod 3) * (g (j+a.val) k.val * h (3-j+b.val) k.val) := by
  decide +kernel

lemma base (k : Fin 9) : C k.val 9 = C k.val 3 := by
  funext a b
  rw [← rd_val a, ← rd_val b, C_sum, C_sum]
  exact baseS k a b

lemma smallS : ∀ k M : Fin 9,
    ∑ j ∈ range (M.val+1), (Nat.choose M.val j : ZMod 3) * (g (j+0) k.val * h (M.val-j+0) k.val)
    = h (M.val+1) k.val := by
  decide +kernel

lemma small (k M : Fin 9) : C k.val M.val (rd 0) (rd 0) = h (M.val+1) k.val := by
  rw [C_sum]; exact smallS k M

lemma C_per (k d : ℕ) : C k (d+9) = C k (d+3) := by
  have hb := base ⟨k % 9, Nat.mod_lt _ (by omega)⟩
  simp only [C_mod] at hb
  unfold C at hb ⊢
  rw [Function.iterate_add_apply, hb, ← Function.iterate_add_apply]

lemma red_per (n : ℕ) (hn : 3 ≤ n) : red (n+6) = red n := by
  unfold red; split <;> split <;> omega

lemma main_id (k M : ℕ) : C k M (rd 0) (rd 0) = h (M+1) k := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < 9
    · have := small ⟨k % 9, Nat.mod_lt _ (by omega)⟩ ⟨M, hM⟩
      simp only [C_mod] at this
      rw [this]; unfold h; rw [Nat.mod_mod]
    · obtain ⟨d, rfl⟩ : ∃ d, M = d+9 := ⟨M-9, by omega⟩
      rw [C_per, ih (d+3) (by omega)]
      unfold h
      rw [show d+9+1 = (d+3+1)+6 by omega, red_per (d+3+1) (by omega)]

lemma g_zero : ∀ r : Fin 9, (Gt[r.val]!)[0]! = 0 := by decide +kernel
lemma g_step : ∀ n : Fin 9, ∀ k : Fin 9, (Gt[n.val]!)[(k.val+1) % 9]!
    = (Gt[n.val]!)[k.val]! + ((n.val+1 : ℕ) : ZMod 3) * (Ht[n.val]!)[(k.val+4) % 9]! := by decide +kernel

lemma cast_red (n : ℕ) : ((red n + 1 : ℕ) : ZMod 3) = ((n+1 : ℕ) : ZMod 3) := by
  rw [ZMod.natCast_eq_natCast_iff']
  unfold red; split <;> omega

lemma g_sum (n k : ℕ) : g n k = ∑ j ∈ Icc 1 k, ((n+1 : ℕ) : ZMod 3) * h n (j+3) := by
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    show (Gt[red n]!)[0 % 9]! = 0
    exact g_zero (rd n)
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih]
    have := g_step (rd n) ⟨k % 9, Nat.mod_lt _ (by omega)⟩
    simp only [rd] at this
    rw [cast_red] at this
    unfold g h
    rw [show (k+1) % 9 = (k % 9 + 1) % 9 by omega, show (k+1+3) % 9 = (k % 9 + 4) % 9 by omega]
    exact this

lemma E_mod (m : ℕ) : ∀ k, (E m k : ZMod 3) = h m k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    cases m with
    | zero =>
      have : ∀ r : Fin 9, (Ht[0]!)[r.val]! = 1 := by decide +kernel
      have := this ⟨k % 9, Nat.mod_lt _ (by omega)⟩
      simp [E, h, red] at this ⊢
      exact this.symm
    | succ m =>
      rw [← main_id k m, C_sum, E_succ]
      push_cast
      refine sum_congr rfl (fun i hi => ?_)
      have hi' := mem_range.1 hi
      have hS : (S (i+1) k : ZMod 3) = g i k := by
        rw [g_sum]
        unfold S
        push_cast
        refine sum_congr rfl (fun j _ => ?_)
        rw [ih i (by omega)]
      rw [hS, ih (m-i) (by omega), add_zero, add_zero, mul_assoc]

end BdrSol

theorem solution : type_of% @_root_.OeisA396804.mod_three := by
  intro n hn
  rw [BdrSol.a_eq n hn]
  have h1 := BdrSol.E_mod (n-1) 1
  have h2 : ((n * BdrSol.E (n-1) 1 : ℕ) : ZMod 3)
      = (([1, 2, 0, 1, 1, 0][(n - 1) % 6]! : ℕ) : ZMod 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [Nat.add_sub_cancel] at h1 ⊢
    push_cast [h1]
    have fin : ∀ r : Fin 9, ((r.val : ZMod 3) + 1) * (BdrSol.Ht[r.val]!)[1]!
        = (([1, 2, 0, 1, 1, 0][r.val % 6]! : ℕ) : ZMod 3) := by decide +kernel
    have hf := fin (BdrSol.rd m)
    have e1 : (BdrSol.red m) % 6 = m % 6 := by unfold BdrSol.red; split <;> omega
    have e2 : ((BdrSol.red m : ℕ) : ZMod 3) + 1 = (m : ZMod 3) + 1 := by
      have := BdrSol.cast_red m
      push_cast at this; exact this
    simp only [BdrSol.rd, Nat.cast_one] at hf
    rw [e1, e2] at hf
    show (↑m + 1) * (BdrSol.Ht[BdrSol.red m]!)[1 % 9]! = _
    exact hf
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  rw [h2]
  apply Nat.mod_eq_of_lt
  have : ∀ r : Fin 6, [1, 2, 0, 1, 1, 0][r.val]! < 3 := by decide
  exact this ⟨(n-1) % 6, Nat.mod_lt _ (by omega)⟩
