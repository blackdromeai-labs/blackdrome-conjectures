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
import Blackdrome.Statements.OEIS_A285074_1

namespace OeisA285074Sol
open OeisA285074

def S (u : List ℕ) : List ℕ := (u.flatMap sigma).flatMap sigma

lemma S_append (u v : List ℕ) : S (u ++ v) = S u ++ S v := by
  simp [S, List.flatMap_append]

lemma S_cons (c : ℕ) (u : List ℕ) : S (c :: u) = S [c] ++ S u := by
  rw [← S_append]; rfl

lemma S_zero : S [0] = [0,1,0,1,0] := by decide

lemma S_ne (c : ℕ) (hc : c ≠ 0) : S [c] = [1,0,0,1,0,1,0] := by
  simp [S, sigma, hc]

lemma S_count (u : List ℕ) : (S u).count 0 + u.count 0 = 4 * u.length ∧
    (S u).length + 2 * u.count 0 = 7 * u.length := by
  induction u with
  | nil => simp [S]
  | cons c u ih =>
    rw [S_cons]
    by_cases hc : c = 0
    · subst hc; rw [S_zero]; simp [List.count_cons]; omega
    · rw [S_ne c hc]; simp [List.count_cons, hc]; omega

noncomputable def G (p : List ℕ) : Prop :=
  0 < (p.count 0 : ℝ) - ((p.length : ℝ) - 1) * (2 - Real.sqrt 2) ∧
  (p.count 0 : ℝ) - ((p.length : ℝ) - 1) * (2 - Real.sqrt 2) ≤ 1

lemma sqrt2_facts : Real.sqrt 2 ^ 2 = 2 ∧ 1.41 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma core (s z L zi li : ℝ) (hs : s^2 = 2) (e : ℝ) (he : e = z - (L-1)*(2-s)) :
    (4*L - z + zi) - ((7*L - 2*z + li) - 1) * (2 - s)
      = (3 - 2*s)*e + (zi - 2*li - 8 + (li+6)*s) := by
  subst he; linear_combination (2*(L-1)) * hs

lemma good_S (u : List ℕ) (h : ∀ m ≤ u.length, G (u.take m)) :
    ∀ m ≤ (S u).length, G ((S u).take m) := by
  induction u using List.reverseRecOn with
  | nil =>
    intro m hm
    obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
    simp [S] at hm ⊢
    unfold G; simp; linarith
  | append_singleton u c ih =>
    intro m hm
    have hu : ∀ m ≤ u.length, G (u.take m) := fun m hm' => by
      have := h m (by simp; omega)
      rwa [List.take_append_of_le_length hm'] at this
    have hGu : G u := by simpa using hu u.length le_rfl
    have hGuc : G (u ++ [c]) := by
      have := h (u.length+1) (by simp)
      rwa [show u.length + 1 = (u++[c]).length by simp, List.take_length] at this
    rw [S_append] at hm ⊢
    by_cases hmS : m ≤ (S u).length
    · rw [List.take_append_of_le_length hmS]; exact ih hu m hmS
    · obtain ⟨i, rfl⟩ : ∃ i, m = (S u).length + i := ⟨m - (S u).length, by omega⟩
      rw [List.take_length_add_append]
      obtain ⟨hc1, hc2⟩ := S_count u
      obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
      set s := Real.sqrt 2 with hsdef
      have hz' : (((S u).count 0 : ℕ) : ℝ) = 4 * (u.length : ℝ) - (u.count 0 : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hc1; push_cast at this; linarith
      have hL' : (((S u).length : ℕ) : ℝ) = 7 * (u.length : ℝ) - 2 * (u.count 0 : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hc2; push_cast at this; linarith
      unfold G at hGu hGuc ⊢
      simp only [List.count_append, List.length_append, Nat.cast_add] at hGuc ⊢
      rw [hz', hL']
      set e := (u.count 0 : ℝ) - ((u.length : ℝ) - 1) * (2 - s) with he
      have h32 : 0 < 3 - 2 * s := by linarith
      by_cases hc : c = 0
      · subst hc
        rw [S_zero] at hm ⊢
        have hle : e ≤ 2 - s := by
          simp at hGuc; nlinarith [hGuc.2]
        simp at hm
        have key := fun zi li => core s (u.count 0) u.length zi li hs e he
        interval_cases i <;> simp <;>
          [have k := key 0 0; have k := key 1 1; have k := key 1 2; have k := key 2 3;
           have k := key 2 4; have k := key 3 5] <;> norm_num at k <;>
          constructor <;>
          linarith [mul_le_mul_of_nonneg_left hle h32.le, mul_pos h32 hGu.1,
            mul_le_mul_of_nonneg_left hGu.2 h32.le]
      · rw [S_ne c hc] at hm ⊢
        have hlt : 2 - s < e := by
          simp [hc] at hGuc; nlinarith [hGuc.1]
        simp at hm
        have key := fun zi li => core s (u.count 0) u.length zi li hs e he
        interval_cases i <;> simp <;>
          [have k := key 0 0; have k := key 0 1; have k := key 1 2; have k := key 2 3;
           have k := key 2 4; have k := key 3 5; have k := key 3 6; have k := key 4 7] <;>
          norm_num at k <;>
          constructor <;>
          linarith [mul_lt_mul_of_pos_left hlt h32, mul_pos h32 hGu.1,
            mul_le_mul_of_nonneg_left hGu.2 h32.le]

lemma w_succ (k : ℕ) : w (k+1) = S (w k) := rfl

lemma good_w (k : ℕ) : ∀ m ≤ (w k).length, G ((w k).take m) := by
  induction k with
  | zero =>
    intro m hm
    obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
    simp [w] at hm
    interval_cases m <;> simp [w, G] <;> first | linarith | (constructor <;> linarith)
  | succ k ih => rw [w_succ]; exact good_S _ ih

lemma S_prefix {u v : List ℕ} (h : u <+: v) : S u <+: S v := by
  obtain ⟨r, rfl⟩ := h
  rw [S_append]; exact List.prefix_append _ _

lemma w_prefix_succ (k : ℕ) : w k <+: w (k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [w_succ, w_succ]; exact S_prefix ih

lemma w_prefix {k k' : ℕ} (h : k ≤ k') : w k <+: w k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (w_prefix_succ k')

lemma w_len (k : ℕ) : 2 ^ k ≤ (w k).length := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    rw [w_succ]
    have := (S_count (w k)).2
    have := List.count_le_length (a := 0) (l := w k)
    rw [pow_succ]; omega

lemma tw (K m : ℕ) (hm : m < (w K).length) : t m = (w K)[m] := by
  unfold t
  have h1 : m < (w (Nat.log 2 m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m) (w_len _)
  rw [List.getD_eq_getElem _ _ h1]
  rcases le_total (Nat.log 2 m + 1) K with h | h
  · exact (w_prefix h).getElem h1
  · exact ((w_prefix h).getElem hm).symm

lemma count_eq (K v : ℕ) (hv : v ≤ (w K).length) :
    Nat.count (fun m => t m = 0) v = ((w K).take v).count 0 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.count_succ, ih (by omega), List.take_succ, List.count_append,
      List.getElem?_eq_getElem (by omega), tw K v (by omega)]
    by_cases h0 : (w K)[v] = 0 <;> simp [h0]

lemma CB (v : ℕ) : 0 < (Nat.count (fun m => t m = 0) v : ℝ) - ((v : ℝ) - 1) * (2 - Real.sqrt 2) ∧
    (Nat.count (fun m => t m = 0) v : ℝ) - ((v : ℝ) - 1) * (2 - Real.sqrt 2) ≤ 1 := by
  have hv : v ≤ (w v).length := le_trans (Nat.lt_two_pow_self).le (w_len v)
  have := good_w v v hv
  unfold G at this
  rw [count_eq v v hv]
  simpa [List.length_take, Nat.min_eq_left hv] using this

end OeisA285074Sol

open OeisA285074Sol in
theorem solution : type_of% @_root_.OeisA285074.a_approx := by
  intro n hn
  obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
  set P : ℕ → Prop := fun m => OeisA285074.t m = 0 with hP
  have hinf : (setOf P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have h1 : ∀ j, a < j → ¬ P j := fun j hj hj' => hcon j hj' hj
    have e : Nat.count P (a+4) = Nat.count P (a+1) := by
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ]
      simp [h1 (a+1) (by omega), h1 (a+2) (by omega), h1 (a+3) (by omega)]
    have c1 := CB (a+1)
    have c2 := CB (a+4)
    rw [e] at c2
    push_cast at c1 c2
    nlinarith [c1.2, c2.1]
  have hp : P (Nat.nth P (n-1)) := Nat.nth_mem_of_infinite hinf (n-1)
  have hc : Nat.count P (Nat.nth P (n-1)) = n - 1 := Nat.count_nth_of_infinite hinf (n-1)
  set p := Nat.nth P (n-1) with hpdef
  have hc1 : Nat.count P (p+1) = n := by
    rw [Nat.count_succ, hc]; simp only [hp, if_true]; omega
  have ha : OeisA285074.a n = p + 1 := rfl
  have cb := CB (p+1)
  rw [hc1] at cb
  rw [ha]
  push_cast at cb ⊢
  obtain ⟨cb1, cb2⟩ := cb
  have hr : (0:ℝ) < Real.sqrt 2 / 2 + 1 := by linarith
  have k1 := mul_lt_mul_of_pos_right cb1 hr
  have k2 := mul_le_mul_of_nonneg_right cb2 hr.le
  constructor <;> nlinarith [k1, k2, hs]
