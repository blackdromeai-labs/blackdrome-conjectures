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
import Blackdrome.Statements.OEIS_A368634_1

open OeisA368634

namespace BdrSol

def st (n : ℕ) : List ℤ × List ℤ × List ℤ × List ℤ := (step^[n]) ([1], [1], [1], [1])

lemma st_succ (n : ℕ) : st (n+1) = step (st n) := by
  simp only [st, Function.iterate_succ_apply']

lemma step_fst (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).1 = s.1 ++ [(if (s.1.length - 1) % 2 = 0 then 1 else 2) * s.2.1.getD (s.1.length - 1) 0] := rfl

lemma step_snd (s : List ℤ × List ℤ × List ℤ × List ℤ) :
    (step s).2.1 = s.2.1 ++ [∑ i ∈ Finset.range (s.1.length + 1),
      (step s).1.getD i 0 * (step s).1.getD (s.1.length - i) 0] := rfl

lemma a_eq (n : ℕ) : a n = (st n).1.getD n 0 := by
  unfold a st
  rfl

lemma getD_app_lt (l : List ℤ) (v : ℤ) (i : ℕ) (h : i < l.length) :
    (l ++ [v]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_eq (l : List ℤ) (v : ℤ) (i : ℕ) (h : i = l.length) :
    (l ++ [v]).getD i 0 = v := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma inv (n : ℕ) : (st n).1.length = n+1 ∧ (st n).2.1.length = n+1 ∧
    (∀ i ≤ n, (st n).1.getD i 0 = a i) ∧
    (∀ m ≤ n, (st n).2.1.getD m 0 = ∑ i ∈ Finset.range (m+1), a i * a (m-i)) := by
  induction n with
  | zero =>
    have h0 : a 0 = 1 := by decide +kernel
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact (a_eq 0).symm
    · intro m hm
      obtain rfl : m = 0 := by omega
      simp [h0, st]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have l1 : (st (n+1)).1.length = n+2 := by
      rw [st_succ, step_fst]; simp [h1]
    have l2 : (st (n+1)).2.1.length = n+2 := by
      rw [st_succ, step_snd]; simp [h2]
    have hA : ∀ i ≤ n+1, (st (n+1)).1.getD i 0 = a i := by
      intro i hi
      rcases Nat.lt_or_ge i (n+1) with h | h
      · rw [st_succ, step_fst, getD_app_lt _ _ _ (by omega)]
        exact h3 i (by omega)
      · obtain rfl : i = n+1 := by omega
        exact (a_eq (n+1)).symm
    refine ⟨l1, l2, hA, ?_⟩
    intro m hm
    rcases Nat.lt_or_ge m (n+1) with h | h
    · rw [st_succ, step_snd, getD_app_lt _ _ _ (by omega)]
      exact h4 m (by omega)
    · obtain rfl : m = n+1 := by omega
      rw [st_succ, step_snd, getD_app_eq _ _ _ (by omega), h1]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← st_succ, hA i (by omega), hA (n+1-i) (by omega)]

lemma a_rec (n : ℕ) : a (n+1) =
    (if n % 2 = 0 then 1 else 2) * ∑ i ∈ Finset.range (n+1), a i * a (n-i) := by
  obtain ⟨h1, h2, h3, h4⟩ := inv n
  rw [a_eq (n+1), st_succ, step_fst, getD_app_eq _ _ _ (by omega), h1]
  simp only [Nat.add_sub_cancel]
  rw [h4 n le_rfl]

lemma conv_mod (k : ℕ) : ∃ t : ℤ,
    ∑ i ∈ Finset.range (2*k+1), a i * a (2*k-i) = 2 * t + a k * a k := by
  refine ⟨∑ i ∈ Finset.range k, a i * a (2*k-i), ?_⟩
  have e : 2*k+1 = (k+1) + k := by omega
  rw [e, Finset.sum_range_add, Finset.sum_range_succ]
  have : ∑ x ∈ Finset.range k, a (k+1+x) * a (2*k-(k+1+x))
      = ∑ i ∈ Finset.range k, a i * a (2*k-i) := by
    rw [← Finset.sum_range_reflect (fun i => a i * a (2*k-i)) k]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    have e1 : 2*k - (k-1-x) = k+1+x := by omega
    have e2 : 2*k - (k+1+x) = k-1-x := by omega
    rw [e1, e2, mul_comm]
  rw [this]
  have e3 : 2*k - k = k := by omega
  rw [e3]
  ring

lemma main (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 : a 0 = 1 := by decide +kernel
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by rw [h0]; rfl⟩
    | succ m =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hm : (2*k) % 2 = 0 := by omega
        obtain ⟨t, ht⟩ := conv_mod k
        have hpar : a (2*k+1) % 2 = a k % 2 := by
          rw [a_rec, if_pos hm, one_mul, ht]
          rcases Int.even_or_odd' (a k) with ⟨c, hc | hc⟩
          · rw [hc]
            have : 2 * t + 2 * c * (2 * c) = 2 * (t + 2*c*c) := by ring
            rw [this]; omega
          · rw [hc]
            have : 2 * t + (2 * c + 1) * (2 * c + 1) = 2 * (t + 2*c*c + 2*c) + 1 := by ring
            rw [this]; omega
        rw [hpar, ih k (by omega)]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨j+1, by rw [pow_succ]; omega⟩
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp at hj
          | succ j => exact ⟨j, by rw [pow_succ] at hj; omega⟩
      · have hm : ¬ (2*k+1) % 2 = 0 := by omega
        rw [a_rec, if_neg hm]
        constructor
        · intro h; omega
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp at hj
          | succ j => rw [pow_succ] at hj; omega

end BdrSol

theorem solution : type_of% @_root_.OeisA368634.a_odd_iff := fun n => BdrSol.main n
