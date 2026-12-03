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
import FormalConjectures.OEIS.«331631»

open OeisA331631

lemma stop_exists (s : ℕ) : ∃ e, StopsAt s e := by
  classical
  have hex : ∃ e, 0 < e ∧ ContainsSeed s (s * 3 ^ e) := by
    let m := 10 ^ (Nat.digits 10 s).length
    have hm : 0 < m := by dsimp [m]; positivity
    have hs : s < m := Nat.lt_base_pow_length_digits (by decide)
    have hc : Nat.Coprime 3 m := (by decide : Nat.Coprime 3 10).pow_right _
    have he := Nat.ModEq.pow_totient hc
    have hmod : s * 3 ^ m.totient % m = s := by
      calc
        s * 3 ^ m.totient % m = (s * 1) % m := (Nat.ModEq.refl s |>.mul he)
        _ = s := by simpa using Nat.mod_eq_of_lt hs
    refine ⟨m.totient, Nat.totient_pos.mpr hm, ?_⟩
    have hval : s + m * (s * 3 ^ m.totient / m) = s * 3 ^ m.totient := by
      simpa [hmod] using Nat.mod_add_div (s * 3 ^ m.totient) m
    unfold ContainsSeed
    rw [← hval, ← Nat.digits_append_digits (by decide : 0 < 10)]
    exact List.prefix_append _ _ |>.isInfix
  let e := Nat.find hex
  refine ⟨e, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hje hc
  exact Nat.find_min hex hje ⟨hj, hc⟩

lemma missing_exists (l : List ℕ) : ∃ s, 0 < s ∧ s ∉ l := by
  refine ⟨l.sum + 1, by omega, ?_⟩
  intro h
  have := List.single_le_sum (fun x _ ↦ Nat.zero_le x) _ h
  omega

noncomputable def seed (l : List ℕ) : ℕ := Nat.find (missing_exists l)
lemma seed_spec (l : List ℕ) : LeastMissing l (seed l) := by
  refine ⟨(Nat.find_spec (missing_exists l)).1,
    (Nat.find_spec (missing_exists l)).2, ?_⟩
  intro x hx
  simp only [Finset.mem_Ico] at hx
  by_contra hn
  exact Nat.find_min (missing_exists l) hx.2 ⟨hx.1, hn⟩

noncomputable def stop (s : ℕ) : ℕ := Classical.choose (stop_exists s)
lemma stop_spec (s : ℕ) : StopsAt s (stop s) := Classical.choose_spec (stop_exists s)

lemma chain_cancel {x s j k : ℕ} (h : x * 3 ^ j = s * 3 ^ k) (hj : j ≤ k) :
    x = s * 3 ^ (k - j) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 ^ j by positivity)
  calc
    x * 3 ^ j = s * 3 ^ k := h
    _ = (s * 3 ^ (k - j)) * 3 ^ j := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

def Closed (l : List ℕ) : Prop := ∀ x j, 0 < x → x * 3 ^ j ∈ l → x ∈ l

lemma block_mem {s e x : ℕ} : x ∈ blockValues s e ↔ ∃ j ≤ e, s * 3 ^ j = x := by
  simp only [blockValues, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩

lemma closed_append {l : List ℕ} {s e : ℕ} (hl : Closed l) (hs : LeastMissing l s) :
    Closed (l ++ blockValues s e) := by
  intro x j hx hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact List.mem_append_left _ (hl x j hx hmem)
  · obtain ⟨k, hk, heq⟩ := block_mem.mp hmem
    by_cases hj : j ≤ k
    · apply List.mem_append_right
      apply block_mem.mpr
      exact ⟨k-j, by omega, (chain_cancel heq.symm hj).symm⟩
    · have heq' := chain_cancel heq (by omega : k ≤ j)
      have hp : 1 < 3 ^ (j-k) := Nat.one_lt_pow (by omega) (by decide)
      have hxs : x < s := by nlinarith
      exact List.mem_append_left _ (hs.2.2 x (by simp; omega))

lemma nodup_append_block {l : List ℕ} {s e : ℕ} (hn : l.Nodup)
    (hl : Closed l) (hs : LeastMissing l s) : (l ++ blockValues s e).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hn, ?_, ?_⟩
  · apply List.Nodup.map _ (List.nodup_range)
    intro i j hij
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    exact Nat.eq_of_mul_eq_mul_left hs.1 hij
  · intro x hx y hy hxy
    obtain ⟨j, hj, heq⟩ := block_mem.mp hy
    exact hs.2.1 (hl s j hs.1 (by simpa [heq, ← hxy] using hx))

noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n+1 => history n ++ blockValues (seed (history n)) (stop (seed (history n)))

lemma history_prefix_step (n : ℕ) : history n <+: history (n+1) := by
  exact List.prefix_append _ _

lemma history_prefix {m n : ℕ} (h : m ≤ n) : history m <+: history n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n h ih => exact ih.trans (history_prefix_step n)

lemma history_nodup_closed (n : ℕ) : (history n).Nodup ∧ Closed (history n) := by
  induction n with
  | zero => simp [history, Closed]
  | succ n ih =>
    exact ⟨nodup_append_block ih.1 ih.2 (seed_spec _),
      closed_append ih.2 (seed_spec _)⟩

lemma history_length_step (n : ℕ) :
    (history (n+1)).length = (history n).length + stop (seed (history n)) + 1 := by
  simp [history, block_values_length, Nat.add_assoc]

lemma history_length (n : ℕ) : n ≤ (history n).length := by
  induction n with
  | zero => omega
  | succ n ih => rw [history_length_step]; omega

noncomputable def seq (i : ℕ) : ℕ := (history (i+1))[i]'(by have := history_length (i+1); omega)

lemma seq_eq {i n : ℕ} (hi : i < (history n).length) : seq i = (history n)[i] := by
  unfold seq
  by_cases h : i+1 ≤ n
  · exact (history_prefix h).getElem _
  · exact ((history_prefix (by omega : n ≤ i+1)).getElem hi).symm

lemma seq_injective : Function.Injective seq := by
  intro i j hij
  have hi : i < (history (i+j+1)).length := by have := history_length (i+j+1); omega
  have hj : j < (history (i+j+1)).length := by have := history_length (i+j+1); omega
  rw [seq_eq hi, seq_eq hj] at hij
  exact (history_nodup_closed _).1.getElem_inj_iff.mp hij

lemma history_covers (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : k ∈ history n := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hmem : k ∈ history n
    · exact (history_prefix_step n).subset hmem
    · have hs := seed_spec (history n)
      have hsl : n < seed (history n) := by
        by_contra! h
        have hc : ∀ t, 0 < t → t ≤ n → t ∈ history n := by
          intro t ht htn
          exact ih t ht htn
        exact hs.2.1 (hc _ hs.1 h)
      have hsu : seed (history n) ≤ k := Nat.find_min' (missing_exists _) ⟨hk, hmem⟩
      have heq : seed (history n) = k := by omega
      apply List.mem_append_right
      apply block_mem.mpr
      exact ⟨0, Nat.zero_le _, by simp [heq]⟩

lemma seq_block (n j : ℕ) (hj : j ≤ stop (seed (history n))) :
    seq ((history n).length + j) = seed (history n) * 3 ^ j := by
  have hi : (history n).length + j < (history (n+1)).length := by
    rw [history_length_step]; omega
  rw [seq_eq hi]
  simp [history, List.getElem_append_right, blockValues]

lemma seq_follows : FollowsRule seq := by
  refine ⟨fun n ↦ (history n).length, fun n ↦ stop (seed (history n)), rfl, ?_⟩
  intro n
  dsimp only
  have hseed : seq (history n).length = seed (history n) := by
    simpa using seq_block n 0 (Nat.zero_le _)
  rw [hseed]
  refine ⟨?_, stop_spec _, seq_block n, history_length_step n⟩
  have hs := seed_spec (history n)
  refine ⟨⟨hs.1, ?_⟩, ?_⟩
  · intro i hi heq
    apply hs.2.1
    rw [seq_eq hi] at heq
    exact heq ▸ List.getElem_mem hi
  · intro v hv
    by_contra! h
    have hm := hs.2.2 v (Finset.mem_Ico.mpr ⟨hv.1, h⟩)
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    exact hv.2 i hi (by rw [seq_eq hi]; exact heq)

lemma seq_surjective (k : ℕ) (hk : 0 < k) : ∃ n, seq n = k := by
  have hm := history_covers k k hk le_rfl
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
  exact ⟨i, by rw [seq_eq hi]; exact heq⟩

theorem solution : type_of% @_root_.OeisA331631.conjecture := by
  exact ⟨seq, seq_follows, seq_injective, seq_surjective⟩
