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
import Blackdrome.Statements.OEIS_A283967_1

namespace OeisA283967.Sol
open OeisA283967

noncomputable def rr : ℝ := (7 + Real.sqrt 17) / 4

noncomputable def D (u : List ℕ) : ℝ := (rr - 1) * (u.count 0 : ℝ) - ((u.length : ℝ) - u.count 0)

lemma D_append (a b : List ℕ) : D (a ++ b) = D a + D b := by
  simp only [D, List.count_append, List.length_append]; push_cast; ring

lemma fm_counts (v : List ℕ) :
    (v.flatMap sigma).count 0 + 2 * v.count 0 = 2 * v.length ∧
    (v.flatMap sigma).length + 4 * v.count 0 = 5 * v.length := by
  induction v with
  | nil => simp
  | cons c v ih =>
    have := List.count_le_length (a := 0) (l := v)
    by_cases hc : c = 0
    · subst hc; simp [List.flatMap_cons, sigma, List.count_cons] at *; omega
    · simp [List.flatMap_cons, sigma, hc, List.count_cons] at *; omega

lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma D_fm (v : List ℕ) : D (v.flatMap sigma) = (5 - 2 * rr) * D v := by
  obtain ⟨h1, h2⟩ := fm_counts v
  have e1 : ((v.flatMap sigma).count 0 : ℝ) = 2 * v.length - 2 * v.count 0 := by
    have : ((v.flatMap sigma).count 0 : ℝ) + 2 * v.count 0 = 2 * v.length := by exact_mod_cast h1
    linarith
  have e2 : ((v.flatMap sigma).length : ℝ) = 5 * v.length - 4 * v.count 0 := by
    have : ((v.flatMap sigma).length : ℝ) + 4 * v.count 0 = 5 * v.length := by exact_mod_cast h2
    linarith
  have hs := sqrt17_sq
  simp only [D, rr, e1, e2]
  linear_combination ((v.count 0 : ℝ) / 8) * hs

lemma split_fm (v : List ℕ) : ∀ u s : List ℕ, v.flatMap sigma = u ++ s →
    (u = v.flatMap sigma ∧ s = []) ∨ ∃ v1 c v3 p q, v = v1 ++ c :: v3 ∧ sigma c = p ++ q ∧
      q ≠ [] ∧ u = v1.flatMap sigma ++ p ∧ s = q ++ v3.flatMap sigma := by
  induction v with
  | nil =>
    intro u s h
    simp at h
    left; simp [h.1, h.2]
  | cons c v ih =>
    intro u s h
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hu, hv⟩ | ⟨c', hc, hs⟩
    · rcases ih a' s hv with ⟨h1, h2⟩ | ⟨v1, c2, v3, p, q, e1, e2, e3, e4, e5⟩
      · left; subst h1; simp [hu, h2, List.flatMap_cons]
      · right
        refine ⟨c :: v1, c2, v3, p, q, by simp [e1], e2, e3, ?_, e5⟩
        simp [hu, e4, List.flatMap_cons]
    · by_cases hc' : c' = []
      · subst hc'
        simp at hc
        cases v with
        | nil => left; simp [hc, hs, List.flatMap_cons]
        | cons d v'' =>
          right
          refine ⟨[c], d, v'', [], sigma d, by simp, by simp, ?_, by simp [hc], ?_⟩
          · unfold sigma; split <;> simp
          · simp [hs, List.flatMap_cons]
      · right
        exact ⟨[], c, v, u, c', by simp, hc, hc', by simp, hs⟩

def Inv (u s : List ℕ) : Prop :=
  -5/2 ≤ D u ∧ D u ≤ 5/2 ∧ (∀ c s', s = c :: s' → c ≠ 0 → -3/2 ≤ D u) ∧
    (∀ s', s = 0 :: s' → -1 < D u + (rr - 1) ∧ D u + (rr - 1) < 3)

lemma rr_bounds : 2.78 < rr ∧ rr < 2.7809 := by
  have h1 : (4.123 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 17 < 4.1232 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold rr; constructor <;> linarith

lemma sigma_split (c : ℕ) (p q : List ℕ) (h : sigma c = p ++ q) (hq : q ≠ []) :
    (c = 0 ∧ p = [] ∧ q = [1]) ∨ (c ≠ 0 ∧ ((p = [] ∧ q = [1,0,1,0,1]) ∨ (p = [1] ∧ q = [0,1,0,1]) ∨
      (p = [1,0] ∧ q = [1,0,1]) ∨ (p = [1,0,1] ∧ q = [0,1]) ∨ (p = [1,0,1,0] ∧ q = [1]))) := by
  have hl : (sigma c).length = p.length + q.length := by rw [h]; simp
  have hq' : 0 < q.length := List.length_pos_iff.mpr hq
  have hp : p = (sigma c).take p.length := by rw [h]; simp
  have hqq : q = (sigma c).drop p.length := by rw [h]; simp
  by_cases hc : c = 0
  · left
    simp [sigma, hc] at hl hp hqq
    refine ⟨hc, ?_, ?_⟩
    · exact List.length_eq_zero_iff.mp (by omega)
    · rw [hqq]; have : p.length = 0 := by omega
      simp [this]
  · right
    refine ⟨hc, ?_⟩
    simp [sigma, hc] at hl hp hqq
    generalize hk : p.length = k at hl hp hqq
    have : k < 5 := by omega
    interval_cases k <;> simp_all

lemma mu_bound (x : ℝ) (h1 : -5/2 ≤ x) (h2 : x ≤ 5/2) :
    -1.41 ≤ (5 - 2*rr)*x ∧ (5 - 2*rr)*x ≤ 1.41 ∧ (-3/2 ≤ x → (5 - 2*rr)*x ≤ 0.85) := by
  obtain ⟨hr1, hr2⟩ := rr_bounds
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr1.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr2.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr2.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr1.le)],
    by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr1.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr2.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr2.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr1.le)], fun h3 => ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hr1.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr2.le), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hr2.le),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hr1.le)]

lemma Dv0 : D [] = 0 := by simp [D] <;> ring
lemma Dv1 : D [1] = -1 := by simp [D] <;> ring
lemma Dv2 : D [1,0] = rr - 2 := by simp [D] <;> ring
lemma Dv3 : D [1,0,1] = rr - 3 := by simp [D] <;> ring
lemma Dv4 : D [1,0,1,0] = 2 * rr - 4 := by simp [D] <;> ring

theorem inv (K : ℕ) : ∀ u s, w K = u ++ s → Inv u s := by
  obtain ⟨hr1, hr2⟩ := rr_bounds
  induction K with
  | zero =>
    intro u s h
    simp only [w] at h
    rcases List.append_eq_cons_iff.mp h.symm with ⟨rfl, rfl⟩ | ⟨a', rfl, h'⟩
    · refine ⟨by simp [D]; norm_num, by simp [D]; norm_num, ?_, ?_⟩
      · intro c s' e _; simp [D]; norm_num
      · intro s' e; simp at e
    · simp at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine ⟨by simp [D]; norm_num, by simp [D]; norm_num, ?_, ?_⟩
      · intro c s' e; simp at e
      · intro s' e; simp at e
  | succ K ih =>
    intro u s h
    simp only [w] at h
    rcases split_fm _ u s h with ⟨h1, h2⟩ | ⟨v1, c, v3, p, q, e1, e2, e3, e4, e5⟩
    · obtain ⟨a1, a2, -, -⟩ := ih (w K) [] (by simp)
      subst h1 h2
      unfold Inv
      rw [D_fm]
      obtain ⟨m1, m2, -⟩ := mu_bound _ a1 a2
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · intro c s' e; simp at e
      · intro s' e; simp at e
    · obtain ⟨a1, a2, a3, a4⟩ := ih v1 (c :: v3) e1
      subst e4 e5
      unfold Inv
      rw [D_append, D_fm]
      obtain ⟨m1, m2, m3⟩ := mu_bound _ a1 a2
      rcases sigma_split c p q e2 e3 with ⟨hc, rfl, rfl⟩ | ⟨hc, hh⟩
      · have : D ([] : List ℕ) = 0 := by simp [D]
        rw [this]
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · intro c s' e _; linarith
        · intro s' e; simp at e
      · have m3' := m3 (a3 c v3 rfl hc)
        generalize (5 - 2 * rr) * D v1 = y at m1 m2 m3' ⊢
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Dv0, Dv1, Dv2, Dv3, Dv4, List.cons_append] <;>
          refine ⟨by linarith, by linarith, ?_, ?_⟩ <;>
          first
          | (intro c s' e hc'; simp at e; exact absurd e.1.symm hc')
          | (intro _ _ _ _; linarith)
          | (intro s' e; simp at e; done)
          | (intro _ _; constructor <;> linarith)

lemma w_prefix (K : ℕ) : w K <+: w (K+1) := by
  induction K with
  | zero => exact ⟨[0,1,0,1], by simp [w, sigma]⟩
  | succ K ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨x.flatMap sigma, ?_⟩
    show (w K).flatMap sigma ++ x.flatMap sigma = (w (K+1)).flatMap sigma
    rw [← hx, List.flatMap_append]

lemma w_prefix_le {K M : ℕ} (h : K ≤ M) : w K <+: w M := by
  induction M, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ M _ ih => exact ih.trans (w_prefix M)

lemma len_pow (K : ℕ) : 2^K ≤ (w K).length - (w K).count 0 := by
  induction K with
  | zero => simp [w]
  | succ K ih =>
    obtain ⟨h1, h2⟩ := fm_counts (w K)
    have := List.count_le_length (a := 0) (l := w K)
    show 2^(K+1) ≤ ((w K).flatMap sigma).length - ((w K).flatMap sigma).count 0
    rw [pow_succ]; omega

lemma getD_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) {m : ℕ} (hm : m < l1.length) :
    l1.getD m 0 = l2.getD m 0 := by
  obtain ⟨x, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

lemma t_eq (K m : ℕ) (h : m < (w K).length) : t m = (w K).getD m 0 := by
  unfold t
  have hm : m < (w (Nat.log 2 m + 1)).length := by
    have := len_pow (Nat.log 2 m + 1)
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    omega
  rcases le_total K (Nat.log 2 m + 1) with hk | hk
  · exact (getD_prefix (w_prefix_le hk) h).symm
  · exact getD_prefix (w_prefix_le hk) hm

lemma count_eq (K : ℕ) : ∀ L, L ≤ (w K).length →
    Nat.count (fun m => t m = 0) L = ((w K).take L).count 0 := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hL
    have e : (w K).take (L+1) = (w K).take L ++ [(w K)[L]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [Nat.count_succ, ih (by omega), e, List.count_append,
      t_eq K L (by omega), List.getD_eq_getElem _ _ (by omega)]
    by_cases h0 : (w K)[L] = 0 <;> simp [h0]

lemma infinite_zeros : Set.Infinite {m | t m = 0} := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hc : ∀ L, Nat.count (fun m => t m = 0) L ≤ N + 1 := by
    intro L
    rw [Nat.count_eq_card_filter_range]
    calc ((Finset.range L).filter (fun m => t m = 0)).card ≤ (Finset.range (N+1)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          have := hN hx.2
          simp; omega
      _ = N + 1 := by simp
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * N + 7 := ⟨_, rfl⟩
  have h1 := len_pow K
  have h2 : K < 2 ^ K := Nat.lt_two_pow_self
  have h3 := count_eq K (w K).length le_rfl
  rw [List.take_length] at h3
  have h4 := hc (w K).length
  obtain ⟨a1, -⟩ := inv K (w K) [] (by simp)
  obtain ⟨hr1, hr2⟩ := rr_bounds
  have hcnt : ((w K).count 0 : ℝ) ≤ N + 1 := by exact_mod_cast (h3 ▸ h4)
  have hlen : ((3 * N + 8 : ℕ) : ℝ) ≤ (w K).length := by exact_mod_cast (by omega)
  push_cast at hlen
  unfold D at a1
  have : (0:ℝ) ≤ (w K).count 0 := by positivity
  nlinarith

end OeisA283967.Sol

open OeisA283967 OeisA283967.Sol in
theorem solution : type_of% @_root_.OeisA283967.a_approx := by
  intro n hn
  have hinf := infinite_zeros
  have hv : t (Nat.nth (fun m => t m = 0) (n-1)) = 0 := Nat.nth_mem_of_infinite hinf (n-1)
  have hc := Nat.count_nth_of_infinite hinf (n-1)
  have ha : a n = Nat.nth (fun m => t m = 0) (n-1) + 1 := rfl
  generalize Nat.nth (fun m => t m = 0) (n-1) = v at hv hc ha
  have hK : v < (w (v+1)).length := by
    have := OeisA283967.Sol.len_pow (v+1)
    have := @Nat.lt_two_pow_self (v+1)
    omega
  have hsplit : w (v+1) = (w (v+1)).take v ++ 0 :: (w (v+1)).drop (v+1) := by
    have h0 : (w (v+1))[v] = 0 := by
      rw [OeisA283967.Sol.t_eq (v+1) v hK, List.getD_eq_getElem _ _ hK] at hv; exact hv
    rw [← h0, ← List.drop_eq_getElem_cons hK, List.take_append_drop]
  obtain ⟨-, -, -, a4⟩ := OeisA283967.Sol.inv (v+1) _ _ hsplit
  obtain ⟨b1, b2⟩ := a4 _ rfl
  have hc' := OeisA283967.Sol.count_eq (v+1) v hK.le
  rw [hc] at hc'
  have hl : ((w (v+1)).take v).length = v := by simp; omega
  unfold OeisA283967.Sol.D at b1 b2
  rw [← hc', hl] at b1 b2
  rw [ha]
  have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [this] at b1 b2
  unfold OeisA283967.Sol.rr at b1 b2
  push_cast
  constructor <;> nlinarith
