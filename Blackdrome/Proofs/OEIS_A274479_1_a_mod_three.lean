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
import Blackdrome.Statements.OEIS_A274479_1

namespace A274479Sol
open OeisA274479 PowerSeries

theorem foldl_app {α : Type*} (g : List α → ℕ → α) (h : ℕ → α)
    (hg : ∀ n, g ((List.range n).map h) n = h n) (n : ℕ) :
    (List.range n).foldl (fun l k => l ++ [g l k]) [] = (List.range n).map h := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [hg]

theorem lsum (f : ℕ → ℤ) (k : ℕ) : ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

def cseq : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (k+2) => 2 * cseq (k+1) + 4 * cseq k

def useq (m : ℕ) : ℤ := if m < 2 then 0 else cseq (m - 2)

theorem uList_getD (N m : ℕ) (hm : m ≤ N) : (uList N).getD m 0 = useq m := by
  have hc : (List.range (N + 1)).foldl
    (fun l k => l ++ [if k = 0 then (1:ℤ) else if k = 1 then 2 else 2 * l.getD (k - 1) 0 + 4 * l.getD (k - 2) 0]) []
      = (List.range (N+1)).map cseq := by
    apply foldl_app
    intro n
    rcases n with _ | _ | n
    · simp [cseq]
    · simp [cseq]
    · simp [cseq, List.getD_eq_getElem?_getD]
  simp only [uList, hc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show m < N + 1 by omega), useq]
  split_ifs <;> simp [List.getElem?_range (show m - 2 < N + 1 by omega)] <;> intro <;> omega

def V : PowerSeries ℤ := PowerSeries.mk cseq
def U : PowerSeries ℤ := PowerSeries.mk useq

theorem U_eq : U = X ^ 2 * V := by
  ext n
  simp only [U, V, coeff_mk, coeff_X_pow_mul']
  unfold useq
  split_ifs <;> first | omega | simp

theorem V_rec : V * (1 - 2 * X - 4 * X ^ 2) = 1 := by
  have e : V * (1 - 2 * X - 4 * X ^ 2) = V - C (2:ℤ) * (V * X ^ 1) - C (4:ℤ) * (V * X ^ 2) := by
    simp only [map_ofNat]; ring
  rw [e]
  ext n
  simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', V, coeff_mk, coeff_one]
  rcases n with _ | _ | n
  · simp [cseq]
  · simp [cseq]
  · simp [cseq]

theorem Upow_eq (k : ℕ) : U ^ k = X ^ (2 * k) * V ^ k := by rw [U_eq, mul_pow, pow_mul]

theorem coeff_Upow_lt (k i : ℕ) (h : i < 2 * k) : coeff i (U ^ k) = 0 := by
  rw [Upow_eq, coeff_X_pow_mul']; simp; omega

theorem coeff_Upow_mod2 (k i : ℕ) :
    ((coeff i (U ^ k) : ℤ) : ZMod 2) = if i = 2 * k then 1 else 0 := by
  have hV : PowerSeries.map (Int.castRingHom (ZMod 2)) V = 1 := by
    ext n
    simp only [coeff_map, V, coeff_mk, coeff_one, eq_intCast]
    rcases n with _ | _ | n
    · simp [cseq]
    · simp [cseq]; decide
    · simp only [cseq]
      rw [show 2 * cseq (n + 1) + 4 * cseq n = 2 * (cseq (n+1) + 2 * cseq n) by ring]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]; simp
  have := congrArg (coeff i) (show PowerSeries.map (Int.castRingHom (ZMod 2)) (U ^ k) = X ^ (2 * k) by
    rw [map_pow, U_eq, map_mul, map_pow, map_X, hV, mul_one, ← pow_mul])
  rw [coeff_map, coeff_X_pow] at this
  simpa using this

noncomputable def G (M : ℕ) : PowerSeries ℤ := ∑ j ∈ Finset.range M, U ^ (j + 1)

theorem G_geom (M : ℕ) : G M * (1 - U) = U - U ^ (M + 1) := by
  induction M with
  | zero => simp [G]
  | succ M ih =>
    rw [G, Finset.sum_range_succ, add_mul, ← G, ih]; ring

theorem G_rec (M : ℕ) : G M * (1 - 2 * X - 5 * X ^ 2) = X ^ 2 - X ^ 2 * U ^ M := by
  have h1 : (1 - U) * (1 - 2 * X - 4 * X ^ 2) = 1 - 2 * X - 5 * X ^ 2 := by
    have := V_rec
    rw [U_eq]; linear_combination (-X ^ 2) * this
  have h2 := G_geom M
  have h3 : U * (1 - 2 * X - 4 * X ^ 2) = X ^ 2 := by
    rw [U_eq, mul_assoc, V_rec, mul_one]
  rw [← h1]
  linear_combination (1 - 2 * X - 4 * X ^ 2) * h2 + (1 - U ^ M) * h3

theorem G_coeff_rec (M i : ℕ) (hi : i + 2 ≤ 2 * M + 1) :
    coeff (i + 2) (G M) = 2 * coeff (i + 1) (G M) + 5 * coeff i (G M) + (if i = 0 then 1 else 0) := by
  have e : G M * (1 - 2 * X - 5 * X ^ 2) = G M - C (2:ℤ) * (G M * X ^ 1) - C (5:ℤ) * (G M * X ^ 2) := by
    simp only [map_ofNat]; ring
  have := congrArg (coeff (i + 2)) (G_rec M)
  rw [e] at this
  simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow_mul', coeff_X_pow] at this
  simp only [show i+2-1 = i+1 by omega, show i+2-2 = i by omega, show 1 ≤ i+2 by omega,
    show 2 ≤ i+2 by omega, if_true, coeff_Upow_lt M i (by omega)] at this
  by_cases h0 : i = 0
  · subst h0; simp at this ⊢; linarith
  · simp [h0] at this ⊢; linarith

theorem G_coeff_small (M i : ℕ) (hi : i < 2) : coeff i (G M) = 0 := by
  rw [G, map_sum]; apply Finset.sum_eq_zero; intro j _; exact coeff_Upow_lt _ _ (by omega)

theorem G_mod3 (M : ℕ) : ∀ i, i + 3 ≤ 2 * M + 1 →
    ((coeff (i + 2) (G M) : ℤ) : ZMod 3) = i + 1 ∧ ((coeff (i + 3) (G M) : ℤ) : ZMod 3) = i + 2 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  intro i
  induction i with
  | zero =>
    intro h
    have a2 : coeff 2 (G M) = 1 := by
      have := G_coeff_rec M 0 (by omega); simpa [G_coeff_small] using this
    have a3 : coeff 3 (G M) = 2 := by
      have := G_coeff_rec M 1 (by omega); simp [G_coeff_small, a2] at this; linarith
    simp only [zero_add, a2, a3]; constructor <;> simp
  | succ i ih =>
    intro h
    obtain ⟨b1, b2⟩ := ih (by omega)
    refine ⟨by push_cast; rw [b2]; ring, ?_⟩
    have a := G_coeff_rec M (i + 2) (by omega)
    simp only [show i + 2 + 2 = i + 1 + 3 by ring, show i + 2 + 1 = i + 3 by ring] at a
    rw [a, if_neg (by omega)]; push_cast
    rw [b1, b2]; linear_combination (2 * (i:ZMod 3) + 2) * h3

theorem sum_Upow_mod3 (m : ℕ) (hm : 2 ≤ m) :
    ((∑ j ∈ Finset.range (m / 2), coeff m (U ^ (j + 1)) : ℤ) : ZMod 3) = (m : ZMod 3) - 1 := by
  have hs : ∑ j ∈ Finset.range (m / 2), coeff m (U ^ (j + 1)) = coeff m (G m) := by
    rw [G, map_sum]
    apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    exact coeff_Upow_lt _ _ (by omega)
  rw [hs]
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  rw [(G_mod3 (i+2) i (by omega)).1]; push_cast; ring

theorem pair_mod2 : ∀ n (b : ℕ → ZMod 2),
    ∑ j ∈ Finset.range n, b j * b (n - 1 - j) = if n % 2 = 1 then b (n / 2) else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  rcases n with _ | _ | n
  · simp
  · simp [sq]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have := ih n (by omega) (fun i => b (i + 1))
    rw [Finset.sum_congr rfl (g := fun j => b (j + 1) * b (n - 1 - j + 1)) (by
      intro j hj; simp at hj; congr 2; omega), this]
    have e1 : n + 2 - 1 - (n + 1) = 0 := by omega
    have e2 : n + 2 - 1 - 0 = n + 1 := by omega
    rw [e1, e2]
    have e3 : (n + 2) % 2 = n % 2 := by omega
    have e4 : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [e3, e4]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [mul_comm (b (n+1)) (b 0)]
    split_ifs <;> linear_combination h2 (b 0 * b (n + 1))

theorem mulT_getD (d m : ℕ) (p q : List ℤ) (h : m < d) :
    (mulT d p q).getD m 0 = ∑ i ∈ Finset.range (m + 1), p.getD i 0 * q.getD (m - i) 0 := by
  simp only [mulT, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]
  rw [lsum]

def PL (N : ℕ) : ℕ → List ℤ
  | 0 => (List.range (N + 1)).map (fun j => if j = 0 then (1 : ℤ) else 0)
  | (k+1) => mulT (N + 1) (PL N k) (uList N)

theorem PL_getD (N k m : ℕ) (hm : m ≤ N) : (PL N k).getD m 0 = coeff m (U ^ k) := by
  induction k generalizing m with
  | zero =>
    simp [PL, List.getD_eq_getElem?_getD, List.getElem?_range (show m < N + 1 by omega), coeff_one]
  | succ k ih =>
    rw [PL, mulT_getD _ _ _ _ (by omega), pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (U ^ k) * coeff j U) m]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [ih i (by omega), uList_getD N (m - i) (by omega), U, coeff_mk]

theorem upow_eq (N K : ℕ) :
    (List.range K).foldl (fun l k => l ++ [if k = 0 then (List.range (N + 1)).map (fun j => if j = 0 then (1 : ℤ) else 0)
      else mulT (N + 1) (l.getD (k - 1) []) (uList N)]) [] = (List.range K).map (PL N) := by
  apply foldl_app
  intro n
  rcases n with _ | n
  · simp [PL]
  · simp [PL, List.getD_eq_getElem?_getD]

theorem step_val (N m : ℕ) (up : List (List ℤ)) (l : List ℤ)
    (hup : ∀ k, 1 ≤ k → k ≤ N / 2 + 1 → (up.getD k []).getD m 0 = coeff m (U ^ k))
    (hm3 : 3 ≤ m) (hmN : m ≤ N) (hl1 : l.getD 1 0 = 1)
    (hl : ∀ i, 2 ≤ i → i + 2 ≤ m → ((l.getD i 0 : ℤ) : ZMod 3) = 1) :
    (((((List.range (m / 2)).map fun j => l.getD (j + 1) 0 * (up.getD (j + 1) []).getD m 0).sum -
      ((List.range (m - 3)).map fun j => l.getD (j + 2) 0 * l.getD (m - (j + 2)) 0).sum) / 2 : ℤ)
      : ZMod 3) = 1 := by
  rw [lsum, lsum]
  set b : ℕ → ℤ := fun i => l.getD i 0 with hb
  have hr : ∑ j ∈ Finset.range (m / 2), l.getD (j + 1) 0 * (up.getD (j + 1) []).getD m 0
      = ∑ j ∈ Finset.range (m / 2), b (j + 1) * coeff m (U ^ (j + 1)) := by
    apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_range] at hj
    rw [hup (j+1) (by omega) (by omega)]
  rw [hr]
  set r := ∑ j ∈ Finset.range (m / 2), b (j + 1) * coeff m (U ^ (j + 1)) with hrdef
  set rest := ∑ j ∈ Finset.range (m - 3), b (j + 2) * b (m - (j + 2)) with hrest

  have r3 : (r : ZMod 3) = (m : ZMod 3) - 1 := by
    rw [← sum_Upow_mod3 m (by omega), hrdef]; push_cast
    apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_range] at hj
    rw [show ((b (j+1) : ℤ) : ZMod 3) = 1 by
      rcases Nat.lt_or_ge j 1 with h | h
      · rw [show j = 0 by omega]; simp only [hb, zero_add, hl1, Int.cast_one]
      · exact hl (j+1) (by omega) (by omega)]
    ring
  have rest3 : (rest : ZMod 3) = (m : ZMod 3) - 3 := by
    rw [hrest]; push_cast
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 3)) (by
      intro j hj; simp only [Finset.mem_range] at hj
      rw [hl (j+2) (by omega) (by omega), hl (m - (j+2)) (by omega) (by omega), mul_one])]
    simp [Nat.cast_sub (show 3 ≤ m by omega)]

  have r2 : (r : ZMod 2) = if m % 2 = 0 then (b (m / 2) : ZMod 2) else 0 := by
    rw [hrdef]; push_cast
    simp only [coeff_Upow_mod2, mul_ite, mul_one, mul_zero]
    split_ifs with hpar
    · rw [Finset.sum_eq_single (m / 2 - 1)]
      · rw [if_pos (by omega), show m / 2 - 1 + 1 = m / 2 by omega]
      · intro j _ hj; rw [if_neg (by omega)]
      · intro h; simp at h; omega
    · apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
  have rest2 : (rest : ZMod 2) = if m % 2 = 0 then (b (m / 2) : ZMod 2) else 0 := by
    rw [hrest]; push_cast
    have := pair_mod2 (m - 3) (fun i => ((b (i + 2) : ℤ) : ZMod 2))
    rw [Finset.sum_congr rfl (g := fun j => ((b (j + 2) : ℤ) : ZMod 2) * ((b (m - 3 - 1 - j + 2) : ℤ) : ZMod 2)) (by
      intro j hj; simp only [Finset.mem_range] at hj; congr 3; omega), this]
    by_cases hpar : m % 2 = 0
    · rw [if_pos (by omega), if_pos hpar, show (m - 3) / 2 + 2 = m / 2 by omega]
    · rw [if_neg (by omega), if_neg hpar]
  have hev : (2 : ℤ) ∣ r - rest := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (r - rest) 2).mp; push_cast; rw [r2, rest2]; ring
  obtain ⟨q, hq⟩ := hev
  rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h3 : ((r - rest : ℤ) : ZMod 3) = 2 := by push_cast; rw [r3, rest3]; ring
  rw [hq] at h3; push_cast at h3
  have h33 : (3 : ZMod 3) = 0 := rfl
  linear_combination 2 * h3 + (1 - (q : ZMod 3)) * h33

def stepF (up : List (List ℤ)) (a : List ℤ) (m : ℕ) : List ℤ :=
  if m < 3 then a else
      let rest := ((List.range (m - 3)).map fun j => a.getD (j + 2) 0 * a.getD (m - (j + 2)) 0).sum
      let r := ((List.range (m / 2)).map fun j => a.getD (j + 1) 0 * (up.getD (j + 1) []).getD m 0).sum
      a.set (m - 1) ((r - rest) / 2)

theorem step_inv (N m : ℕ) (up : List (List ℤ))
    (hup : ∀ k m, 1 ≤ k → k ≤ N / 2 + 1 → m ≤ N → (up.getD k []).getD m 0 = coeff m (U ^ k))
    (hmN : m ≤ N) (l : List ℤ) (h1 : l.length = N + 1) (h2 : l.getD 1 0 = 1)
    (h3 : ∀ i, 2 ≤ i → i + 2 ≤ m → ((l.getD i 0 : ℤ) : ZMod 3) = 1) :
    (stepF up l m).length = N + 1 ∧ (stepF up l m).getD 1 0 = 1 ∧
      ∀ i, 2 ≤ i → i + 2 ≤ m + 1 → (((stepF up l m).getD i 0 : ℤ) : ZMod 3) = 1 := by
  unfold stepF
  split_ifs with hm
  · exact ⟨h1, h2, fun i hi hi' => by omega⟩
  · have gs : ∀ i v, (l.set (m-1) v).getD i 0 = if i = m-1 then v else l.getD i 0 := by
      intro i v
      by_cases hi : i = m - 1
      · subst hi; simp [List.getD_eq_getElem?_getD, h1, show m - 1 < N + 1 by omega]
      · simp [List.getD_eq_getElem?_getD, hi, Ne.symm hi]
    refine ⟨by simp [h1], ?_, ?_⟩
    · rw [gs, if_neg (by omega), h2]
    · intro i hi hi'
      rw [gs]
      split_ifs with he
      · exact step_val N m up l (fun k hk hk' => hup k m hk hk' hmN) (by omega) hmN h2 h3
      · exact h3 i hi (by omega)

theorem fold_inv (N : ℕ) (hN : 1 ≤ N) (up : List (List ℤ))
    (hup : ∀ k m, 1 ≤ k → k ≤ N / 2 + 1 → m ≤ N → (up.getD k []).getD m 0 = coeff m (U ^ k))
    (t : ℕ) (ht : t ≤ N + 1) :
    ((List.range t).foldl (stepF up) ((List.range (N + 1)).map fun j => if j = 1 then (1 : ℤ) else 0)).length = N + 1 ∧
    ((List.range t).foldl (stepF up) ((List.range (N + 1)).map fun j => if j = 1 then (1 : ℤ) else 0)).getD 1 0 = 1 ∧
    ∀ i, 2 ≤ i → i + 2 ≤ t → ((((List.range t).foldl (stepF up)
      ((List.range (N + 1)).map fun j => if j = 1 then (1 : ℤ) else 0)).getD i 0 : ℤ) : ZMod 3) = 1 := by
  induction t with
  | zero =>
    refine ⟨by simp, ?_, fun i hi hi' => by omega⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_range (show 1 < N + 1 by omega)]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ (n := t), List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact step_inv N t up hup (by omega) _ h1 h2 h3

end A274479Sol

open A274479Sol OeisA274479 in
theorem solution : type_of% @_root_.OeisA274479.a_mod_three := by
  intro n hn
  have hup : ∀ k m, 1 ≤ k → k ≤ (n + 1) / 2 + 1 → m ≤ n + 1 →
      (((List.range ((n + 1) / 2 + 2)).foldl (fun l k => l ++ [if k = 0 then (List.range (n + 1 + 1)).map (fun j => if j = 0 then (1 : ℤ) else 0)
      else mulT (n + 1 + 1) (l.getD (k - 1) []) (uList (n + 1))]) []).getD k []).getD m 0 = PowerSeries.coeff m (U ^ k) := by
    intro k m hk hk' hm
    rw [upow_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show k < (n + 1) / 2 + 2 by omega),
      Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD]
    exact PL_getD _ _ _ hm
  have key := fold_inv (n + 1) (by omega) _ hup (n + 2) le_rfl
  have hx : (((a n : ℤ)) : ZMod 3) = 1 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have := key.2.1
      rw [show n = 1 by omega]
      have e : a 1 = 1 := a_1
      rw [e]; simp
    · exact key.2.2 n h le_rfl
  have := (ZMod.intCast_eq_intCast_iff' (a n) 1 3).mp (by simpa using hx)
  simpa using this
