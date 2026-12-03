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
import Blackdrome.Statements.OEIS_A396806_1

open Finset OeisA396806

namespace Bdr

def E : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, k => ∑ i : Fin (m+1), m.choose i.val *
      (∑ j ∈ range k, (i.val+1) * E i.val (j+6)) * E (m - i.val) k
termination_by m => m
decreasing_by
  all_goals omega

def S (i k : ℕ) : ℕ := ∑ j ∈ range k, (i+1) * E i (j+6)

def c (n k : ℕ) : ℕ := n * E (n-1) k

lemma E_zero (k : ℕ) : E 0 k = 1 := by rw [E]

lemma E_succ (m k : ℕ) : E (m+1) k = ∑ i ∈ range (m+1), m.choose i * S i k * E (m-i) k := by
  rw [E, ← Fin.sum_univ_eq_sum_range (fun i => m.choose i * S i k * E (m-i) k)]
  rfl

lemma sum_Icc_shift (f : ℕ → ℕ) (k : ℕ) : ∑ j ∈ Icc 1 k, f j = ∑ j ∈ range k, f (j+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma c_rec (t k : ℕ) :
    ∑ s ∈ Ico 1 (t+2), s * (t+2).choose s * c (t+2-s) k * (∑ j ∈ Icc 1 k, c s (j+5))
      = c (t+2) k * (t+1) := by
  have h1 : c (t+2) k = (t+2) * E (t+1) k := rfl
  rw [h1, E_succ, sum_Ico_eq_sum_range, show t+2-1 = t+1 by omega, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hS : ∑ j ∈ Icc 1 k, c (1+i) (j+5) = S i k := by
    rw [sum_Icc_shift]
    unfold S c
    refine sum_congr rfl fun j _ => ?_
    rw [show 1+i-1 = i by omega, show 1+i = i+1 by omega]
  have h2 : c (t+2-(1+i)) k = (t+1-i) * E (t-i) k := by
    unfold c
    rw [show t+2-(1+i) = t+1-i by omega, show t+1-i-1 = t-i by omega]
  rw [hS, h2]
  have A := Nat.add_one_mul_choose_eq (t+1) i
  have B := Nat.choose_mul_succ_eq t i
  rw [show 1+i = i+1 by omega]
  have key : (i+1) * (t+2).choose (i+1) * (t+1-i) = (t+2) * t.choose i * (t+1) := by
    rw [mul_comm (i+1), show t+2 = t+1+1 by omega, ← A, mul_assoc, ← B]
    ring
  calc (i+1) * (t+2).choose (i+1) * ((t+1-i) * E (t-i) k) * S i k
      = ((i+1) * (t+2).choose (i+1) * (t+1-i)) * E (t-i) k * S i k := by ring
    _ = _ := by rw [key]; ring

lemma tab_correct (K t : ℕ) :
    let T := (List.range t).foldl (fun (T : List (List ℕ)) (i : ℕ) =>
      T ++ [(List.range (K + 1)).map (fun k =>
        (∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * ((T[i + 2 - s]!).getD k 0) *
          (∑ j ∈ Finset.Icc 1 k, (T[s]!).getD (j + ell - 1) 0)) / (i + 1))]) [[], List.replicate (K + 1) 1]
    T.length = t+2 ∧ ∀ s k, 1 ≤ s → s ≤ t+1 → k + 5*(s-1) ≤ K → (T[s]!).getD k 0 = c s k := by
  induction t with
  | zero =>
    refine ⟨rfl, fun s k h1 h2 h3 => ?_⟩
    obtain rfl : s = 1 := by omega
    have hk : k < K+1 := by omega
    simp [c, E_zero, List.getD_eq_getElem?_getD, hk]
  | succ t ih =>
    intro T
    simp only [T]
    rw [List.range_succ (n := t)]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only at ih
    generalize (List.range t).foldl _ [[], List.replicate (K + 1) 1] = L at ih ⊢
    obtain ⟨hl, hc⟩ := ih
    refine ⟨by simp [hl], fun s k h1 h2 h3 => ?_⟩
    by_cases hs : s ≤ t+1
    · have hlt : s < L.length := by omega
      have := hc s k h1 hs h3
      simp only [List.getElem!_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_left hlt]
      exact this
    · obtain rfl : s = t+2 := by omega
      have hk : k < K+1 := by omega
      have hsum : (∑ s ∈ Finset.Ico 1 (t + 2), s * (t + 2).choose s * ((L[t + 2 - s]!).getD k 0) *
          (∑ j ∈ Finset.Icc 1 k, (L[s]!).getD (j + ell - 1) 0)) = c (t+2) k * (t+1) := by
        rw [← c_rec]
        refine sum_congr rfl fun s hs => ?_
        rw [mem_Ico] at hs
        rw [hc (t+2-s) k (by omega) (by omega) (by omega)]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        rw [mem_Icc] at hj
        rw [show j + ell - 1 = j+5 by unfold ell; omega]
        exact hc s (j+5) hs.1 (by omega) (by omega)
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      simp only [Option.map_some, Option.getD_some]
      rw [hsum, Nat.mul_div_cancel _ (by omega)]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = c n 1 := by
  unfold a tab
  exact (tab_correct _ (n-1)).2 n 1 hn (by omega) (by unfold ell; omega)

section Conv
variable {R : Type*} [CommRing R]

def cv (f g : ℕ → R) (n : ℕ) : R := ∑ r ∈ range (n+1), (n.choose r : R) * f r * g (n-r)

def sh (f : ℕ → R) (n : ℕ) : R := f (n+1)

lemma cv_zero (f g : ℕ → R) : cv f g 0 = f 0 * g 0 := by simp [cv]

lemma cv_comm (f g : ℕ → R) : cv f g = cv g f := by
  funext n
  unfold cv
  rw [← sum_range_reflect]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [show n+1-1-r = n-r by omega, Nat.choose_symm (by omega), show n-(n-r) = r by omega]
  ring

lemma cv_add_left (f g h : ℕ → R) : cv (f+g) h = cv f h + cv g h := by
  funext n
  simp only [cv, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring

lemma cv_add_right (f g h : ℕ → R) : cv f (g+h) = cv f g + cv f h := by
  rw [cv_comm, cv_add_left, cv_comm g, cv_comm h]

lemma sh_cv (f g : ℕ → R) : sh (cv f g) = cv (sh f) g + cv f (sh g) := by
  funext n
  simp only [sh, cv, Pi.add_apply]
  have := sum_choose_succ_mul (fun i j => f i * g j) n
  simp only [← mul_assoc] at this
  rw [this, add_comm]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [show n+1-r = n-r+1 by omega]

lemma cv_assoc (f g h : ℕ → R) : cv (cv f g) h = cv f (cv g h) := by
  funext n
  induction n generalizing f g h with
  | zero => simp [cv_zero, mul_assoc]
  | succ n ih =>
    change sh (cv (cv f g) h) n = sh (cv f (cv g h)) n
    simp only [sh_cv, cv_add_left, cv_add_right, Pi.add_apply]
    rw [ih, ih, ih]
    ring

lemma cv_left_comm (f g h : ℕ → R) : cv f (cv g h) = cv g (cv f h) := by
  rw [← cv_assoc, cv_comm f, cv_assoc]

lemma cv_const (f g : ℕ → R) (h : ∀ n, f (n+1) = 0) (n : ℕ) : cv f g n = f 0 * g n := by
  unfold cv
  rw [sum_range_succ']
  simp [h]

lemma cv_zero_left (g : ℕ → R) (n : ℕ) : cv (0 : ℕ → R) g n = 0 := by simp [cv]

end Conv

lemma sum_range_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p n : ℕ) :
    ∑ i ∈ range (p*n), f i = ∑ r ∈ range n, ∑ b ∈ range p, f (p*r+b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]

lemma lucas (p q r x y : ℕ) [Fact p.Prime] (hx : x < p) (hy : y < p) :
    ((p*q+x).choose (p*r+y) : ZMod p) = (x.choose y : ZMod p) * (q.choose r : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*q+x) (k := p*r+y)
  have hp : 0 < p := by omega
  rw [← ZMod.natCast_eq_natCast_iff] at h
  rw [h, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
  simp

lemma block (p q x k : ℕ) [Fact p.Prime] (hx : x < p) :
    (E (p*q+x+1) k : ZMod p) = ∑ b ∈ range p, (x.choose b : ZMod p) *
      cv (fun r => (S (p*r+b) k : ZMod p)) (fun r => (E (p*r+(x-b)) k : ZMod p)) q := by
  have hext : E (p*q+x+1) k
      = ∑ i ∈ range (p*(q+1)), (p*q+x).choose i * S i k * E (p*q+x-i) k := by
    rw [E_succ]
    apply sum_subset
    · intro i hi
      rw [mem_range] at hi ⊢
      rw [Nat.mul_succ]; omega
    · intro i _ hi
      rw [mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hext, sum_range_blocks, sum_comm]
  push_cast
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  unfold cv
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [lucas p q r x b hx hb]
  by_cases hbx : b ≤ x
  · have : p*q+x-(p*r+b) = p*(q-r)+(x-b) := by
      have : p*r ≤ p*q := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_sub]; omega
    rw [this]; ring
  · rw [Nat.choose_eq_zero_of_lt (show x < b by omega)]; simp

lemma S_dvd (p i k : ℕ) (h : p ∣ i+1) : (S i k : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact dvd_sum fun j _ => Dvd.dvd.mul_right h _

lemma S_zero (k : ℕ) : S 0 k = k := by simp [S, E_zero]

lemma S_one (i : ℕ) : S i 1 = c (i+1) 6 := by simp [S, c]

lemma two (m : ℕ) : (E m 1 : ZMod 2) = 1 := by
  have h62 : ((6 : ℕ) : ZMod 2) = 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have main : ∀ k,
      let α : ℕ → ZMod 2 := fun r => (S (2*r) k : ZMod 2)
      let u : ℕ → ZMod 2 := fun r => (E (2*r) k : ZMod 2)
      let v : ℕ → ZMod 2 := fun r => (E (2*r+1) k : ZMod 2)
      v = cv α u ∧ ∀ q, u q = ((k : ZMod 2)^2)^q := by
    intro k α u v
    have hb : (fun r => (S (2*r+1) k : ZMod 2)) = 0 := by
      funext r; exact S_dvd 2 _ k ⟨r+1, by ring⟩
    have hv : v = cv α u := by
      funext q
      have := block 2 q 0 k (by omega)
      simpa [sum_range_succ, α, u, v] using this
    have hu : ∀ q, u (q+1) = cv α v q := by
      intro q
      have := block 2 q 1 k (by omega)
      rw [show 2*q+1+1 = 2*(q+1) by ring] at this
      simpa [sum_range_succ, α, u, v, hb, cv_zero_left] using this
    refine ⟨hv, fun q => ?_⟩
    have hsq : ∀ n, cv α α (n+1) = 0 := by
      intro n
      change sh (cv α α) n = 0
      rw [sh_cv, cv_comm (sh α), Pi.add_apply, CharTwo.add_self_eq_zero]
    induction q with
    | zero => simp [u, E_zero]
    | succ q ih =>
      rw [hu, hv, ← cv_assoc, cv_const _ _ hsq, ih, cv_zero, pow_succ']
      simp [α, S_zero]
      ring
  obtain ⟨hv, hu⟩ := main 1
  have hu1 : ∀ q, (E (2*q) 1 : ZMod 2) = 1 := fun q => by simpa using hu q
  have hα : ∀ r, (S (2*(r+1)) 1 : ZMod 2) = 0 := by
    intro r
    have h6 := (main 6).2 (r+1)
    rw [h62] at h6
    simp at h6
    rw [S_one]; simp [c, h6]
  have hv1 : ∀ q, (E (2*q+1) 1 : ZMod 2) = 1 := by
    intro q
    have := congrFun hv q
    rw [this, cv_const _ _ hα]
    simp [S_zero, hu1]
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
  · exact hu1 q
  · exact hv1 q

lemma three (m : ℕ) (hm : m % 3 ≠ 2) : (E m 1 : ZMod 3) = 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h63 : ((6 : ℕ) : ZMod 3) = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have main : ∀ k,
      let α : ℕ → ZMod 3 := fun r => (S (3*r) k : ZMod 3)
      let u : ℕ → ZMod 3 := fun r => (E (3*r) k : ZMod 3)
      let v : ℕ → ZMod 3 := fun r => (E (3*r+1) k : ZMod 3)
      v = cv α u ∧ ∀ q, u q = ((k : ZMod 3)^3)^q := by
    intro k α u v
    let β : ℕ → ZMod 3 := fun r => (S (3*r+1) k : ZMod 3)
    let w : ℕ → ZMod 3 := fun r => (E (3*r+2) k : ZMod 3)
    have hg : (fun r => (S (3*r+2) k : ZMod 3)) = 0 := by
      funext r; exact S_dvd 3 _ k ⟨r+1, by ring⟩
    have hv : v = cv α u := by
      funext q
      have := block 3 q 0 k (by omega)
      simpa [sum_range_succ, α, u, v] using this
    have hw : w = cv α v + cv β u := by
      funext q
      have := block 3 q 1 k (by omega)
      simpa [sum_range_succ, α, β, u, v, w] using this
    have hu : ∀ q, u (q+1) = cv α w q + 2 * cv β v q := by
      intro q
      have := block 3 q 2 k (by omega)
      rw [show 3*q+2+1 = 3*(q+1) by ring] at this
      simpa [sum_range_succ, Nat.choose, α, β, u, v, w, hg, cv_zero_left] using this
    refine ⟨hv, fun q => ?_⟩
    have hcube : ∀ n, cv α (cv α α) (n+1) = 0 := by
      intro n
      change sh (cv α (cv α α)) n = 0
      have e1 : cv α (sh (cv α α)) = cv (sh α) (cv α α) + cv (sh α) (cv α α) := by
        rw [sh_cv, cv_add_right, cv_comm (sh α) α]
        have : cv α (cv α (sh α)) = cv (sh α) (cv α α) := by
          rw [← cv_assoc, cv_comm]
        rw [this]
      rw [sh_cv, e1]
      simp only [Pi.add_apply]
      linear_combination (cv (sh α) (cv α α) n) * h3
    induction q with
    | zero => simp [u, E_zero]
    | succ q ih =>
      have step : u (q+1) = cv (cv α (cv α α)) u q := by
        rw [hu, hw, hv, cv_assoc, cv_assoc, cv_add_right, cv_left_comm β α]
        simp only [Pi.add_apply]
        linear_combination (cv α (cv β u) q) * h3
      rw [step, cv_const _ _ hcube, ih, cv_zero, cv_zero, pow_succ']
      simp [α, S_zero]
      ring
  obtain ⟨hv, hu⟩ := main 1
  have hu1 : ∀ q, (E (3*q) 1 : ZMod 3) = 1 := fun q => by simpa using hu q
  have hα : ∀ r, (S (3*(r+1)) 1 : ZMod 3) = 0 := by
    intro r
    have h6 := (main 6).2 (r+1)
    rw [h63] at h6
    simp at h6
    rw [S_one]; simp [c, h6]
  have hv1 : ∀ q, (E (3*q+1) 1 : ZMod 3) = 1 := by
    intro q
    have := congrFun hv q
    rw [this, cv_const _ _ hα]
    simp [S_zero, hu1]
  rcases (show m = 3*(m/3) ∨ m = 3*(m/3)+1 by omega) with h | h
  · rw [h]; exact hu1 _
  · rw [h]; exact hv1 _

end Bdr

theorem solution : type_of% @_root_.OeisA396806.mod_six := by
  intro n hn
  rw [Bdr.a_eq n hn]
  have h2 : Bdr.c n 1 ≡ n [MOD 2] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [Bdr.c, Bdr.two]
  have h3 : Bdr.c n 1 ≡ n [MOD 3] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    by_cases h : n % 3 = 0
    · have : (n : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; omega
      simp [Bdr.c, this]
    · simp [Bdr.c, Bdr.three (n-1) (by omega)]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).1 ⟨h2, h3⟩
