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
import Blackdrome.Statements.OEIS_A380060_1

namespace OeisA380060Sol
open OeisA380060

def dl (i : ℕ) : ℚ := if i = 0 then 1 else 0

def U (l : List ℚ) : Prop := ∀ i, padicNorm 2 (l.getD i 0 - dl i) ≤ 1 / 2

lemma nadd {a b t : ℚ} (ha : padicNorm 2 a ≤ t) (hb : padicNorm 2 b ≤ t) :
    padicNorm 2 (a + b) ≤ t :=
  padicNorm.nonarchimedean.trans (max_le ha hb)

lemma nsub {a b t : ℚ} (ha : padicNorm 2 a ≤ t) (hb : padicNorm 2 b ≤ t) :
    padicNorm 2 (a - b) ≤ t :=
  padicNorm.sub.trans (max_le ha hb)

lemma nmul {a b s t : ℚ} (ha : padicNorm 2 a ≤ s) (hb : padicNorm 2 b ≤ t) (hs : 0 ≤ s) :
    padicNorm 2 (a * b) ≤ s * t := by
  rw [padicNorm.mul]
  exact mul_le_mul ha hb (padicNorm.nonneg _) hs

lemma ntwo : padicNorm 2 (2 : ℚ) = 1 / 2 := by
  have := @padicNorm.padicNorm_p_of_prime 2 ⟨Nat.prime_two⟩
  simpa using this

lemma ndl (i : ℕ) : padicNorm 2 (dl i) ≤ 1 := by
  unfold dl; split_ifs <;> simp

lemma U_le {l : List ℚ} (h : U l) (i : ℕ) : padicNorm 2 (l.getD i 0) ≤ 1 := by
  have : l.getD i 0 = (l.getD i 0 - dl i) + dl i := by ring
  rw [this]
  exact nadd ((h i).trans (by norm_num)) (ndl i)

lemma sum_dl (i : ℕ) : ∑ j ∈ Finset.range (i + 1), dl j * dl (i - j) = dl i := by
  rw [Finset.sum_eq_single 0]
  · simp [dl]
  · intro b _ hb; simp [dl, hb]
  · intro h; simp at h

lemma key_sum (i : ℕ) (a b c d : ℕ → ℚ)
    (hac : ∀ j, padicNorm 2 (a j - c j) ≤ 1 / 2) (hb : ∀ j, padicNorm 2 (b j) ≤ 1)
    (hbd : ∀ j, padicNorm 2 (b j - d j) ≤ 1 / 2) (hc : ∀ j, padicNorm 2 (c j) ≤ 1) :
    padicNorm 2 (∑ j ∈ Finset.range (i + 1), a j * b (i - j)
      - ∑ j ∈ Finset.range (i + 1), c j * d (i - j)) ≤ 1 / 2 := by
  rw [← Finset.sum_sub_distrib]
  apply padicNorm.sum_le' _ (by norm_num)
  intro j _
  have : a j * b (i - j) - c j * d (i - j) = (a j - c j) * b (i - j) + c j * (b (i - j) - d (i - j)) := by ring
  rw [this]
  apply nadd
  · simpa using nmul (hac j) (hb (i - j)) (by norm_num)
  · simpa using nmul (hc j) (hbd (i - j)) (by norm_num)

lemma mulL_getD (L : ℕ) (p q : List ℚ) (i : ℕ) :
    (mulL L p q).getD i 0 =
      if i < L then ∑ j ∈ Finset.range (i + 1), p.getD j 0 * q.getD (i - j) 0 else 0 := by
  unfold mulL
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < L <;> simp [h]

lemma U_mulL {L : ℕ} (hL : 0 < L) {q p : List ℚ} (hq : U q) (hp : U p) : U (mulL L q p) := by
  intro i
  rw [mulL_getD]
  split_ifs with h
  · rw [← sum_dl i]
    exact key_sum i (fun j => q.getD j 0) (fun j => p.getD j 0) dl dl hq (U_le hp) hp ndl
  · have : i ≠ 0 := by omega
    simp [dl, this]

lemma U_powL {L : ℕ} (hL : 0 < L) {p : List ℚ} (hp : U p) (n : ℕ) : U (powL L p n) := by
  induction n with
  | zero =>
    intro i
    unfold powL
    rcases i with _ | i
    · simp [dl]
    · simp [dl]
  | succ n ih =>
    have : powL L p (n + 1) = mulL L (powL L p n) p := by
      unfold powL
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [this]
    exact U_mulL hL ih hp

lemma getD_app (l : List ℚ) (v : ℚ) (j : ℕ) :
    (l ++ [v]).getD j 0 = if j < l.length then l.getD j 0 else if j = l.length then v else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · simp [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    have : j - l.length ≠ 0 := by omega
    simp [this]

def invStep (p : List ℚ) (q : List ℚ) (i : ℕ) : List ℚ :=
  q ++ [-(∑ k ∈ Finset.range (i + 1), p.getD (k + 1) 0 * q.getD (i - k) 0) / p.getD 0 0]

def G (p : List ℚ) (t : ℕ) : List ℚ := (List.range t).foldl (invStep p) [1 / p.getD 0 0]

lemma invL_eq (L : ℕ) (p : List ℚ) : invL L p = G p (L - 1) := rfl

lemma G_succ (p : List ℚ) (t : ℕ) : G p (t + 1) = invStep p (G p t) t := by
  unfold G
  rw [List.range_succ, List.foldl_append]
  rfl

lemma G_inv (p : List ℚ) (h0 : p.getD 0 0 = 1) (t : ℕ) :
    (G p t).length = t + 1 ∧ (G p t).getD 0 0 = 1 ∧
    ∀ i, i + 1 ≤ t → (G p t).getD (i + 1) 0 =
      -(∑ k ∈ Finset.range (i + 1), p.getD (k + 1) 0 * (G p t).getD (i - k) 0) := by
  induction t with
  | zero =>
    simp only [G, List.range_zero, List.foldl_nil, h0]
    refine ⟨rfl, by simp, fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨hlen, h0', hrec⟩ := ih
    rw [G_succ]
    unfold invStep
    rw [h0, div_one]
    have hold : ∀ j, j < t + 1 → (G p t ++
        [-(∑ k ∈ Finset.range (t + 1), p.getD (k + 1) 0 * (G p t).getD (t - k) 0)]).getD j 0
        = (G p t).getD j 0 := by
      intro j hj
      rw [getD_app, if_pos (by omega)]
    refine ⟨by simp [hlen], by rw [hold 0 (by omega), h0'], ?_⟩
    intro i hi
    have hs : ∀ k ∈ Finset.range (i + 1), p.getD (k + 1) 0 * (G p t ++
        [-(∑ k ∈ Finset.range (t + 1), p.getD (k + 1) 0 * (G p t).getD (t - k) 0)]).getD (i - k) 0
        = p.getD (k + 1) 0 * (G p t).getD (i - k) 0 := by
      intro k hk
      rw [hold _ (by omega)]
    rw [Finset.sum_congr rfl hs]
    rcases Nat.lt_or_ge (i + 1) (t + 1) with h | h
    · rw [hold _ h, hrec i (by omega)]
    · have hit : i = t := by omega
      subst hit
      rw [getD_app, if_neg (by omega), if_pos (by omega)]

lemma G_norm (p : List ℚ) (h0 : p.getD 0 0 = 1) (hp : ∀ j, padicNorm 2 (p.getD j 0) ≤ 1)
    (t : ℕ) : ∀ i, padicNorm 2 ((G p t).getD i 0) ≤ 1 := by
  obtain ⟨hlen, h0', hrec⟩ := G_inv p h0 t
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [h0']; simp
    · by_cases hi : i + 1 ≤ t
      · rw [hrec i hi, padicNorm.neg]
        apply padicNorm.sum_le' _ (by norm_num)
        intro k _
        simpa using nmul (hp (k + 1)) (ih (i - k) (by omega)) (by norm_num)
      · rw [List.getD_eq_default _ _ (by omega)]; simp

lemma G_mul (p : List ℚ) (h0 : p.getD 0 0 = 1) (t : ℕ) (i : ℕ) (hi : i ≤ t) :
    ∑ j ∈ Finset.range (i + 1), p.getD j 0 * (G p t).getD (i - j) 0 = dl i := by
  obtain ⟨hlen, h0', hrec⟩ := G_inv p h0 t
  rcases i with _ | i
  · rw [Finset.sum_range_one, Nat.sub_self, h0, h0']; simp [dl]
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right]
    rw [Nat.sub_zero, h0, one_mul, hrec i hi, add_neg_cancel]
    simp [dl]

lemma U_B {L : ℕ} (hL : 0 < L) (N D : List ℚ) (h0 : D.getD 0 0 = 1)
    (hD : ∀ j, padicNorm 2 (D.getD j 0) ≤ 1)
    (hND : ∀ j, padicNorm 2 (N.getD j 0 - D.getD j 0) ≤ 1 / 2) :
    U (mulL L N (invL L D)) := by
  intro i
  rw [mulL_getD]
  split_ifs with h
  · rw [invL_eq, ← G_mul D h0 (L - 1) i (by omega)]
    refine key_sum i (fun j => N.getD j 0) (fun j => (G D (L - 1)).getD j 0) (fun j => D.getD j 0)
      (fun j => (G D (L - 1)).getD j 0) hND (G_norm D h0 hD _) (fun j => by simp) hD
  · have : i ≠ 0 := by omega
    simp [dl, this]

lemma map_getD (L : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    ((List.range L).map f).getD j 0 = if j < L then f j else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < L <;> simp [h]

lemma sq_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (if n * n ≤ m then 2 * dl (m - n * n) else 0) =
      if IsSquare m then (2 : ℚ) else 0 := by
  rw [Finset.sum_congr rfl (g := fun n => if n * n = m then (2 : ℚ) else 0)]
  · by_cases hsq : IsSquare m
    · obtain ⟨r, hr⟩ := hsq
      rw [if_pos ⟨r, hr⟩, Finset.sum_eq_single r]
      · simp [hr]
      · intro b _ hbr
        rw [if_neg]
        intro hbb
        exact hbr (Nat.mul_self_inj.mp (hbb.trans hr))
      · intro h
        exfalso; apply h
        rw [Finset.mem_Icc]
        constructor
        · rcases r with _ | r
          · simp at hr; omega
          · omega
        · rw [hr]; exact Nat.le_mul_self r
    · rw [if_neg hsq]
      apply Finset.sum_eq_zero
      intro n _
      rw [if_neg]
      intro h; exact hsq ⟨n, h.symm⟩
  · intro n _
    unfold dl
    generalize n * n = s
    split_ifs <;> first | rfl | (exfalso; omega) | norm_num

lemma rhs_mod4 (l : List ℚ) (hl : U l) (m : ℕ) (hm : 1 ≤ m) :
    padicNorm 2 (rhsCoeff l m - (if IsSquare m then 2 else 0)) ≤ 1 / 4 := by
  rw [← sq_sum m hm]
  unfold rhsCoeff
  rw [← Finset.sum_sub_distrib]
  apply padicNorm.sum_le' _ (by norm_num)
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, hnm⟩ := hn
  split_ifs with hnn
  · rw [← mul_sub]
    have hB : U (mulL (m + 1) ((List.range (m + 1)).map (fun i => l.getD i 0 - (if i = n then 1 else 0)))
        (invL (m + 1) ((List.range (m + 1)).map (fun i => (if i = 0 then 1 else 0) -
          (if n ≤ i then l.getD (i - n) 0 else 0))))) := by
      apply U_B (by omega)
      · rw [map_getD, if_pos (by omega), if_pos rfl, if_neg (by omega)]; ring
      · intro j
        rw [map_getD]
        by_cases hj : j < m + 1
        · rw [if_pos hj]
          apply nsub
          · split_ifs <;> simp
          · split_ifs
            · exact U_le hl _
            · simp
        · rw [if_neg hj]; simp
      · intro j
        rw [map_getD, map_getD]
        by_cases hj : j < m + 1
        · rw [if_pos hj, if_pos hj]
          have e : l.getD j 0 - (if j = n then 1 else 0) - ((if j = 0 then 1 else 0) -
              (if n ≤ j then l.getD (j - n) 0 else 0)) =
              (l.getD j 0 - dl j) + (if n ≤ j then l.getD (j - n) 0 - dl (j - n) else 0) := by
            unfold dl
            split_ifs <;> first | ring1 | (exfalso; omega)
          rw [e]
          apply nadd (hl j)
          split_ifs
          · exact hl _
          · simp
        · rw [if_neg hj, if_neg hj]; simp
    have hP := U_powL (L := m + 1) (by omega) hB n (m - n * n)
    simp only [dl] at hP ⊢
    refine (nmul (le_of_eq ntwo) hP (by norm_num)).trans (by norm_num)
  · simp

lemma aList_succ (N : ℕ) : aList (N + 1) = aList N ++ [rhsCoeff (aList N) (N + 1)] := by
  unfold aList
  rw [List.range_succ, List.foldl_append]
  rfl

lemma aList_inv (N : ℕ) : (aList N).length = N + 1 ∧ U (aList N) := by
  induction N with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro i
    rcases i with _ | i
    · simp [aList, dl]
    · simp [aList, dl]
  | succ N ih =>
    obtain ⟨hlen, hU⟩ := ih
    rw [aList_succ]
    refine ⟨by simp [hlen], ?_⟩
    intro i
    rw [getD_app]
    split_ifs with h1 h2
    · exact hU i
    · have hc := rhs_mod4 (aList N) hU (N + 1) (by omega)
      have hd : dl i = 0 := by simp [dl]; omega
      rw [hd, sub_zero]
      have e : rhsCoeff (aList N) (N + 1) = (rhsCoeff (aList N) (N + 1) -
          (if IsSquare (N + 1) then 2 else 0)) + (if IsSquare (N + 1) then 2 else 0) := by ring
      rw [e]
      apply nadd (hc.trans (by norm_num))
      split_ifs
      · rw [ntwo]
      · simp
    · have hd : dl i = 0 := by simp [dl]; omega
      rw [hd]; simp

lemma num_mod (q : ℚ) (c : ℤ) (hc : c = 0 ∨ c = 2) (h : padicNorm 2 (q - c) ≤ 1 / 4) :
    q.num ≡ c [ZMOD 4] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : ((q.num - c * q.den : ℤ) : ℚ) = (q - c) * q.den := by
    push_cast
    rw [sub_mul, Rat.mul_den_eq_num]
  have h4 : padicNorm 2 ((q.num - c * q.den : ℤ) : ℚ) ≤ (2 : ℚ) ^ (-(2 : ℕ) : ℤ) := by
    rw [e, padicNorm.mul]
    have hd : padicNorm 2 (q.den : ℚ) ≤ 1 := padicNorm.of_nat _
    calc padicNorm 2 (q - c) * padicNorm 2 (q.den : ℚ) ≤ 1 / 4 * 1 :=
          mul_le_mul h hd (padicNorm.nonneg _) (by norm_num)
      _ = (2 : ℚ) ^ (-(2 : ℕ) : ℤ) := by norm_num
  have hdv : ((2 ^ 2 : ℕ) : ℤ) ∣ q.num - c * q.den := by
    have := (padicNorm.dvd_iff_norm_le (p := 2) (n := 2) (z := q.num - c * q.den)).mpr
    exact this (by exact_mod_cast h4)
  norm_num at hdv
  rw [Int.modEq_iff_dvd]
  rcases hc with rfl | rfl
  · omega
  · have hodd : q.den % 2 = 1 := by
      by_contra hne
      have h2d : 2 ∣ q.den := by omega
      have h2n : (2 : ℤ) ∣ q.num := by omega
      have h2n' : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp h2n
      have := Nat.dvd_gcd h2n' h2d
      rw [q.reduced.gcd_eq_one] at this
      omega
    omega

end OeisA380060Sol

theorem solution : type_of% @_root_.OeisA380060.mod_four := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold OeisA380060.a
  obtain ⟨hlen, hU⟩ := OeisA380060Sol.aList_inv k
  rw [OeisA380060Sol.aList_succ, OeisA380060Sol.getD_app, if_neg (by omega), if_pos (by omega)]
  have hq := OeisA380060Sol.rhs_mod4 _ hU (k + 1) (by omega)
  split_ifs at hq ⊢
  · exact OeisA380060Sol.num_mod _ 2 (Or.inr rfl) (by exact_mod_cast hq)
  · exact OeisA380060Sol.num_mod _ 0 (Or.inl rfl) (by simpa using hq)
