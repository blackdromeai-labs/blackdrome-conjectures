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
import Blackdrome.Statements.OEIS_A227553_1

namespace A227553Sol

lemma card_mod (k m r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((Finset.range (m * k)).filter (fun x => x % m = r)).card = k := by
  have : (Finset.range (m * k)).filter (fun x => x % m = r)
      = (Finset.range k).image (fun i => m * i + r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x / m, Nat.div_lt_of_lt_mul h1, ?_⟩
      rw [← h2]; exact Nat.div_add_mod x m
    · rintro ⟨i, hi, rfl⟩
      constructor
      · calc m * i + r < m * i + m := by omega
          _ = m * (i + 1) := by ring
          _ ≤ m * k := Nat.mul_le_mul_left _ hi
      · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
  rw [this, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)

lemma pm (t : ℕ) (x y : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : (2:ℤ) ^ (t+3) ∣ x ^ 2 - y ^ 2) :
    (2:ℤ) ^ (t+2) ∣ x - y ∨ (2:ℤ) ^ (t+2) ∣ x + y := by
  obtain ⟨p, hp⟩ : (2:ℤ) ∣ x - y := by omega
  obtain ⟨q, hq⟩ : (2:ℤ) ∣ x + y := by omega
  have h1 : (2:ℤ) ^ (t+1) ∣ p * q := by
    have e : x ^ 2 - y ^ 2 = 2 ^ 2 * (p * q) := by
      have : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [this, hp, hq]; ring
    have e2 : (2:ℤ) ^ (t+3) = 2 ^ 2 * 2 ^ (t+1) := by ring
    rw [e, e2] at h
    exact (mul_dvd_mul_iff_left (by norm_num)).mp h
  have hodd : ¬ (2:ℤ) ∣ p ∨ ¬ (2:ℤ) ∣ q := by omega
  have e3 : (2:ℤ) ^ (t+2) = 2 * 2 ^ (t+1) := by ring
  rcases hodd with hp' | hq'
  · right
    rw [hq, e3]
    exact mul_dvd_mul_left _ (Int.prime_two.pow_dvd_of_dvd_mul_left _ hp' h1)
  · left
    rw [hp, e3]
    exact mul_dvd_mul_left _ (Int.prime_two.pow_dvd_of_dvd_mul_right _ hq' h1)

lemma fiber (t c : ℕ) (hc : c < 2 ^ (t+3)) (hc8 : c % 8 = 1) :
    ((Finset.range (2^(t+3))).filter (fun x => x ^ 2 % 2^(t+3) = c)).card = 4 := by
  set N := 2^(t+3) with hN
  have h8 : 8 ∣ N := ⟨2^t, by rw [hN]; ring⟩
  set O := (Finset.range N).filter (fun x => x % 2 = 1) with hO
  set C := (Finset.range N).filter (fun x => x % 8 = 1) with hC
  have hOc : O.card = 2^(t+2) := by
    have : N = 2 * 2^(t+2) := by rw [hN]; ring
    rw [hO, this]; exact card_mod _ 2 1 (by norm_num) (by norm_num)
  have hCc : C.card = 2^t := by
    have : N = 8 * 2^t := by rw [hN]; ring
    rw [hC, this]; exact card_mod _ 8 1 (by norm_num) (by norm_num)
  have hmaps : ∀ x ∈ O, x^2 % N ∈ C := by
    intro x hx
    rw [hO, Finset.mem_filter] at hx
    rw [hC, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h8, Nat.pow_mod]
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  have hfib : ∀ d ∈ C, (O.filter (fun x => x^2 % N = d))
      = (Finset.range N).filter (fun x => x^2 % N = d) := by
    intro d hd
    rw [hC, Finset.mem_filter] at hd
    rw [hO, Finset.filter_filter]
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have h1 : (x^2 % N) % 2 = 1 := by rw [h]; omega
      rw [Nat.mod_mod_of_dvd _ (dvd_trans (by norm_num) h8), Nat.pow_mod] at h1
      rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
      · rw [h2] at h1; simp at h1
      · exact h2
  have hle : ∀ d ∈ C, (O.filter (fun x => x^2 % N = d)).card ≤ 4 := by
    intro d hd
    rcases (O.filter (fun x => x^2 % N = d)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    rw [Finset.mem_filter, hO, Finset.mem_filter] at hx0
    obtain ⟨⟨_, hx0o⟩, hx0d⟩ := hx0
    set M : ℕ := 2^(t+2) with hM
    have hNM : N = 2 * M := by rw [hN, hM]; ring
    set r1 : ℕ := x0 % M with hr1
    set r2 : ℕ := ((-(x0:ℤ)) % (M:ℤ)).toNat with hr2
    have hsub : O.filter (fun x => x^2 % N = d) ⊆ {r1, r1 + M, r2, r2 + M} := by
      intro x hx
      rw [Finset.mem_filter, hO, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨⟨hxN, hxo⟩, hxd⟩ := hx
      have hmod : x0^2 ≡ x^2 [MOD N] := by
        unfold Nat.ModEq; rw [hx0d, hxd]
      have hdv := Nat.modEq_iff_dvd.mp hmod
      push_cast [hN] at hdv
      have key := pm t (x:ℤ) (x0:ℤ) (by omega) (by omega) hdv
      have hMz : ((M:ℕ):ℤ) = (2:ℤ)^(t+2) := by rw [hM]; push_cast; rfl
      rw [← hMz] at key
      have hMpos : 0 < M := by positivity
      have hsplit : x = x % M ∨ x = x % M + M := by
        have h1 := Nat.div_add_mod x M
        have h2 : x / M < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hNM]; exact hxN)
        have : x / M = 0 ∨ x / M = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h2)
        rcases this with h | h <;> rw [h] at h1
        · left; omega
        · right; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases key with k | k
      · have : x0 ≡ x [MOD M] := Nat.modEq_iff_dvd.mpr k
        have e : x % M = r1 := this.symm
        rw [e] at hsplit
        rcases hsplit with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have e1 : (x:ℤ) % (M:ℤ) = (-(x0:ℤ)) % (M:ℤ) := by
          apply Int.ModEq.eq
          rw [Int.modEq_iff_dvd]
          have : -(x0:ℤ) - (x:ℤ) = -((x:ℤ) + x0) := by ring
          rw [this]; exact dvd_neg.mpr k
        have e : x % M = r2 := by
          rw [hr2, ← e1, ← Int.natCast_mod, Int.toNat_natCast]
        rw [e] at hsplit
        rcases hsplit with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_four
  have hsum : ∑ d ∈ C, (O.filter (fun x => x^2 % N = d)).card = ∑ d ∈ C, 4 := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, hOc, Finset.sum_const, hCc, smul_eq_mul]
    ring
  have hcC : c ∈ C := by
    rw [hC, Finset.mem_filter, Finset.mem_range]; exact ⟨hc, hc8⟩
  have := (Finset.sum_eq_sum_iff_of_le hle).mp hsum c hcC
  rwa [hfib c hcC] at this

lemma sq8 (x y z : ℕ) (h : x^2 % 8 = (y^2+z^2+1) % 8) : (y^2+z^2) % 8 = 0 := by
  have key : ∀ a < 8, ∀ b < 8, ∀ c < 8, a^2 % 8 = (b^2+c^2+1) % 8 → (b^2+c^2) % 8 = 0 := by
    decide +kernel
  have e : ∀ w : ℕ, w^2 % 8 = (w % 8)^2 % 8 := fun w => Nat.pow_mod w 2 8
  have := key (x%8) (Nat.mod_lt _ (by norm_num)) (y%8) (Nat.mod_lt _ (by norm_num))
    (z%8) (Nat.mod_lt _ (by norm_num))
  have e1 := e x
  have e2 := e y
  have e3 := e z
  omega

lemma yz (y z : ℕ) : (y^2+z^2) % 8 = 0 ↔ (y % 4 = 0 ∧ z % 4 = 0) ∨ (y % 4 = 2 ∧ z % 4 = 2) := by
  have key : ∀ b < 8, ∀ c < 8, ((b^2+c^2) % 8 = 0 ↔
      (b % 4 = 0 ∧ c % 4 = 0) ∨ (b % 4 = 2 ∧ c % 4 = 2)) := by decide +kernel
  have := key (y%8) (Nat.mod_lt _ (by norm_num)) (z%8) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_mod_of_dvd y (by norm_num : 4 ∣ 8), Nat.mod_mod_of_dvd z (by norm_num : 4 ∣ 8)] at this
  rw [← this, Nat.add_mod, Nat.pow_mod y, Nat.pow_mod z, ← Nat.add_mod]

lemma main (t : ℕ) : OeisA227553.a (2^(t+3)) = 2^(2*t+5) := by
  unfold OeisA227553.a
  set N := 2^(t+3) with hN
  have h8 : 8 ∣ N := ⟨2^t, by rw [hN]; ring⟩
  set R := Finset.range N with hR
  have step : ((R ×ˢ R ×ˢ R).filter
      (fun t : ℕ × ℕ × ℕ => (N : ℤ) ∣ (t.1 : ℤ) ^ 2 - (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 - 1)).card
      = ∑ p ∈ R ×ˢ R, (R.filter (fun x => x^2 % N = (p.1^2+p.2^2+1) % N)).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine if_congr ?_ rfl rfl
    have e : (x : ℤ) ^ 2 - (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2 - 1
        = ((x^2 : ℕ) : ℤ) - ((p.1^2+p.2^2+1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, ← Nat.modEq_iff_dvd]
    exact ⟨fun h => h.symm, fun h => Nat.ModEq.symm h⟩
  rw [step]
  have each : ∀ p ∈ R ×ˢ R, (R.filter (fun x => x^2 % N = (p.1^2+p.2^2+1) % N)).card
      = if (p.1^2+p.2^2) % 8 = 0 then 4 else 0 := by
    intro p _
    split_ifs with h
    · refine fiber t _ (Nat.mod_lt _ (by positivity)) ?_
      rw [Nat.mod_mod_of_dvd _ h8]; omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      apply h
      apply sq8 x
      have := congrArg (· % 8) hx
      simpa only [Nat.mod_mod_of_dvd _ h8] using this
  rw [Finset.sum_congr rfl each, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul]
  set A := R.filter (fun y => y % 4 = 0) with hA
  set B := R.filter (fun y => y % 4 = 2) with hB
  have hT : (R ×ˢ R).filter (fun p => (p.1^2+p.2^2) % 8 = 0) = A ×ˢ A ∪ B ×ˢ B := by
    ext ⟨y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, hA, hB, yz]
    tauto
  have hN4 : N = 4 * 2^(t+1) := by rw [hN]; ring
  have hAc : A.card = 2^(t+1) := by
    rw [hA, hR, hN4]; exact card_mod _ 4 0 (by norm_num) (by norm_num)
  have hBc : B.card = 2^(t+1) := by
    rw [hB, hR, hN4]; exact card_mod _ 4 2 (by norm_num) (by norm_num)
  have hdisj : Disjoint (A ×ˢ A) (B ×ˢ B) := by
    rw [Finset.disjoint_left]
    rintro ⟨y, z⟩ h1 h2
    simp only [Finset.mem_product, hA, hB, Finset.mem_filter] at h1 h2
    omega
  rw [hT, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, hAc, hBc]
  ring

end A227553Sol

theorem solution : type_of% @_root_.OeisA227553.a_two_pow := by
  intro s hs
  rcases Nat.lt_or_ge s 3 with h | h
  · have : s = 2 := by omega
    subst this
    exact OeisA227553.a_4
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
    rw [A227553Sol.main]
    congr 1
