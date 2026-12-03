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
module

public import Blackdrome.Statements.OEIS_A227781_1

import Blackdrome.Statements.OEIS_A227781_1

open OeisA227781

lemma mem_reach (n : ℕ) (hn : 0 < n) : ∀ (k v : ℕ),
    v ∈ reach n k ↔ ∃ l : List ℕ, l.length = k ∧ (l.map (· ^ 2)).sum % n = v := by
  intro k
  induction k with
  | zero =>
    intro v
    simp [reach, eq_comm]
  | succ k ih =>
    intro v
    simp only [reach, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨u, x, ⟨hu, _⟩, h⟩
      obtain ⟨l, hl, hs⟩ := (ih u).1 hu
      refine ⟨x :: l, by simp [hl], ?_⟩
      rw [← h, ← hs, List.map_cons, List.sum_cons, Nat.mod_add_mod, Nat.add_comm]
    · rintro ⟨l, hl, hs⟩
      cases l with
      | nil => simp at hl
      | cons x l =>
        refine ⟨(l.map (· ^ 2)).sum % n, x % n,
          ⟨(ih _).2 ⟨l, by simpa using hl, rfl⟩, Nat.mod_lt _ hn⟩, ?_⟩
        rw [← hs, List.map_cons, List.sum_cons, Nat.add_comm (x ^ 2)]
        exact Nat.ModEq.add (Nat.mod_modEq _ _) ((Nat.mod_modEq x n).pow 2)

lemma P_iff (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (n - 1) % n ∈ reach n k ↔
      ∃ l : List ℕ, l.length = k ∧ (((l.map (· ^ 2)).sum : ℕ) : ZMod n) = -1 := by
  rw [mem_reach n hn]
  have h1 : (((n - 1 : ℕ)) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [← h1, ZMod.natCast_eq_natCast_iff']

lemma odd_two (m : ℕ) (hm : Odd m) : ∃ x y : ℕ, ((x ^ 2 + y ^ 2 : ℕ) : ZMod m) = -1 := by
  have hm0 : 0 < m := hm.pos
  have hco : Nat.Coprime 4 m := by
    have : Nat.Coprime 2 m := Nat.coprime_two_left.2 hm
    exact Nat.Coprime.pow_left 2 this
  obtain ⟨c, hc4, hcm⟩ := Nat.chineseRemainder hco 1 (m - 1)
  have hcop : Nat.Coprime c (4 * m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one, hc4.gcd_eq]
      simp
    · rw [Nat.coprime_iff_gcd_eq_one, hcm.gcd_eq]
      exact (Nat.coprime_self_sub_left (by omega : 1 ≤ m)).2 (Nat.coprime_one_left m)
  have : NeZero (4 * m) := ⟨by omega⟩
  obtain ⟨q, _, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega : 4 * m ≠ 0) hcop
  have hq4 : q % 4 = 1 := (hqc.of_mul_right m).trans hc4
  have hqm : q ≡ m - 1 [MOD m] := (hqc.of_mul_left 4).trans hcm
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  refine ⟨x, y, ?_⟩
  rw [hxy, (ZMod.natCast_eq_natCast_iff _ _ _).2 hqm, Nat.cast_sub (by omega : 1 ≤ m)]
  simp

lemma combine (d m : ℕ) (h : Nat.Coprime d m) (l1 l2 : ℕ)
    (h1 : ((l1 : ℕ) : ZMod d) = -1) (h2 : (l2 : ZMod m) = -1) (s : ℕ)
    (s1 : s ≡ l1 [MOD d]) (s2 : s ≡ l2 [MOD m]) : (s : ZMod (d * m)) = -1 := by
  have e1 : (((s + 1 : ℕ)) : ZMod d) = 0 := by
    rw [Nat.cast_add, (ZMod.natCast_eq_natCast_iff _ _ _).2 s1, h1]; simp
  have e2 : (((s + 1 : ℕ)) : ZMod m) = 0 := by
    rw [Nat.cast_add, (ZMod.natCast_eq_natCast_iff _ _ _).2 s2, h2]; simp
  rw [ZMod.natCast_eq_zero_iff] at e1 e2
  have e := h.mul_dvd_of_dvd_of_dvd e1 e2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one] at e
  exact eq_neg_of_add_eq_zero_left e

lemma two_sq (n : ℕ) (h4 : ¬ 4 ∣ n) :
    ∃ x y : ℕ, ((x ^ 2 + y ^ 2 : ℕ) : ZMod n) = -1 := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he.two_dvd
    have hmo : Odd m := by
      rcases Nat.even_or_odd m with h | h
      · obtain ⟨j, hj⟩ := h.two_dvd
        exact absurd ⟨j, by omega⟩ h4
      · exact h
    subst hm
    have hco : Nat.Coprime 2 m := Nat.coprime_two_left.2 hmo
    obtain ⟨x, y, hxy⟩ := odd_two m hmo
    obtain ⟨X, X1, X2⟩ := Nat.chineseRemainder hco 1 x
    obtain ⟨Y, Y1, Y2⟩ := Nat.chineseRemainder hco 0 y
    exact ⟨X, Y, combine 2 m hco (1 ^ 2 + 0 ^ 2) (x ^ 2 + y ^ 2) (by decide) hxy _
      ((X1.pow 2).add (Y1.pow 2)) ((X2.pow 2).add (Y2.pow 2))⟩
  · exact odd_two n ho

lemma three_sq (n : ℕ) (h : n % 8 = 4) :
    ∃ x y z : ℕ, ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod n) = -1 := by
  obtain ⟨m, hm⟩ : 4 ∣ n := by omega
  have hmo : Odd m := Nat.odd_iff.2 (by omega)
  subst hm
  have hco : Nat.Coprime 4 m := by
    have : Nat.Coprime 2 m := Nat.coprime_two_left.2 hmo
    exact Nat.Coprime.pow_left 2 this
  obtain ⟨x, y, hxy⟩ := odd_two m hmo
  obtain ⟨X, X1, X2⟩ := Nat.chineseRemainder hco 1 x
  obtain ⟨Y, Y1, Y2⟩ := Nat.chineseRemainder hco 1 y
  obtain ⟨Z, Z1, Z2⟩ := Nat.chineseRemainder hco 1 0
  refine ⟨X, Y, Z, combine 4 m hco (1 ^ 2 + 1 ^ 2 + 1 ^ 2) (x ^ 2 + y ^ 2 + 0 ^ 2)
    (by decide) (by simpa using hxy) _
    (((X1.pow 2).add (Y1.pow 2)).add (Z1.pow 2)) (((X2.pow 2).add (Y2.pow 2)).add (Z2.pow 2))⟩

public theorem solution : type_of% @_root_.OeisA227781.four_three := by
  intro n hn
  have hn0 : 0 < n := hn
  have P4 : (n - 1) % n ∈ reach n 4 := by
    rw [P_iff n hn0]
    obtain ⟨x, y, z, w, h⟩ := Nat.sum_four_squares (n - 1)
    refine ⟨[x, y, z, w], rfl, ?_⟩
    have : ([x, y, z, w].map (· ^ 2)).sum = n - 1 := by
      simp [← h, add_assoc]
    rw [this, Nat.cast_sub hn]
    simp
  have mono : ∀ k, (n - 1) % n ∈ reach n k → (n - 1) % n ∈ reach n (k + 1) := by
    intro k hk
    rw [P_iff n hn0] at hk ⊢
    obtain ⟨l, hl, hs⟩ := hk
    exact ⟨0 :: l, by simp [hl], by simpa using hs⟩
  have no3 : 8 ∣ n → (n - 1) % n ∉ reach n 3 := by
    intro h8 hk
    rw [P_iff n hn0] at hk
    obtain ⟨l, hl, hs⟩ := hk
    match l, hl with
    | [x, y, z], _ =>
      have := congrArg (ZMod.castHom h8 (ZMod 8)) hs
      rw [map_natCast, map_neg, map_one] at this
      simp [← add_assoc] at this
      have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ -1 := by decide
      exact key _ _ _ this
  have no2 : 4 ∣ n → (n - 1) % n ∉ reach n 2 := by
    intro h4 hk
    rw [P_iff n hn0] at hk
    obtain ⟨l, hl, hs⟩ := hk
    match l, hl with
    | [x, y], _ =>
      have := congrArg (ZMod.castHom h4 (ZMod 4)) hs
      rw [map_natCast, map_neg, map_one] at this
      simp at this
      have key : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ -1 := by decide
      exact key _ _ this
  have case8 : 8 ∣ n → a n = 4 := by
    intro h
    have h3 := no3 h
    have h2 := mt (mono 2) h3
    have h1 := mt (mono 1) h2
    have h0 := mt (mono 0) h1
    rw [a, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.find?_cons, decide_eq_false h0, decide_eq_false h1,
      decide_eq_false h2, decide_eq_false h3, decide_eq_true P4]
    rfl
  have case4 : n % 8 = 4 → a n = 3 := by
    intro h
    have h3 : (n - 1) % n ∈ reach n 3 := by
      rw [P_iff n hn0]
      obtain ⟨x, y, z, hs⟩ := three_sq n h
      exact ⟨[x, y, z], rfl, by simpa [← add_assoc] using hs⟩
    have h2 := no2 (by omega)
    have h1 := mt (mono 1) h2
    have h0 := mt (mono 0) h1
    rw [a, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.find?_cons, decide_eq_false h0, decide_eq_false h1,
      decide_eq_false h2, decide_eq_true h3]
    rfl
  have caseo : ¬ 4 ∣ n → a n ≠ 4 ∧ a n ≠ 3 := by
    intro h
    have h2 : (n - 1) % n ∈ reach n 2 := by
      rw [P_iff n hn0]
      obtain ⟨x, y, hs⟩ := two_sq n h
      exact ⟨[x, y], rfl, by simpa using hs⟩
    by_cases h0 : (n - 1) % n ∈ reach n 0
    · have e : a n = 0 := by
        rw [a, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
        simp only [List.find?_cons, decide_eq_true h0]
        rfl
      omega
    by_cases h1 : (n - 1) % n ∈ reach n 1
    · have e : a n = 1 := by
        rw [a, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
        simp only [List.find?_cons, decide_eq_false h0, decide_eq_true h1]
        rfl
      omega
    have e : a n = 2 := by
      rw [a, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
      simp only [List.find?_cons, decide_eq_false h0, decide_eq_false h1,
        decide_eq_true h2]
      rfl
    omega
  by_cases h8 : 8 ∣ n
  · have := case8 h8
    exact ⟨⟨fun _ => h8, fun _ => this⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
  by_cases h4 : n % 8 = 4
  · have := case4 h4
    exact ⟨⟨fun h => by omega, fun h => absurd h h8⟩, ⟨fun _ => h4, fun _ => this⟩⟩
  have := caseo (by omega)
  exact ⟨⟨fun h => absurd h this.1, fun h => absurd h h8⟩,
    ⟨fun h => absurd h this.2, fun h => absurd h h4⟩⟩
