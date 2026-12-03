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
import Blackdrome.Statements.OEIS_A032312_1

namespace Sol

open OeisA032312 Finset

abbrev L := ℕ × Bool

noncomputable def cnt {α : Type} (f : α → L) (l : L) : ℕ := Nat.card {y // f y = l}

def Good {α : Type} (S : Finset L) (f : α → L) : Prop :=
  (∀ x, f x ∈ S) ∧ ∀ x, cnt f (f x) = (f x).1

abbrev Words (α : Type) (S : Finset L) := {f : α → L // Good S f}

instance {α : Type} [Finite α] (S : Finset L) : Finite (Words α S) :=
  Finite.of_injective (β := α → S) (fun f x => ⟨f.1 x, f.2.1 x⟩) (by
    intro f g h
    apply Subtype.ext
    funext x
    exact congrArg Subtype.val (congrFun h x))

lemma cnt_comp {α β : Type} (e : β ≃ α) (f : α → L) (l : L) : cnt (f ∘ e) l = cnt f l :=
  Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

lemma good_comp {α β : Type} (e : β ≃ α) {S : Finset L} {f : α → L} (h : Good S f) :
    Good S (f ∘ e) :=
  ⟨fun x => h.1 _, fun x => by rw [cnt_comp]; exact h.2 (e x)⟩

noncomputable def c (S : Finset L) (n : ℕ) : ℕ := Nat.card (Words (Fin n) S)

lemma card_words {α : Type} [Finite α] (S : Finset L) :
    Nat.card (Words α S) = c S (Nat.card α) := by
  let e : α ≃ Fin (Nat.card α) := Finite.equivFin α
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1 ∘ e.symm, good_comp e.symm f.2⟩
      invFun := fun f => ⟨f.1 ∘ e, good_comp e f.2⟩
      left_inv := fun f => by apply Subtype.ext; funext x; simp
      right_inv := fun f => by apply Subtype.ext; funext x; simp }

lemma cnt_restrict {α : Type} (t : Set α) (f : α → L) (l : L) (h : ∀ y, f y = l → y ∈ t) :
    cnt (fun y : t => f y) l = cnt f l :=
  Nat.card_congr
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, h _ y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma split_card {α : Type} [Finite α] (S T : Finset L) (hd : Disjoint S T) (t : Set α) :
    Nat.card {f : Words α (S ∪ T) // {x | f.1 x ∈ S} = t} =
      Nat.card (Words t S) * Nat.card (Words (tᶜ : Set α) T) := by
  classical
  rw [← Nat.card_prod]
  have key : ∀ f : Words α (S ∪ T), {x | f.1 x ∈ S} = t →
      Good S (fun y : t => f.1 y) ∧ Good T (fun y : (tᶜ : Set α) => f.1 y) := by
    intro f hf
    have h1 : ∀ x, x ∈ t ↔ f.1 x ∈ S := fun x => by rw [← hf]; rfl
    have h2 : ∀ x, x ∉ t → f.1 x ∈ T := fun x hx => by
      rcases Finset.mem_union.1 (f.2.1 x) with h | h
      · exact absurd ((h1 x).2 h) hx
      · exact h
    refine ⟨⟨fun x => (h1 _).1 x.2, fun x => ?_⟩, ⟨fun x => h2 _ x.2, fun x => ?_⟩⟩
    · rw [cnt_restrict t f.1]
      · exact f.2.2 x.1
      · intro y hy
        rw [h1, hy]; exact (h1 _).1 x.2
    · rw [cnt_restrict (tᶜ) f.1]
      · exact f.2.2 x.1
      · intro y hy hyt
        have : f.1 x.1 ∈ S := by
          have h3 := (h1 y).1 hyt
          rw [hy] at h3; exact h3
        exact Finset.disjoint_left.1 hd this (h2 _ x.2)
  let glue : Words t S × Words (tᶜ : Set α) T → α → L := fun p x =>
    if h : x ∈ t then p.1.1 ⟨x, h⟩ else p.2.1 ⟨x, h⟩
  have gS : ∀ p x, glue p x ∈ S ↔ x ∈ t := by
    intro p x
    by_cases h : x ∈ t
    · simp only [glue, dif_pos h, h, iff_true]
      exact p.1.2.1 _
    · simp only [glue, dif_neg h, h, iff_false]
      intro hs
      exact Finset.disjoint_left.1 hd hs (p.2.2.1 _)
  have r1 : ∀ p, (fun y : t => glue p y) = p.1.1 := by
    intro p; funext y; simp [glue, y.2]
  have r2 : ∀ p, (fun y : (tᶜ : Set α) => glue p y) = p.2.1 := by
    intro p; funext y
    have : y.1 ∉ t := y.2
    simp [glue, this]
  have gG : ∀ p, Good (S ∪ T) (glue p) := by
    intro p
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases h : x ∈ t
      · exact Finset.mem_union_left _ ((gS p x).2 h)
      · apply Finset.mem_union_right
        simp only [glue, dif_neg h]
        exact p.2.2.1 _
    · by_cases h : x ∈ t
      · have e : glue p x = p.1.1 ⟨x, h⟩ := dif_pos h
        rw [← cnt_restrict t (glue p), r1, e]
        · exact p.1.2.2 _
        · intro y hy
          rw [← gS p, hy, gS]; exact h
      · have e : glue p x = p.2.1 ⟨x, h⟩ := dif_neg h
        rw [← cnt_restrict (tᶜ) (glue p), r2, e]
        · exact p.2.2.2 _
        · intro y hy hyt
          have := (gS p y).2 hyt
          rw [hy, gS] at this
          exact h this
  refine Nat.card_congr
    { toFun := fun f => (⟨_, (key f.1 f.2).1⟩, ⟨_, (key f.1 f.2).2⟩)
      invFun := fun p => ⟨⟨glue p, gG p⟩, Set.ext fun x => gS p x⟩
      left_inv := fun f => by
        apply Subtype.ext; apply Subtype.ext; funext x
        by_cases h : x ∈ t <;> simp [glue, h]
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact r1 p
        · exact r2 p }

lemma c_union (S T : Finset L) (hd : Disjoint S T) (n : ℕ) :
    c (S ∪ T) n = ∑ j ∈ range (n + 1), n.choose j * (c S j * c T (n - j)) := by
  classical
  have h1 : c (S ∪ T) n = ∑ t : Finset (Fin n), c S t.card * c T (n - t.card) := by
    unfold c
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
      (fun f : Words (Fin n) (S ∪ T) => univ.filter (fun x => f.1 x ∈ S))), Nat.card_sigma]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have e : Nat.card {f : Words (Fin n) (S ∪ T) // univ.filter (fun x => f.1 x ∈ S) = t}
        = Nat.card {f : Words (Fin n) (S ∪ T) // {x | f.1 x ∈ S} = (t : Set (Fin n))} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight (fun f => ?_))
      rw [← Finset.coe_inj]; simp
    rw [e, split_card S T hd, card_words, card_words]
    have a1 : Nat.card (t : Set (Fin n)) = t.card := by simp
    have a2 : Nat.card ((t : Set (Fin n))ᶜ : Set (Fin n)) = n - t.card := by
      rw [← Finset.coe_compl]
      exact (Nat.card_eq_finsetCard tᶜ).trans (by rw [Finset.card_compl, Fintype.card_fin])
    rw [a1, a2]
    rfl
  rw [h1, ← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun j => c S j * c T (n - j))]
  simp

def A (i : ℕ) (col : Bool) : Finset L := (Icc 1 i).image (fun j => (j, col))

lemma c_empty (n : ℕ) : c ∅ n = if n = 0 then 1 else 0 := by
  unfold c
  split_ifs with h
  · subst h
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun f g => Subtype.ext (funext fun x => x.elim0)⟩, ⟨⟨fun x => x.elim0, ?_⟩⟩⟩
    exact ⟨fun x => x.elim0, fun x => x.elim0⟩
  · have : IsEmpty (Words (Fin n) ∅) :=
      ⟨fun f => by simpa using f.2.1 ⟨0, Nat.pos_of_ne_zero h⟩⟩
    exact Nat.card_of_isEmpty

lemma c_single (l : L) (n : ℕ) : c {l} n = if n = 0 ∨ n = l.1 then 1 else 0 := by
  unfold c
  have hc : cnt (fun _ : Fin n => l) l = n := by simp [cnt]
  have hf : ∀ f : Words (Fin n) {l}, f.1 = fun _ => l := fun f =>
    funext fun x => Finset.mem_singleton.1 (f.2.1 x)
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun f g => Subtype.ext ((hf f).trans (hf g).symm)⟩, ⟨⟨fun _ => l, ?_⟩⟩⟩
    refine ⟨fun _ => by simp, fun x => ?_⟩
    rcases h with h | h
    · subst h; exact x.elim0
    · change cnt (fun _ : Fin n => l) l = l.1
      rw [hc, h]
  · have : IsEmpty (Words (Fin n) {l}) := by
      refine ⟨fun f => h (Or.inr ?_)⟩
      have h0 : 0 < n := Nat.pos_of_ne_zero (fun e => h (Or.inl e))
      have := f.2.2 ⟨0, h0⟩
      rw [hf f] at this
      rwa [hc] at this
    exact Nat.card_of_isEmpty

lemma c_A (col : Bool) (i : ℕ) : ∀ n, c (A i col) n = b n i := by
  induction i with
  | zero =>
    intro n
    have : A 0 col = ∅ := by simp [A]
    rw [this, c_empty, b]
  | succ i ih =>
    intro n
    have hA : A (i + 1) col = A i col ∪ {(i + 1, col)} := by
      unfold A
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.image_insert,
        Finset.insert_eq, Finset.union_comm]
    have hd : Disjoint (A i col) {(i + 1, col)} := by
      simp [A]
    rw [hA, c_union _ _ hd, b]
    simp only [c_single, ih]
    have : ∀ j ∈ range (n + 1), n.choose j * (b j i * if n - j = 0 ∨ n - j = i + 1 then 1 else 0)
        = (if j = n then b n i else 0)
          + (if j = n - (i+1) then (if i + 1 ≤ n then b (n - (i + 1)) i * n.choose (i + 1) else 0)
              else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases h1 : j = n
      · subst h1
        by_cases h2 : j = j - (i+1)
        · have : ¬ (i + 1 ≤ j) := by omega
          simp [this]
        · simp [h2]
      · by_cases h2 : n - j = i + 1
        · have h3 : j = n - (i+1) := by omega
          have h4 : i + 1 ≤ n := by omega
          rw [if_pos (Or.inr h2), if_neg h1, if_pos h3, if_pos h4, h3, Nat.choose_symm h4]
          ring
        · have h3 : ¬ (n - j = 0 ∨ n - j = i + 1) := by omega
          rw [if_neg h3, if_neg h1]
          by_cases h5 : j = n - (i+1)
          · have : ¬ (i + 1 ≤ n) := by omega
            simp [this]
          · simp [h5]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    have m1 : n ∈ range (n+1) := by simp
    have m2 : n - (i+1) ∈ range (n+1) := by rw [Finset.mem_range]; omega
    rw [if_pos m1, if_pos m2]

lemma b_stable (j i : ℕ) (h : j ≤ i) : b j i = b j j := by
  induction i, h using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [b, if_neg (by omega), ih, add_zero]

def Al (M : ℕ) : Finset L := A M false ∪ A M true

lemma mem_Al (M : ℕ) (l : L) : l ∈ Al M ↔ 1 ≤ l.1 ∧ l.1 ≤ M := by
  obtain ⟨j, col⟩ := l
  cases col <;> simp [Al, A]

lemma a_eq (n : ℕ) : a n = c (Al n) n := by
  have hd : Disjoint (A n false) (A n true) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [A, Finset.mem_image] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    simp at h
  rw [Al, c_union _ _ hd, a]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [c_A, c_A, b_stable j n (by omega), b_stable (n - j) n (by omega)]
  ring

theorem main (p n k : ℕ) (hp : p.Prime) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [MOD p ^ k] := by
  classical
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hp0 : 0 < p := hp.pos
  have : NeZero (p ^ (k+1)) := ⟨(pow_pos hp0 _).ne'⟩
  have : NeZero (p ^ k) := ⟨(pow_pos hp0 _).ne'⟩
  set M := n * p ^ (k+1) with hM
  set m := n * p ^ k with hm
  have hMm : M = p * m := by rw [hM, hm, pow_succ]; ring
  let G := ZMod (p ^ (k+1))
  let X := Words (G × Fin n) (Al M)
  let d : G := ((p ^ k : ℕ) : G)
  let P : X → Prop := fun f => ∀ x i, f.1 (x + d, i) = f.1 (x, i)
  have hX : a M = Nat.card X := by
    rw [a_eq, card_words]
    congr 1
    simp [G, hM, mul_comm]
  have hsplit : Nat.card X = Nat.card {f // P f} + Nat.card {f // ¬ P f} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl P)).symm

  have hfree : p ^ (k+1) ∣ Nat.card {f // ¬ P f} := by
    have shiftG : ∀ (g : G) (f : X), Good (Al M) (fun z : G × Fin n => f.1 (z.1 + g, z.2)) :=
      fun g f => good_comp ((Equiv.addRight g).prodCongr (Equiv.refl (Fin n))) f.2
    let sh : G → X → X := fun g f => ⟨_, shiftG g f⟩
    have shP : ∀ g f, ¬ P f → ¬ P (sh g f) := by
      intro g f hf h
      apply hf
      intro x i
      have := h (x - g) i
      change f.1 (x - g + d + g, i) = f.1 (x - g + g, i) at this
      have e : x - g + d + g = x + d := by ring
      rwa [e, sub_add_cancel] at this
    letI act : MulAction (Multiplicative G) {f // ¬ P f} :=
      { smul := fun g f => ⟨sh g.toAdd f.1, shP _ _ f.2⟩
        one_smul := fun f => by
          apply Subtype.ext; apply Subtype.ext; funext z
          change f.1.1 (z.1 + 0, z.2) = f.1.1 z
          rw [add_zero]
        mul_smul := fun g h f => by
          apply Subtype.ext; apply Subtype.ext; funext z
          change f.1.1 (z.1 + (g.toAdd + h.toAdd), z.2) = f.1.1 (z.1 + g.toAdd + h.toAdd, z.2)
          rw [add_assoc] }
    have hst : ∀ f : {f // ¬ P f}, MulAction.stabilizer (Multiplicative G) f = ⊥ := by
      intro f
      rw [eq_bot_iff]
      intro g hg
      rw [Subgroup.mem_bot]
      by_contra hne
      apply f.2
      set t : G := g.toAdd with ht
      have ht0 : t ≠ 0 := fun h => hne (by
        apply Multiplicative.toAdd.injective; exact h)
      have inv : ∀ x i, f.1.1 (x + t, i) = f.1.1 (x, i) := by
        intro x i
        have h : g • f = f := hg
        exact congrFun (congrArg (fun q : {f // ¬ P f} => q.1.1) h) (x, i)
      have invn : ∀ (r : ℕ) x i, f.1.1 (x + r * t, i) = f.1.1 (x, i) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          intro x i
          have e : x + ((r+1 : ℕ) : G) * t = (x + r * t) + t := by push_cast; ring
          rw [e, inv, ih]
      have hv0 : t.val ≠ 0 := fun h => ht0 ((ZMod.val_eq_zero t).1 h)
      obtain ⟨v, u, hu, hvu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv0 p hp.ne_one
      have hv : v < k + 1 := by
        by_contra hc
        have h1 : p ^ (k+1) ≤ p ^ v := Nat.pow_le_pow_right hp0 (by omega)
        have h2 : p ^ v ≤ t.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) ⟨u, hvu⟩
        have := ZMod.val_lt t
        omega
      have hcop : Nat.Coprime u (p ^ (k+1)) :=
        Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 hu).symm)
      have hinv : (u : G) * (u : G)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one u hcop
      set r : G := ((p ^ (k - v) : ℕ) : G) * (u : G)⁻¹ with hr
      have hd : (r.val : G) * t = d := by
        rw [ZMod.natCast_zmod_val]
        have e : t = ((p ^ v * u : ℕ) : G) := by rw [← hvu, ZMod.natCast_zmod_val]
        have e2 : p ^ k = p ^ (k - v) * p ^ v := by rw [← pow_add]; congr 1; omega
        change r * t = ((p ^ k : ℕ) : G)
        rw [e, hr, e2]
        have c1 : ((p ^ v * u : ℕ) : G) = ((p ^ v : ℕ) : G) * (u : G) := Nat.cast_mul _ _
        have c2 : ((p ^ (k - v) * p ^ v : ℕ) : G)
            = ((p ^ (k - v) : ℕ) : G) * ((p ^ v : ℕ) : G) := Nat.cast_mul _ _
        rw [c1, c2]
        linear_combination (((p ^ (k - v) : ℕ) : G) * ((p ^ v : ℕ) : G)) * hinv
      intro x i
      rw [← hd]
      exact invn _ x i
    have e := MulAction.selfEquivOrbitsQuotientProd hst
    rw [Nat.card_congr e, Nat.card_prod]
    have : Nat.card (Multiplicative G) = p ^ (k+1) := by
      rw [Nat.card_congr Multiplicative.toAdd]; exact Nat.card_zmod _
    rw [this]
    exact dvd_mul_left _ _

  have hfix : Nat.card {f // P f} = a m := by
    let H := ZMod (p ^ k)
    have hdvd : p ^ k ∣ p ^ (k+1) := pow_dvd_pow _ (by omega)
    let π : G →+* H := ZMod.castHom hdvd H
    let s : H → G := fun y => (y.val : G)
    have πs : ∀ y, π (s y) = y := fun y => by
      change π ((y.val : ℕ) : G) = y
      rw [map_natCast]; exact ZMod.natCast_zmod_val y
    have hd0 : π d = 0 := by
      change π ((p ^ k : ℕ) : G) = 0
      rw [map_natCast]; exact ZMod.natCast_self (p ^ k)
    have fib : ∀ y : H, Nat.card {x : G // π x = y} = p := by
      intro y
      have e : ∀ y : H, Nat.card {x : G // π x = y} = Nat.card {x : G // π x = 0} := by
        intro y
        refine Nat.card_congr ((Equiv.subRight (s y)).subtypeEquiv (fun x => ?_))
        simp [πs, sub_eq_zero]
      have tot : Nat.card G = ∑ y : H, Nat.card {x : G // π x = y} := by
        rw [← Nat.card_sigma]
        exact (Nat.card_congr (Equiv.sigmaFiberEquiv π)).symm
      rw [Finset.sum_congr rfl (fun y _ => e y)] at tot
      have cG : Nat.card G = p ^ k * p := (Nat.card_zmod _).trans (pow_succ p k)
      have cH : Fintype.card H = p ^ k := ZMod.card _
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, cG, cH] at tot
      rw [e y]
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp0 k) tot).symm
    let h : L → L := fun l => (p * l.1, l.2)
    have hinj : Function.Injective h := by
      intro u v huv
      simp only [h, Prod.mk.injEq] at huv
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp0 huv.1) huv.2
    let lift : (H × Fin n → L) → (G × Fin n → L) := fun g z => h (g (π z.1, z.2))
    have cl : ∀ g l, cnt (lift g) (h l) = p * cnt g l := by
      intro g l
      let e : {z : G × Fin n // lift g z = h l} ≃
          Σ w : {w : H × Fin n // g w = l}, {x : G // π x = w.1.1} :=
        { toFun := fun z => ⟨⟨(π z.1.1, z.1.2), hinj z.2⟩, ⟨z.1.1, rfl⟩⟩
          invFun := fun q => ⟨(q.2.1, q.1.1.2), by
            change h (g (π q.2.1, q.1.1.2)) = h l
            rw [q.2.2]; exact congrArg h q.1.2⟩
          left_inv := fun z => rfl
          right_inv := fun q => by
            obtain ⟨⟨⟨y, i⟩, hw⟩, ⟨x, hx⟩⟩ := q
            dsimp at hx
            subst hx
            rfl }
      unfold cnt
      have : Fintype {w : H × Fin n // g w = l} := Fintype.ofFinite _
      rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun w _ => fib w.1.1)]
      simp [Nat.card_eq_fintype_card, mul_comm]
    have πsurj : ∀ w : H × Fin n, ∃ z : G × Fin n, (π z.1, z.2) = w :=
      fun w => ⟨(s w.1, w.2), by simp [πs]⟩
    have good_iff : ∀ g, Good (Al M) (lift g) ↔ Good (Al m) g := by
      intro g
      have mem : ∀ l : L, h l ∈ Al M ↔ l ∈ Al m := by
        intro l
        rw [mem_Al, mem_Al, hMm]
        simp only [h]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at h1), Nat.le_of_mul_le_mul_left h2 hp0⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Nat.mul_pos hp0 h1, Nat.mul_le_mul_left _ h2⟩
      have ct : ∀ w, cnt (lift g) (h (g w)) = (h (g w)).1 ↔ cnt g (g w) = (g w).1 := by
        intro w
        rw [cl]
        exact ⟨fun e => Nat.eq_of_mul_eq_mul_left hp0 e, fun e => by rw [e]⟩
      constructor
      · intro hg
        refine ⟨fun w => ?_, fun w => ?_⟩
        · obtain ⟨z, rfl⟩ := πsurj w
          exact (mem _).1 (hg.1 z)
        · obtain ⟨z, rfl⟩ := πsurj w
          exact (ct _).1 (hg.2 z)
      · intro hg
        exact ⟨fun z => (mem _).2 (hg.1 _), fun z => (ct _).2 (hg.2 _)⟩
    have liftP : ∀ g (hg : Good (Al M) (lift g)), P ⟨lift g, hg⟩ := by
      intro g hg x i
      change h (g (π (x + d), i)) = h (g (π x, i))
      rw [map_add, hd0, add_zero]
    let Φ : Words (H × Fin n) (Al m) → {f // P f} := fun g =>
      ⟨⟨lift g.1, (good_iff _).2 g.2⟩, liftP _ _⟩
    have Φinj : Function.Injective Φ := by
      intro g g' e
      apply Subtype.ext
      funext w
      obtain ⟨z, rfl⟩ := πsurj w
      have := congrFun (congrArg (fun q : {f // P f} => q.1.1) e) z
      exact hinj this
    have Φsurj : Function.Surjective Φ := by
      rintro ⟨f, hf⟩
      have per : ∀ (r : ℕ) x i, f.1 (x + r * d, i) = f.1 (x, i) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          intro x i
          have e : x + ((r+1 : ℕ) : G) * d = (x + r * d) + d := by push_cast; ring
          rw [e, hf, ih]
      have fac : ∀ x i, f.1 (x, i) = f.1 (s (π x), i) := by
        intro x i
        have h0 : π (x - s (π x)) = 0 := by rw [map_sub, πs, sub_self]
        set y := x - s (π x) with hy
        have h1 : ((y.val : ℕ) : H) = 0 := by
          rw [← map_natCast π, ZMod.natCast_zmod_val]; exact h0
        obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
        have h2 : y = (r : G) * d := by
          rw [← ZMod.natCast_zmod_val y, hr]
          simp only [d]
          push_cast; ring
        have e : x = s (π x) + (r : G) * d := by rw [← h2, hy]; ring
        conv_lhs => rw [e]
        exact per _ _ _
      let g0 : H × Fin n → L := fun w => f.1 (s w.1, w.2)
      have f0 : ∀ z : G × Fin n, f.1 z = g0 (π z.1, z.2) := fun z => fac z.1 z.2
      have dv : ∀ w, p ∣ (g0 w).1 := by
        intro w
        have c1 := f.2.2 (s w.1, w.2)
        change cnt f.1 (g0 w) = (g0 w).1 at c1
        rw [← c1]
        have : Fintype {w' : H × Fin n // g0 w' = g0 w} := Fintype.ofFinite _
        let e : {z : G × Fin n // f.1 z = g0 w} ≃
            Σ w' : {w' : H × Fin n // g0 w' = g0 w}, {x : G // π x = w'.1.1} :=
          { toFun := fun z => ⟨⟨(π z.1.1, z.1.2), (f0 z.1).symm.trans z.2⟩, ⟨z.1.1, rfl⟩⟩
            invFun := fun q => ⟨(q.2.1, q.1.1.2), by
              rw [f0]
              change g0 (π q.2.1, q.1.1.2) = g0 w
              rw [q.2.2]; exact q.1.2⟩
            left_inv := fun z => rfl
            right_inv := fun q => by
              obtain ⟨⟨⟨y, i⟩, hw⟩, ⟨x, hx⟩⟩ := q
              dsimp at hx
              subst hx
              rfl }
        unfold cnt
        rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun w' _ => fib w'.1.1)]
        simp
      let g : H × Fin n → L := fun w => ((g0 w).1 / p, (g0 w).2)
      have lg : lift g = f.1 := by
        funext z
        rw [f0 z]
        exact Prod.ext (Nat.mul_div_cancel' (dv _)) rfl
      have gg : Good (Al m) g := (good_iff g).1 (lg ▸ f.2)
      refine ⟨⟨g, gg⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact lg
    rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨Φinj, Φsurj⟩), a_eq, card_words]
    congr 1
    simp [H, hm, mul_comm]
  rw [hX, hsplit, hfix]
  obtain ⟨q, hq⟩ := hfree
  rw [hq]
  exact Nat.add_mul_mod_self_left _ _ _

end Sol

theorem solution : type_of% @_root_.OeisA032312.a_gauss := by
  exact Sol.main
