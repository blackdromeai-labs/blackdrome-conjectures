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
import Blackdrome.Statements.ARXIV_2605_23213_1

open Arxiv.«2605.23213»

namespace BdrSol

def F : Set (Multiset ℕ) →o Set (Multiset ℕ) where
  toFun P := {G | ∀ H, Move G H → ∃ J, Move H J ∧ J ∈ P}
  monotone' := fun _ _ h _ hG H hH => (hG H hH).imp fun _ hJ => ⟨hJ.1, h hJ.2⟩

def PP : Set (Multiset ℕ) := OrderHom.lfp F

theorem PP_isP : IsPSet PP := by
  intro G
  have h := OrderHom.map_lfp F
  constructor
  · intro hG
    have : G ∈ F (OrderHom.lfp F) := by rw [h]; exact hG
    exact this
  · intro hG
    have : G ∈ F (OrderHom.lfp F) := hG
    rw [h] at this; exact this

def single (g : List ℕ) (p : ℕ) : List ℕ := g.erase p ++ (if p = 1 then [] else [p-1])
def allm (g : List ℕ) : List ℕ := (g.map (fun x => x - 1)).filter (fun x => decide (0 < x))
def opts (g : List ℕ) : List (List ℕ) := g.map (single g) ++ (if g = [] then [] else [allm g])
def norm (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)
def checkLocal (g : List ℕ) (js : List (List ℕ)) : Bool :=
  (opts g).all fun h => js.any fun j => (opts h).any fun j' => norm j' == j

theorem complete {g : List ℕ} {H : Multiset ℕ} (hm : Move (↑g) H) : ∃ h ∈ opts g, H = ↑h := by
  rcases hm with ⟨p, hp, rfl⟩ | ⟨hne, rfl⟩
  · refine ⟨single g p, ?_, ?_⟩
    · simp only [opts, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, by simpa using hp, rfl⟩
    · simp only [single, Multiset.coe_erase, ← Multiset.coe_add]
      split_ifs <;> rfl
  · refine ⟨allm g, ?_, ?_⟩
    · have : g ≠ [] := by rintro rfl; exact hne rfl
      simp [opts, this]
    · simp [allm, Multiset.map_coe, Multiset.filter_coe]

theorem sound {g h : List ℕ} (hh : h ∈ opts g) : Move (↑g) (↑h) := by
  simp only [opts, List.mem_append, List.mem_map] at hh
  rcases hh with ⟨p, hp, rfl⟩ | hh
  · left
    refine ⟨p, by simpa using hp, ?_⟩
    simp only [single, Multiset.coe_erase, ← Multiset.coe_add]
    split_ifs <;> rfl
  · split_ifs at hh with hg
    · simp at hh
    · simp only [List.mem_singleton] at hh
      subst hh
      right
      refine ⟨by simpa using hg, ?_⟩
      simp [allm, Multiset.map_coe, Multiset.filter_coe]

inductive AllIn : List (List ℕ) → Prop
  | nil : AllIn []
  | cons {j : List ℕ} {js : List (List ℕ)} : ((j : Multiset ℕ)) ∈ PP → AllIn js → AllIn (j :: js)

theorem AllIn.mem {js : List (List ℕ)} (h : AllIn js) {j : List ℕ} (hj : j ∈ js) :
    ((j : Multiset ℕ)) ∈ PP := by
  induction h with
  | nil => simp at hj
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h1
    · exact ih hj

theorem step (g : List ℕ) (js : List (List ℕ)) (hj : AllIn js) (hc : checkLocal g js = true) :
    ((g : Multiset ℕ)) ∈ PP := by
  rw [PP_isP]
  intro H hH
  obtain ⟨h, hh, rfl⟩ := complete hH
  simp only [checkLocal, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨j, hjm, j', hj', he⟩ := hc h hh
  refine ⟨↑j, ?_, hj.mem hjm⟩
  have : (↑j : Multiset ℕ) = ↑j' := by
    rw [← he]; exact Multiset.coe_eq_coe.2 (List.perm_insertionSort _ _)
  rw [this]; exact sound hj'

theorem t0 : ((([] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [] .nil (by decide)

theorem t1 : ((([2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[]] (.cons t0 .nil) (by decide)

theorem t2 : ((([1,1,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[2]] (.cons t0 (.cons t1 .nil)) (by decide)

theorem t3 : ((([2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[2]] (.cons t0 (.cons t1 .nil)) (by decide)

theorem t4 : ((([4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2]] (.cons t1 .nil) (by decide)

theorem t5 : ((([1,1,1,1,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2]] (.cons t0 (.cons t2 .nil)) (by decide)

theorem t6 : ((([1,1,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2]] (.cons t0 (.cons t2 .nil)) (by decide)

theorem t7 : ((([1,1,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2],[4]] (.cons t1 (.cons t4 .nil)) (by decide)

theorem t8 : ((([2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2],[]] (.cons t2 (.cons t0 .nil)) (by decide)

theorem t9 : ((([2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2],[2],[4]] (.cons t3 (.cons t1 (.cons t4 .nil))) (by decide)

theorem t10 : ((([1,1,1,1,1,1,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2],[]] (.cons t5 (.cons t0 .nil)) (by decide)

theorem t11 : ((([1,1,1,1,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2],[],[1,1,2,2]] (.cons t5 (.cons t0 (.cons t6 .nil))) (by decide)

theorem t12 : ((([1,1,1,1,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,4],[2],[1,1,1,1,2]] (.cons t7 (.cons t1 (.cons t5 .nil))) (by decide)

theorem t13 : ((([1,1,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[]] (.cons t6 (.cons t0 .nil)) (by decide)

theorem t14 : ((([1,1,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,4],[1,1,2,2],[2]] (.cons t7 (.cons t6 (.cons t1 .nil))) (by decide)

theorem t15 : ((([2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[]] (.cons t6 (.cons t0 .nil)) (by decide)

theorem t16 : ((([2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2],[2,2]] (.cons t2 (.cons t3 .nil)) (by decide)

theorem t17 : ((([4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2],[2,4]] (.cons t3 (.cons t9 .nil)) (by decide)

theorem t18 : ((([1,1,1,1,1,1,1,1,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,1,1,2]] (.cons t0 (.cons t10 .nil)) (by decide)

theorem t19 : ((([1,1,1,1,1,1,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,1,1,2],[1,1,1,1,2,2]] (.cons t0 (.cons t10 (.cons t11 .nil))) (by decide)

theorem t20 : ((([1,1,1,1,1,1,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2],[1,1,1,1,4]] (.cons t1 (.cons t12 .nil)) (by decide)

theorem t21 : ((([1,1,1,1,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2],[],[1,1,2,2,2]] (.cons t11 (.cons t0 (.cons t13 .nil))) (by decide)

theorem t22 : ((([1,1,1,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2],[1,1,1,1,4],[1,1,2,4]] (.cons t3 (.cons t12 (.cons t14 .nil))) (by decide)

theorem t23 : ((([1,1,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2],[]] (.cons t13 (.cons t0 .nil)) (by decide)

theorem t24 : ((([1,1,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2],[1,1,2,4],[1,1,2,2,2]] (.cons t1 (.cons t14 (.cons t13 .nil))) (by decide)

theorem t25 : ((([1,1,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2],[2,2],[2,3,3],[1,1,2]] (.cons t13 (.cons t3 (.cons t16 (.cons t2 .nil)))) (by decide)

theorem t26 : ((([1,1,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[4,4],[2,2],[1,1,2,4]] (.cons t17 (.cons t3 (.cons t14 .nil))) (by decide)

theorem t27 : ((([1,2,2,2,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2],[2,2,2,2],[1,1,2]] (.cons t13 (.cons t15 (.cons t2 .nil))) (by decide)

theorem t28 : ((([2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2,2,2]] (.cons t0 (.cons t13 .nil)) (by decide)

theorem t29 : ((([2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2],[2,2,2,2],[1,1,2,4]] (.cons t1 (.cons t15 (.cons t14 .nil))) (by decide)

theorem t30 : ((([3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2],[2,3,3]] (.cons t2 (.cons t16 .nil)) (by decide)

theorem t31 : ((([2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[2,2,2]] (.cons t6 (.cons t8 .nil)) (by decide)

theorem t32 : ((([1,1,1,1,1,1,1,1,1,1,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,1,1,1,1,2]] (.cons t0 (.cons t18 .nil)) (by decide)

theorem t33 : ((([1,1,1,1,1,1,1,1,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,1,1,1,1,2]] (.cons t0 (.cons t18 .nil)) (by decide)

theorem t34 : ((([1,1,1,1,1,1,1,2,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,2],[2],[1,1,1,1,1,1,1,1,2]] (.cons t19 (.cons t1 (.cons t18 .nil))) (by decide)

theorem t35 : ((([1,1,1,1,1,1,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,1,1,1,1,2],[1,1,1,1,2,2,2]] (.cons t0 (.cons t18 (.cons t21 .nil))) (by decide)

theorem t36 : ((([1,1,1,1,1,1,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,4],[2],[1,1,1,1,1,1,2,2]] (.cons t20 (.cons t1 (.cons t19 .nil))) (by decide)

theorem t37 : ((([1,1,1,1,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[]] (.cons t21 (.cons t0 .nil)) (by decide)

theorem t38 : ((([1,1,1,1,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[1,1,2,3,3],[2,2],[1,1,2]] (.cons t21 (.cons t25 (.cons t3 (.cons t2 .nil)))) (by decide)

theorem t39 : ((([1,1,1,1,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,4,4],[1,1,1,3,4],[2,2]] (.cons t26 (.cons t22 (.cons t3 .nil))) (by decide)

theorem t40 : ((([1,1,1,2,2,2,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[1,1,2],[1,1,2,2,2,2]] (.cons t21 (.cons t2 (.cons t23 .nil))) (by decide)

theorem t41 : ((([1,1,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[],[1,1,2,2,2,2]] (.cons t21 (.cons t0 (.cons t23 .nil))) (by decide)

theorem t42 : ((([1,1,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,2,2,3],[1,1,2,2,4],[2],[1,1,2,2,2,2]] (.cons t27 (.cons t24 (.cons t1 (.cons t23 .nil)))) (by decide)

theorem t43 : ((([1,1,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[3,3,4],[1,1,2],[2,2,2],[1,1,2,2,4]] (.cons t30 (.cons t2 (.cons t8 (.cons t24 .nil)))) (by decide)

theorem t44 : ((([2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2,2,2,2]] (.cons t0 (.cons t23 .nil)) (by decide)

theorem t45 : ((([2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[2,2,2,2,2]] (.cons t6 (.cons t28 .nil)) (by decide)

theorem t46 : ((([2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,4],[1,1,4,4],[2,2]] (.cons t29 (.cons t26 (.cons t3 .nil))) (by decide)

theorem t47 : ((([4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3]] (.cons t16 .nil) (by decide)

theorem t48 : ((([1,1,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2],[1,1,2,2],[2,3,3,3]] (.cons t8 (.cons t6 (.cons t31 .nil))) (by decide)

theorem t49 : ((([1,1,1,1,1,1,1,1,1,1,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,1,1,1,2],[]] (.cons t32 (.cons t0 .nil)) (by decide)

theorem t50 : ((([1,1,1,1,1,1,1,1,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,1,2,2],[1,1,1,1,1,1,1,1,1,1,2],[]] (.cons t33 (.cons t32 (.cons t0 .nil))) (by decide)

theorem t51 : ((([1,1,1,1,1,1,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,2,2],[1,1,1,1,2,3,3],[1,1,2],[1,1,1,1,1,1,1,2,3]] (.cons t35 (.cons t38 (.cons t2 (.cons t34 .nil)))) (by decide)

theorem t52 : ((([1,1,1,1,1,2,2,2,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2],[1,1,1,1,1,1,2,2,2],[1,1,2]] (.cons t37 (.cons t35 (.cons t2 .nil))) (by decide)

theorem t53 : ((([1,1,1,1,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,2,2,2,2]] (.cons t0 (.cons t37 .nil)) (by decide)

theorem t54 : ((([1,1,1,1,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,4],[1,1,1,1,2,2,2,2],[1,1,1,2,2,2,3],[2]] (.cons t36 (.cons t37 (.cons t40 (.cons t1 .nil)))) (by decide)

theorem t55 : ((([1,1,1,1,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,4,4],[2,2],[1,1,1,1,2,3,3]] (.cons t39 (.cons t3 (.cons t38 .nil))) (by decide)

theorem t56 : ((([1,1,1,2,2,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4],[1,1,2,2],[1,1,1,1,2,3,3]] (.cons t42 (.cons t6 (.cons t38 .nil))) (by decide)

theorem t57 : ((([1,1,2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2,2,2,2,2],[1,1,1,1,2,2,2,2]] (.cons t0 (.cons t41 (.cons t37 .nil))) (by decide)

theorem t58 : ((([1,1,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4],[2],[1,1,1,2,2,2,3]] (.cons t42 (.cons t1 (.cons t40 .nil))) (by decide)

theorem t59 : ((([1,1,2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3],[1,1,2,2],[1,1,1,2,2,2,3]] (.cons t45 (.cons t6 (.cons t40 .nil))) (by decide)

theorem t60 : ((([1,1,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[4,4,4],[2,3,3]] (.cons t47 (.cons t16 .nil)) (by decide)

theorem t61 : ((([1,2,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,4,4],[1,1,3,3,4],[2,3,3]] (.cons t46 (.cons t43 (.cons t16 .nil))) (by decide)

theorem t62 : ((([2,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,2],[2],[1,1,2,2,2,4]] (.cons t44 (.cons t1 (.cons t42 .nil))) (by decide)

theorem t63 : ((([2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3],[2,2,4,4],[2,2]] (.cons t45 (.cons t46 (.cons t3 .nil))) (by decide)

theorem t64 : ((([2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,3,3,4],[1,1,2,2,2],[2,2,2,3,3]] (.cons t43 (.cons t13 (.cons t45 .nil))) (by decide)

theorem t65 : ((([2,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2],[2,2,2,3,3],[1,1,2,2,2]] (.cons t15 (.cons t45 (.cons t13 .nil))) (by decide)

theorem t66 : ((([1,1,1,1,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3],[1,1,2,2],[2,2,2]] (.cons t48 (.cons t6 (.cons t8 .nil))) (by decide)

theorem t67 : ((([2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2],[1,1,2,2,2]] (.cons t11 (.cons t13 .nil)) (by decide)

theorem t68 : ((([1,1,1,1,1,1,1,1,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,1,1,1,1,1,1,2,2,2]] (.cons t0 (.cons t50 .nil)) (by decide)

theorem t69 : ((([1,1,1,1,1,1,1,1,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2],[1,1,1,1,1,1,1,1,2,2,2],[1,1,1,1,1,1,2,3,3]] (.cons t3 (.cons t50 (.cons t51 .nil))) (by decide)

theorem t70 : ((([1,1,1,1,1,1,1,2,2,2,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,1,2,2,2],[1,1,1,1,1,2,2,2,3],[1,1,2]] (.cons t50 (.cons t52 (.cons t2 .nil))) (by decide)

theorem t71 : ((([1,1,1,1,1,1,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[],[1,1,1,1,1,1,1,1,2,2,2]] (.cons t53 (.cons t0 (.cons t50 .nil))) (by decide)

theorem t72 : ((([1,1,1,1,1,2,2,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,2,2,2,3],[1,1,1,1,1,1,2,3,3],[1,1,2,2],[1,1,1,1,2,2,2,4]] (.cons t52 (.cons t51 (.cons t6 (.cons t54 .nil)))) (by decide)

theorem t73 : ((([1,1,1,1,2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[]] (.cons t53 (.cons t0 .nil)) (by decide)

theorem t74 : ((([1,1,1,1,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,2,2,2,3],[1,1,1,1,2,2,2,4],[1,1,1,1,2,2,2,2,2],[2]] (.cons t52 (.cons t54 (.cons t53 (.cons t1 .nil)))) (by decide)

theorem t75 : ((([1,1,1,1,2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3],[1,1,1,1,1,1,2,3,3],[1,1,2,2],[1,1,1,1,2,2,2,2,2]] (.cons t59 (.cons t51 (.cons t6 (.cons t53 .nil)))) (by decide)

theorem t76 : ((([1,1,1,1,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4],[2,2],[1,1,1,1,2,2,2,4]] (.cons t55 (.cons t3 (.cons t54 .nil))) (by decide)

theorem t77 : ((([1,1,1,1,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,4,4,4],[1,1,1,1,2,4,4],[2,3,3]] (.cons t60 (.cons t55 (.cons t16 .nil))) (by decide)

theorem t78 : ((([1,1,1,2,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4],[1,2,3,4,4],[1,1,1,2,2,3,4],[2,3,3]] (.cons t55 (.cons t61 (.cons t56 (.cons t16 .nil)))) (by decide)

theorem t79 : ((([1,1,2,2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[],[1,1,2,2,2,2,2,2]] (.cons t53 (.cons t0 (.cons t57 .nil))) (by decide)

theorem t80 : ((([1,1,2,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,4],[1,1,2,2,2,2,4],[2],[1,1,2,2,2,2,2,2]] (.cons t54 (.cons t58 (.cons t1 (.cons t57 .nil)))) (by decide)

theorem t81 : ((([1,1,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4],[1,1,2,2,2,2,4],[2,2],[2,2,2,4,4]] (.cons t55 (.cons t58 (.cons t3 (.cons t63 .nil)))) (by decide)

theorem t82 : ((([1,1,2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,4],[2,2,3,3,4],[1,1,2,2,2],[1,1,2,2,2,3,3],[1,1,1,2,2,3,4]] (.cons t58 (.cons t64 (.cons t13 (.cons t59 (.cons t56 .nil))))) (by decide)

theorem t83 : ((([1,1,2,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2],[1,1,2,2,2,3,3],[2,3,3,3,3],[1,1,2,2,2]] (.cons t15 (.cons t59 (.cons t65 (.cons t13 .nil)))) (by decide)

theorem t84 : ((([1,1,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,4,4,4],[1,2,3,4,4],[2,2,2]] (.cons t60 (.cons t61 (.cons t8 .nil))) (by decide)

theorem t85 : ((([2,2,2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2,2,2,2,2,2]] (.cons t0 (.cons t57 .nil)) (by decide)

theorem t86 : ((([2,2,2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2],[1,1,2,2,2,3,3],[1,1,1,1,2,2]] (.cons t10 (.cons t59 (.cons t11 .nil))) (by decide)

theorem t87 : ((([2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2],[2,2,2,2,2,4],[2,2,2,4,4]] (.cons t3 (.cons t62 (.cons t63 .nil))) (by decide)

theorem t88 : ((([2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[2,2,3,3,4],[2,3,3,3,3],[1,2,3,4,4]] (.cons t6 (.cons t64 (.cons t65 (.cons t61 .nil)))) (by decide)

theorem t89 : ((([4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3]] (.cons t31 .nil) (by decide)

theorem t90 : ((([1,1,1,1,1,1,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[2,2,2],[1,1,1,1,2,3,3,3]] (.cons t6 (.cons t8 (.cons t66 .nil))) (by decide)

theorem t91 : ((([1,1,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2],[1,1,2,2,2],[2,2,2,3,3,3]] (.cons t11 (.cons t13 (.cons t67 .nil))) (by decide)

theorem t92 : ((([2,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2],[2,2,2,2,2]] (.cons t23 (.cons t28 .nil)) (by decide)

theorem t93 : ((([1,1,1,1,1,1,1,2,2,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,2,2,3,4],[1,1,2,2],[1,1,1,1,1,1,1,1,2,3,3],[1,1,1,1,1,1,1,2,2,2,3]] (.cons t72 (.cons t6 (.cons t69 (.cons t70 .nil)))) (by decide)

theorem t94 : ((([1,1,1,1,1,1,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,2,2,2,3],[1,1,1,1,2,2,2,2,4],[2],[1,1,1,1,1,1,2,2,2,2,2]] (.cons t70 (.cons t74 (.cons t1 (.cons t71 .nil)))) (by decide)

theorem t95 : ((([1,1,1,1,1,1,2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[1,1,1,1,1,1,2,2,2,2,2],[1,1,1,1,2,2,2,3,3]] (.cons t6 (.cons t71 (.cons t75 .nil))) (by decide)

theorem t96 : ((([1,1,1,1,1,2,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,2,2,3,4],[1,1,1,1,2,2,4,4],[2,3,3]] (.cons t72 (.cons t76 (.cons t16 .nil))) (by decide)

theorem t97 : ((([1,1,1,1,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,4,4],[2,2],[1,1,1,1,1,2,2,3,4]] (.cons t76 (.cons t3 (.cons t72 .nil))) (by decide)

theorem t98 : ((([1,1,1,1,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2],[1,1,2,4,4,4],[1,1,1,1,2,2,4,4],[1,1,1,1,4,4,4]] (.cons t8 (.cons t84 (.cons t76 (.cons t77 .nil)))) (by decide)

theorem t99 : ((([1,1,1,2,2,2,2,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2],[1,1,2,2,2,2,2,4],[1,1,1,1,2,2,2,2,4],[1,1,1,1,1,2,2,3,4]] (.cons t11 (.cons t80 (.cons t74 (.cons t72 .nil)))) (by decide)

theorem t100 : ((([1,1,2,2,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2],[1,1,1,1,2,2,2,2,4],[2],[1,1,2,2,2,2,2,4]] (.cons t10 (.cons t74 (.cons t1 (.cons t80 .nil)))) (by decide)

theorem t101 : ((([1,1,2,2,2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,3,3],[1,1,1,1,2,2],[1,1,1,1,1,1,2]] (.cons t86 (.cons t11 (.cons t10 .nil))) (by decide)

theorem t102 : ((([1,1,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2],[1,1,2,2,2,4,4],[1,1,2,2,2,2,2,4],[1,1,1,1,2,2,4,4]] (.cons t3 (.cons t81 (.cons t80 (.cons t76 .nil)))) (by decide)

theorem t103 : ((([1,1,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2],[1,1,2,2,2,4,4],[1,1,1,2,3,4,4],[2,3,3,4,4],[1,2,2,2,3]] (.cons t6 (.cons t81 (.cons t78 (.cons t88 (.cons t27 .nil))))) (by decide)

theorem t104 : ((([1,1,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[4,4,4,4],[2,3,3,3]] (.cons t89 (.cons t31 .nil)) (by decide)

theorem t105 : ((([1,2,2,2,2,2,2,2,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2],[1,1,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2]] (.cons t10 (.cons t79 (.cons t85 .nil))) (by decide)

theorem t106 : ((([1,2,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,4,4,4],[2,3,3,3],[2,3,3,4,4]] (.cons t84 (.cons t31 (.cons t88 .nil))) (by decide)

theorem t107 : ((([2,2,2,2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[1,1,2,2,2,2,2,2,2]] (.cons t0 (.cons t79 .nil)) (by decide)

theorem t108 : ((([2,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4,4],[2,2],[2,2,2,2,2,3,3]] (.cons t81 (.cons t3 (.cons t86 .nil))) (by decide)

theorem t109 : ((([2,2,2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,3,3,4],[1,1,1,1,2,2,2],[2,2,2,2,2,3,3]] (.cons t82 (.cons t21 (.cons t86 .nil))) (by decide)

theorem t110 : ((([2,2,2,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[1,1,2,2,2,2]] (.cons t21 (.cons t23 .nil)) (by decide)

theorem t111 : ((([2,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,4,4],[2,2,2],[1,1,2,4,4,4]] (.cons t87 (.cons t8 (.cons t84 .nil))) (by decide)

theorem t112 : ((([1,1,1,1,1,1,1,1,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2],[1,1,1,1,1,1,2,3,3,3],[1,1,2,2]] (.cons t8 (.cons t90 (.cons t6 .nil))) (by decide)

theorem t113 : ((([1,1,1,1,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2],[1,1,2,2,2],[1,1,2,2,2,3,3,3]] (.cons t11 (.cons t13 (.cons t91 .nil))) (by decide)

theorem t114 : ((([1,1,2,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,3],[2,3,3,3,3,3],[1,1,2,2,2,2],[2,2,2,2,2]] (.cons t91 (.cons t92 (.cons t23 (.cons t28 .nil)))) (by decide)

theorem t115 : ((([2,2,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,2],[1,1,2,2,2,3,3,3],[1,1,1,1,2,2,2]] (.cons t19 (.cons t91 (.cons t21 .nil))) (by decide)

theorem t116 : ((([1,1,1,1,1,1,1,2,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,2,2,3,4],[1,1,1,1,1,2,3,4,4],[2,3,3]] (.cons t93 (.cons t96 (.cons t16 .nil))) (by decide)

theorem t117 : ((([1,1,1,1,1,2,2,2,2,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2],[1,1,1,1,1,1,1,2,2,3,4],[1,1,1,2,2,2,2,3,4],[1,1,1,1,1,1,2,2,2,2,4]] (.cons t11 (.cons t93 (.cons t99 (.cons t94 .nil)))) (by decide)

theorem t118 : ((([1,1,1,1,2,2,2,2,2,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2],[1,1,2,2,2,2,2,3,3],[1,1,1,1,2,2]] (.cons t10 (.cons t101 (.cons t11 .nil))) (by decide)

theorem t119 : ((([1,1,1,1,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,4,4],[1,1,1,2,2,2,2,3,4],[2,2]] (.cons t97 (.cons t99 (.cons t3 .nil))) (by decide)

theorem t120 : ((([1,1,1,1,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4,4],[1,1,1,1,1,2,3,4,4],[2,2,2]] (.cons t98 (.cons t96 (.cons t8 .nil))) (by decide)

theorem t121 : ((([1,1,1,1,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,2,3,4,4],[1,1,2,3,3,4,4],[1,1,2,2],[1,2,2,2,3]] (.cons t96 (.cons t103 (.cons t6 (.cons t27 .nil)))) (by decide)

theorem t122 : ((([1,1,2,2,2,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,2,4],[2],[1,2,2,2,2,2,2,2,3]] (.cons t100 (.cons t1 (.cons t105 .nil))) (by decide)

theorem t123 : ((([1,1,2,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,4,4],[2,2],[2,2,2,2,2,4,4],[1,1,2,2,2,2,2,2,4]] (.cons t97 (.cons t3 (.cons t108 (.cons t100 .nil)))) (by decide)

theorem t124 : ((([1,1,2,2,2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,2,4],[1,1,1,2,2,2,2,3,4],[1,1,1,1,2,2,2],[2,2,2,2,3,3,4]] (.cons t100 (.cons t99 (.cons t21 (.cons t109 .nil)))) (by decide)

theorem t125 : ((([1,1,2,2,2,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[2,2,2,3,3,3,3],[1,1,2,2,2,2]] (.cons t21 (.cons t110 (.cons t23 .nil))) (by decide)

theorem t126 : ((([1,1,2,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4,4],[2,2,2],[1,1,2,2,2,2,4,4],[2,2,2,4,4,4]] (.cons t98 (.cons t8 (.cons t102 (.cons t111 .nil)))) (by decide)

theorem t127 : ((([1,1,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,4,4],[2,2,2,2],[1,1,4,4,4,4]] (.cons t103 (.cons t15 (.cons t104 .nil))) (by decide)

theorem t128 : ((([1,1,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,4,4],[1,2,3,4,4,4],[1,1,2,2,2]] (.cons t103 (.cons t106 (.cons t13 .nil))) (by decide)

theorem t129 : ((([2,2,2,2,2,2,2,2,2,2] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[],[2,2,2,2,2,2,2,2,2]] (.cons t0 (.cons t107 .nil)) (by decide)

theorem t130 : ((([2,2,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3,3,3],[1,1,2,3,3,4,4],[1,1,2,2],[2,2,2,2,2,4,4]] (.cons t110 (.cons t103 (.cons t6 (.cons t108 .nil)))) (by decide)

theorem t131 : ((([2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2],[1,1,2,3,3,3],[1,2,3,4,4,4]] (.cons t15 (.cons t48 (.cons t106 .nil))) (by decide)

theorem t132 : ((([2,3,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3,3,3],[1,1,2,2,2,2,2],[2,2,2,2,2,2]] (.cons t110 (.cons t41 (.cons t44 .nil))) (by decide)

theorem t133 : ((([4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3]] (.cons t65 .nil) (by decide)

theorem t134 : ((([1,1,1,1,1,1,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2],[1,1,1,1,2,2,2,3,3,3],[1,1,1,1,2,2]] (.cons t13 (.cons t113 (.cons t11 .nil))) (by decide)

theorem t135 : ((([1,1,2,2,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,3,3,3],[1,1,1,1,1,1,2,2],[1,1,1,1,2,2,2]] (.cons t115 (.cons t19 (.cons t21 .nil))) (by decide)

theorem t136 : ((([2,2,2,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2],[1,1,2,3,3,3,3,3]] (.cons t37 (.cons t114 .nil)) (by decide)

theorem t137 : ((([1,1,1,1,1,1,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,2,3,4,4],[1,1,2,2],[1,2,2,2,3],[1,1,1,1,2,3,3,4,4]] (.cons t116 (.cons t6 (.cons t27 (.cons t121 .nil)))) (by decide)

theorem t138 : ((([1,1,1,1,1,2,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3],[1,1,1,1,2,2,4,4,4],[1,1,1,1,2,3,3,4,4]] (.cons t31 (.cons t120 (.cons t121 .nil))) (by decide)

theorem t139 : ((([1,1,1,1,2,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2,3,3],[1,1,1,1,1,2,2,2,2,3,4],[1,1,2,2,2,2,2,4,4],[2,2]] (.cons t118 (.cons t117 (.cons t123 (.cons t3 .nil)))) (by decide)

theorem t140 : ((([1,1,1,1,2,2,2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,3,3,4],[1,1,1,1,1,2,2,2,2,3,4],[1,1,1,1,2,2,2]] (.cons t124 (.cons t117 (.cons t21 .nil))) (by decide)

theorem t141 : ((([1,1,1,1,2,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,4,4,4],[2,2,2],[1,1,1,1,2,2,2,2,4,4]] (.cons t120 (.cons t8 (.cons t119 .nil))) (by decide)

theorem t142 : ((([1,1,1,1,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,3,3,4,4],[1,1,3,3,4,4,4],[1,1,2,2,2]] (.cons t121 (.cons t128 (.cons t13 .nil))) (by decide)

theorem t143 : ((([1,1,2,2,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,3,3],[1,1,1,1,2,2,4,4,4],[1,1,2,2,2,2,3,3,4],[1,1,2,2,2,4,4,4]] (.cons t38 (.cons t120 (.cons t124 (.cons t126 .nil)))) (by decide)

theorem t144 : ((([1,1,2,2,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,3,3],[1,1,2,2,2,2,3,3,4],[1,1,1,1,2,3,3,4,4],[1,1,2,2],[2,2,2,3,3,4,4]] (.cons t125 (.cons t124 (.cons t121 (.cons t6 (.cons t130 .nil))))) (by decide)

theorem t145 : ((([1,1,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4,4,4],[2,2,2,2],[1,1,2,4,4,4,4]] (.cons t126 (.cons t15 (.cons t127 .nil))) (by decide)

theorem t146 : ((([1,1,2,3,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2],[2,2,2,2,2,2],[2,3,3,3,3,3,3]] (.cons t41 (.cons t44 (.cons t132 .nil))) (by decide)

theorem t147 : ((([1,1,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[4,4,4,4,4],[1,1,2,4,4,4,4],[2,3,3,3,3]] (.cons t133 (.cons t127 (.cons t65 .nil))) (by decide)

theorem t148 : ((([1,2,2,2,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3],[2,2,2,3,3,4,4],[1,1,2,2,2,4,4,4]] (.cons t48 (.cons t130 (.cons t126 .nil))) (by decide)

theorem t149 : ((([1,2,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3],[1,1,2,4,4,4,4],[2,2,4,4,4,4],[1,1,3,3,4,4,4]] (.cons t65 (.cons t127 (.cons t131 (.cons t128 .nil)))) (by decide)

theorem t150 : ((([2,2,2,2,2,2,2,2,2,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2],[1,1,2,2,2,2,2,2,2,4],[2,2,2,2,2,2,2,2,2,2]] (.cons t1 (.cons t122 (.cons t129 .nil))) (by decide)

theorem t151 : ((([2,2,2,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,2,3],[1,1,2,2,2,2,2,4,4]] (.cons t34 (.cons t123 .nil)) (by decide)

theorem t152 : ((([2,2,2,2,2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,3,3,4],[1,1,1,1,1,1,2,2,2],[1,1,1,1,1,1,1,2,3]] (.cons t124 (.cons t35 (.cons t34 .nil))) (by decide)

theorem t153 : ((([2,2,2,2,2,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2],[1,1,1,1,1,1,2,2,2]] (.cons t37 (.cons t35 .nil)) (by decide)

theorem t154 : ((([2,2,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,3,3,4,4,4],[2,2,2,3,3,4,4],[1,1,2,2,2]] (.cons t128 (.cons t130 (.cons t13 .nil))) (by decide)

theorem t155 : ((([1,1,1,1,2,2,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,3,3,3],[1,1,1,1,2,2,2],[1,1,1,1,1,1,2,2]] (.cons t135 (.cons t21 (.cons t19 .nil))) (by decide)

theorem t156 : ((([2,2,2,2,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,1,2,2],[1,1,1,1,1,1,2,2,2]] (.cons t33 (.cons t35 .nil)) (by decide)

theorem t157 : ((([1,1,1,1,1,1,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2],[1,1,1,1,1,1,2,3,3,4,4],[1,1,1,1,3,3,4,4,4]] (.cons t13 (.cons t137 (.cons t142 .nil))) (by decide)

theorem t158 : ((([1,1,1,1,2,2,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,4,4,4],[2,2,2],[1,1,1,1,2,3,3]] (.cons t141 (.cons t8 (.cons t38 .nil))) (by decide)

theorem t159 : ((([1,1,1,1,2,2,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,4,4],[1,1,1,1,1,1,2,3,3,4,4],[1,1,1,2,2,2,3],[1,1,1,1,2,3,3]] (.cons t144 (.cons t137 (.cons t40 (.cons t38 .nil)))) (by decide)

theorem t160 : ((([1,1,1,1,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,4,4,4,4],[2,2,2,2],[1,1,1,1,2,2,2,4,4,4],[1,1,1,1,1,2,3,4,4,4]] (.cons t145 (.cons t15 (.cons t141 (.cons t138 .nil)))) (by decide)

theorem t161 : ((([1,1,1,1,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3],[1,1,4,4,4,4,4]] (.cons t65 (.cons t147 .nil)) (by decide)

theorem t162 : ((([1,1,1,2,2,2,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,4,4],[1,1,1,1,2,2,2,4,4,4],[1,1,2,3,3,3]] (.cons t144 (.cons t141 (.cons t48 .nil))) (by decide)

theorem t163 : ((([1,1,1,2,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,3,3,4,4,4],[2,3,3,3,3],[1,1,2,2,4,4,4,4]] (.cons t142 (.cons t65 (.cons t145 .nil))) (by decide)

theorem t164 : ((([1,1,2,2,2,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2,4,4],[2,2],[1,1,1,1,1,1,1,2,3],[2,2,2,2,2,2,2,4,4]] (.cons t139 (.cons t3 (.cons t34 (.cons t151 .nil)))) (by decide)

theorem t165 : ((([1,1,2,2,2,2,2,2,3,3,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,2,2],[2,2,2,2,2,2,3,3,4],[1,1,1,1,2,2,2,2,3,3,4],[1,1,1,1,1,1,1,2,3]] (.cons t35 (.cons t152 (.cons t140 (.cons t34 .nil)))) (by decide)

theorem t166 : ((([1,1,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,4,4,4,4],[2,2,2,2],[1,1,2,2,2,3,3,4,4]] (.cons t145 (.cons t15 (.cons t144 .nil))) (by decide)

theorem t167 : ((([1,1,2,2,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,3,3,4,4,4],[1,1,2,2,2],[1,2,2,2,3,4,4,4],[1,1,2,2,2,3,3,4,4]] (.cons t142 (.cons t13 (.cons t148 (.cons t144 .nil)))) (by decide)

theorem t168 : ((([2,2,2,2,2,2,2,2,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,2,2,2,2,4],[2,2],[2,2,2,2,2,2,2,4,4]] (.cons t150 (.cons t3 (.cons t151 .nil))) (by decide)

theorem t169 : ((([2,2,2,2,2,2,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,3,3],[1,1,2,2,2,2,4,4,4]] (.cons t51 (.cons t143 .nil)) (by decide)

theorem t170 : ((([2,2,2,2,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,3,3],[2,2,2,2,2,3,3,3,3],[1,1,2,2,2,3,3,4,4]] (.cons t51 (.cons t153 (.cons t144 .nil))) (by decide)

theorem t171 : ((([2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,2,2,3,4,4,4],[1,1,2,2,4,4,4,4],[2,2,2,2]] (.cons t148 (.cons t145 (.cons t15 .nil))) (by decide)

theorem t172 : ((([2,2,2,3,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,2],[1,1,1,1,2,2,2,2,2]] (.cons t57 (.cons t53 .nil)) (by decide)

theorem t173 : ((([2,2,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3,3],[1,1,4,4,4,4,4]] (.cons t83 (.cons t147 .nil)) (by decide)

theorem t174 : ((([2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,4,4,4],[1,2,3,4,4,4,4],[1,1,2,3,3,3,3],[1,1,2,2,2,2]] (.cons t154 (.cons t149 (.cons t83 (.cons t23 .nil)))) (by decide)

theorem t175 : ((([3,3,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,4,4,4],[1,1,1,1,2,2,2],[2,2,2,2,2,3,3]] (.cons t154 (.cons t21 (.cons t86 .nil))) (by decide)

theorem t176 : ((([4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3,3],[2,2,2,2,2,2]] (.cons t92 (.cons t44 .nil)) (by decide)

theorem t177 : ((([1,1,2,2,2,2,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2,3,3,3],[1,1,1,1,1,1,1,1,2,2],[2,2,2,2,2,2,2,3,3,3]] (.cons t155 (.cons t33 (.cons t156 .nil))) (by decide)

theorem t178 : ((([2,2,2,2,2,3,3,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[2,2,2,2,2,2,2,3,3,3]] (.cons t53 (.cons t156 .nil)) (by decide)

theorem t179 : ((([1,1,1,1,1,2,2,2,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3],[1,1,1,1,2,2,2,2,4,4,4],[1,1,1,1,2,2,2,3,3,4,4]] (.cons t48 (.cons t158 (.cons t159 .nil))) (by decide)

theorem t180 : ((([1,1,1,1,1,2,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3],[1,1,1,1,2,2,4,4,4,4],[1,1,1,1,1,1,3,3,4,4,4]] (.cons t65 (.cons t160 (.cons t157 .nil))) (by decide)

theorem t181 : ((([1,1,1,1,2,2,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,2,2,2,3,4,4,4],[1,1,1,1,2,2,2,2,4,4,4],[1,1,2,2,2],[1,1,1,1,2,2,2,3,3,4,4],[1,1,1,1,1,1,3,3,4,4,4]] (.cons t162 (.cons t158 (.cons t13 (.cons t159 (.cons t157 .nil))))) (by decide)

theorem t182 : ((([1,1,1,1,2,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2],[1,1,1,1,2,2,4,4,4,4],[1,1,1,1,4,4,4,4,4]] (.cons t28 (.cons t160 (.cons t161 .nil))) (by decide)

theorem t183 : ((([1,1,2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,2,2,2,3,4,4,4],[2,2,2,2],[1,1,2,2,2,4,4,4,4]] (.cons t162 (.cons t15 (.cons t166 .nil))) (by decide)

theorem t184 : ((([1,1,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,2,3,4,4,4,4],[1,1,2,2,2,4,4,4,4],[1,1,2,2,3,3,4,4,4],[2,3,3,4,4,4,4],[1,1,2,2,2,2]] (.cons t163 (.cons t166 (.cons t167 (.cons t174 (.cons t23 .nil))))) (by decide)

theorem t185 : ((([1,1,3,3,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[3,3,3,3,4,4,4],[2,2,2,2,2,3,3],[1,1,2,2,3,3,4,4,4]] (.cons t21 (.cons t175 (.cons t86 (.cons t167 .nil)))) (by decide)

theorem t186 : ((([1,1,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[4,4,4,4,4,4],[2,2,2,2,2,2],[2,3,3,3,3,3]] (.cons t176 (.cons t44 (.cons t92 .nil))) (by decide)

theorem t187 : ((([1,2,2,2,2,2,2,2,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,2,3,3,4],[1,1,2,2,2,2,2,2,2,4,4],[1,1,1,1,1,1,2,3,3],[2,2,2,2,2,2,2,2,4,4]] (.cons t165 (.cons t164 (.cons t51 (.cons t168 .nil)))) (by decide)

theorem t188 : ((([1,2,2,2,2,2,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,2,2,2,3,4,4,4],[2,2,2,2,2,3,3,4,4],[2,2,2,2,2,2,4,4,4],[1,1,1,1,2,3,3,3]] (.cons t162 (.cons t170 (.cons t169 (.cons t66 .nil)))) (by decide)

theorem t189 : ((([1,2,2,2,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3,3],[1,1,2,2,3,3,4,4,4],[1,1,2,2,2,4,4,4,4],[2,2,2,2,4,4,4,4]] (.cons t83 (.cons t167 (.cons t166 (.cons t171 .nil)))) (by decide)

theorem t190 : ((([1,2,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3,3],[2,3,3,4,4,4,4],[2,2,4,4,4,4,4]] (.cons t92 (.cons t174 (.cons t173 .nil))) (by decide)

theorem t191 : ((([2,2,2,2,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,3,3],[2,2,2,2,2,2,4,4,4],[1,1,2,2,2],[1,1,2,2,3,3,4,4,4]] (.cons t75 (.cons t169 (.cons t13 (.cons t167 .nil)))) (by decide)

theorem t192 : ((([2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,3],[2,2,2,2,4,4,4,4],[2,3,3,4,4,4,4]] (.cons t91 (.cons t171 (.cons t174 .nil))) (by decide)

theorem t193 : ((([2,2,2,2,2,2,2,2,2,3,3,3] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,2,2,3,3,3],[1,1,1,1,1,1,1,1,1,1,2,2]] (.cons t177 (.cons t49 .nil)) (by decide)

theorem t194 : ((([1,1,1,1,2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,3,3,3],[1,1,2,2,2,2,4,4,4,4],[1,1,1,1,1,2,2,2,3,4,4,4],[2,2,2,2]] (.cons t66 (.cons t183 (.cons t179 (.cons t15 .nil)))) (by decide)

theorem t195 : ((([1,1,1,1,2,2,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4,4,4,4],[2,2,2,2,2],[1,1,2,3,3,3,3]] (.cons t182 (.cons t28 (.cons t83 .nil))) (by decide)

theorem t196 : ((([1,1,1,1,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,3,3,4,4,4],[1,1,2,3,3,4,4,4,4],[1,1,1,1,1,2,3,4,4,4,4],[1,1,2,2,2,2]] (.cons t181 (.cons t184 (.cons t180 (.cons t23 .nil)))) (by decide)

theorem t197 : ((([1,1,1,1,3,3,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[2,2,2,2,2,3,3],[1,1,1,1,2,2,3,3,4,4,4],[1,1,3,3,3,3,4,4,4]] (.cons t21 (.cons t86 (.cons t181 (.cons t185 .nil)))) (by decide)

theorem t198 : ((([1,1,1,1,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4,4,4,4],[1,1,4,4,4,4,4,4],[2,2,2,2,2,2]] (.cons t182 (.cons t186 (.cons t44 .nil))) (by decide)

theorem t199 : ((([1,1,1,2,2,2,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3,3],[1,1,2,2,2,2,4,4,4,4],[1,1,1,1,2,2,3,3,4,4,4]] (.cons t83 (.cons t183 (.cons t181 .nil))) (by decide)

theorem t200 : ((([1,1,2,2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,4,4,4,4],[2,2,2,2],[1,2,2,2,2,2,3,4,4,4]] (.cons t183 (.cons t15 (.cons t188 .nil))) (by decide)

theorem t201 : ((([1,1,2,2,2,2,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,2,2,2,2,3,4,4,4],[1,1,2,2,2],[1,1,1,1,2,2,3,3,4,4,4],[1,1,1,1,2,2,2,3,3]] (.cons t188 (.cons t13 (.cons t181 (.cons t75 .nil)))) (by decide)

theorem t202 : ((([1,1,2,2,2,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4,4,4,4],[1,1,2,2,2,2,4,4,4,4],[2,2,2,2,2],[1,2,2,2,3,4,4,4,4]] (.cons t182 (.cons t183 (.cons t28 (.cons t189 .nil)))) (by decide)

theorem t203 : ((([1,1,2,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,4,4,4,4],[1,1,4,4,4,4,4,4],[2,2,2,2,2,2]] (.cons t184 (.cons t186 (.cons t44 .nil))) (by decide)

theorem t204 : ((([1,2,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,3,3,3,3,4,4,4],[1,1,2,3,3,4,4,4,4],[2,2,2,3,3,3,3],[2,2,3,3,4,4,4,4]] (.cons t185 (.cons t184 (.cons t110 (.cons t192 .nil)))) (by decide)

theorem t205 : ((([2,2,2,2,2,2,2,3,3,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,1,2,3,3],[1,2,2,2,2,2,2,2,3,4,4],[1,1,1,1,1,1,1,2,2,2,3]] (.cons t69 (.cons t187 (.cons t70 .nil))) (by decide)

theorem t206 : ((([2,2,2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,4,4,4,4],[2,2,2,2],[1,2,2,2,2,2,3,4,4,4]] (.cons t183 (.cons t15 (.cons t188 .nil))) (by decide)

theorem t207 : ((([2,2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,2,2,3,4,4,4,4],[2,2,2,2,3,3,4,4,4],[1,1,2,2,2,2],[1,1,2,3,3,4,4,4,4]] (.cons t189 (.cons t191 (.cons t23 (.cons t184 .nil)))) (by decide)

theorem t208 : ((([2,2,3,3,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,3,3],[1,1,3,3,3,3,4,4,4],[2,2,2,2,3,3,4,4,4],[1,1,1,1,2,2,2]] (.cons t101 (.cons t185 (.cons t191 (.cons t21 .nil)))) (by decide)

theorem t209 : ((([2,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,4,4,4,4],[1,1,2,3,3,3,3,3],[1,2,3,4,4,4,4,4]] (.cons t192 (.cons t114 (.cons t190 .nil))) (by decide)

theorem t210 : ((([1,1,1,1,2,2,2,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2],[1,1,1,1,2,2,4,4,4,4,4],[1,1,1,1,2,2,2,2,4,4,4,4]] (.cons t28 (.cons t195 (.cons t194 .nil))) (by decide)

theorem t211 : ((([1,1,1,1,2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,2,2,2,3,4,4,4,4],[1,1,1,1,2,2,2,2,4,4,4,4],[1,1,1,1,2,3,3,4,4,4,4],[1,1,2,2,2,3,3,3]] (.cons t199 (.cons t194 (.cons t196 (.cons t91 .nil)))) (by decide)

theorem t212 : ((([1,1,1,1,2,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,4,4,4,4,4,4],[1,1,1,1,2,2,4,4,4,4,4],[2,2,2,2,2,2]] (.cons t198 (.cons t195 (.cons t44 .nil))) (by decide)

theorem t213 : ((([1,1,2,2,2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,2,4,4,4,4],[1,1,1,1,2,2,2,2,4,4,4,4],[1,1,1,1,1,1,2,3,3,3],[2,2,2,2]] (.cons t200 (.cons t194 (.cons t90 (.cons t15 .nil)))) (by decide)

theorem t214 : ((([1,1,2,2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,2,2,2,3,4,4,4,4],[1,1,2,2,2,2,2,4,4,4,4],[1,1,2,2,2,2,3,3,4,4,4],[2,2,2,3,3,4,4,4,4],[1,1,2,2,2,2]] (.cons t199 (.cons t200 (.cons t201 (.cons t207 (.cons t23 .nil))))) (by decide)

theorem t215 : ((([1,1,2,2,3,3,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,3,3,4,4,4],[1,1,1,1,3,3,3,3,4,4,4],[1,1,2,2,2,2,2,3,3],[1,1,2,2,2,2,3,3,4,4,4],[1,1,1,1,2,2,2]] (.cons t208 (.cons t197 (.cons t101 (.cons t201 (.cons t21 .nil))))) (by decide)

theorem t216 : ((([1,1,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,3,3,3],[1,1,1,1,2,2,2,2],[1,2,3,3,3,4,4,4,4]] (.cons t115 (.cons t37 (.cons t204 .nil))) (by decide)

theorem t217 : ((([1,2,2,2,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3,4,4,4,4],[1,1,2,2,2,4,4,4,4,4],[1,1,2,3,3,3,3,3]] (.cons t207 (.cons t202 (.cons t114 .nil))) (by decide)

theorem t218 : ((([1,2,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,3,3,3,4,4,4,4],[2,3,3,3,3,3,3],[1,1,2,4,4,4,4,4,4],[2,3,3,4,4,4,4,4]] (.cons t204 (.cons t132 (.cons t203 (.cons t209 .nil)))) (by decide)

theorem t219 : ((([2,2,2,2,2,2,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,2,2,2,3,3],[1,1,2,2,2,2,3,3,4,4,4],[2,2,2,2,2,2,2,3,3,4,4]] (.cons t95 (.cons t201 (.cons t205 .nil))) (by decide)

theorem t220 : ((([2,2,2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3,4,4,4,4],[2,2,2,2,2,2,4,4,4,4],[1,1,2,2,2,2],[1,1,1,1,2,2,2,3,3,3]] (.cons t207 (.cons t206 (.cons t23 (.cons t113 .nil)))) (by decide)

theorem t221 : ((([2,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,3,3],[2,2,3,3,3,3,4,4,4],[1,1,1,1,2,2,2,2],[1,2,3,3,3,4,4,4,4]] (.cons t125 (.cons t208 (.cons t37 (.cons t204 .nil)))) (by decide)

theorem t222 : ((([1,1,1,1,2,2,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,2],[1,1,1,1,2,4,4,4,4,4,4],[1,1,2,3,3,3,3,3]] (.cons t44 (.cons t212 (.cons t114 .nil))) (by decide)

theorem t223 : ((([1,1,1,1,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,3,3,3,3,4,4,4,4],[2,2,2,2,2,3,3,3],[1,1,1,1,2,2,3,3,4,4,4,4],[1,1,1,1,2,2,2,2]] (.cons t216 (.cons t115 (.cons t211 (.cons t37 .nil)))) (by decide)

theorem t224 : ((([1,1,1,2,2,2,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,2,2,3,4,4,4,4,4],[1,1,1,1,2,2,3,3,4,4,4,4],[1,1,2,3,3,3,3,3],[1,1,1,1,2,2,2,4,4,4,4,4]] (.cons t217 (.cons t211 (.cons t114 (.cons t210 .nil)))) (by decide)

theorem t225 : ((([1,1,2,2,2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,3,3,4,4,4,4],[1,1,2,2,2,3,3,4,4,4,4],[1,1,2,2,2,2,2,2,4,4,4,4],[1,1,1,1,2,2,2,3,3,3],[1,1,2,2,2,2]] (.cons t211 (.cons t214 (.cons t213 (.cons t113 (.cons t23 .nil))))) (by decide)

theorem t226 : ((([1,1,2,2,2,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,4,4,4,4,4,4],[1,2,2,2,3,4,4,4,4,4],[2,2,2,2,2,2]] (.cons t212 (.cons t217 (.cons t44 .nil))) (by decide)

theorem t227 : ((([1,1,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,3,4,4,4,4,4,4],[2,2,2,3,3,3,3,3]] (.cons t218 (.cons t136 .nil)) (by decide)

theorem t228 : ((([1,2,2,2,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,3,3,4,4,4,4],[1,1,2,2,3,3,3,3,4,4,4],[2,2,2,2,3,3,4,4,4,4],[1,1,2,2,2,3,3,3,3]] (.cons t214 (.cons t215 (.cons t220 (.cons t125 .nil)))) (by decide)

theorem t229 : ((([1,2,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3,3,3,3],[1,2,2,2,3,4,4,4,4,4],[2,3,3,3,3,4,4,4,4]] (.cons t136 (.cons t217 (.cons t221 .nil))) (by decide)

theorem t230 : ((([2,2,2,2,2,2,2,2,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2],[1,1,2,2,2,2,2,2,4,4,4,4],[1,1,1,1,1,1,1,1,2,3,3,3]] (.cons t15 (.cons t213 (.cons t112 .nil))) (by decide)

theorem t231 : ((([2,2,2,2,3,3,3,3,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2],[2,2,2,2,2,2,3,3,4,4,4],[1,1,2,2,3,3,3,3,4,4,4],[1,1,1,1,2,2,2,2,2,3,3]] (.cons t21 (.cons t219 (.cons t215 (.cons t118 .nil)))) (by decide)

theorem t232 : ((([2,2,2,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,3,3,4,4,4,4],[1,2,2,2,3,4,4,4,4,4],[1,1,2,2,2,2,2]] (.cons t220 (.cons t217 (.cons t41 .nil))) (by decide)

theorem t233 : ((([2,2,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,3,3,4,4,4,4],[1,1,1,1,2,2,2,2],[1,1,2,2,2,2,2,3,3,3],[2,3,3,3,3,4,4,4,4]] (.cons t220 (.cons t37 (.cons t135 (.cons t221 .nil)))) (by decide)

theorem t234 : ((([1,1,1,1,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,4,4,4,4,4,4],[1,1,3,3,4,4,4,4,4,4],[2,2,2,3,3,3,3,3]] (.cons t222 (.cons t227 (.cons t136 .nil))) (by decide)

theorem t235 : ((([1,1,1,2,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,3,3,3,3],[1,1,1,1,3,3,3,3,4,4,4,4],[1,2,3,3,3,4,4,4,4,4],[1,1,1,2,2,2,3,4,4,4,4,4]] (.cons t136 (.cons t223 (.cons t229 (.cons t224 .nil)))) (by decide)

theorem t236 : ((([1,1,2,2,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2,3,3,4,4,4,4],[1,1,1,1,2,2,2,2],[1,1,1,1,3,3,3,3,4,4,4,4],[1,2,2,2,3,3,3,4,4,4,4],[1,1,2,2,2,2,2,3,3,3]] (.cons t225 (.cons t37 (.cons t223 (.cons t228 (.cons t135 .nil))))) (by decide)

theorem t237 : ((([1,1,2,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4,4,4,4,4,4],[1,1,2,2,2,2,2,2],[1,2,3,3,3,4,4,4,4,4],[1,1,3,3,4,4,4,4,4,4]] (.cons t226 (.cons t57 (.cons t229 (.cons t227 .nil)))) (by decide)

theorem t238 : ((([1,1,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[1,2,3,3,3,4,4,4,4,4],[2,2,2,2,2,3,3,3,3]] (.cons t53 (.cons t229 (.cons t153 .nil))) (by decide)

theorem t239 : ((([1,2,2,2,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4,4,4,4,4,4],[1,2,2,2,3,3,3,4,4,4,4],[2,2,2,3,3,4,4,4,4,4],[1,1,2,3,3,3,3,3,3]] (.cons t226 (.cons t228 (.cons t232 (.cons t146 .nil)))) (by decide)

theorem t240 : ((([2,2,2,2,2,2,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,2],[1,1,1,1,1,1,2,2,2,3,3,3],[2,2,2,2,2,2,2,2,4,4,4,4],[1,1,2,2,2,2,3,3,4,4,4,4]] (.cons t23 (.cons t134 (.cons t230 (.cons t225 .nil)))) (by decide)

theorem t241 : ((([2,2,2,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,3,3,3,3,4,4,4],[1,1,1,1,2,2,2,2],[1,2,2,2,3,3,3,4,4,4,4]] (.cons t231 (.cons t37 (.cons t228 .nil))) (by decide)

theorem t242 : ((([2,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,3,3,3,4,4,4,4,4],[2,2,3,3,3,3,4,4,4,4],[2,2,2,3,3,4,4,4,4,4],[1,1,1,1,2,2,2,2,2]] (.cons t229 (.cons t233 (.cons t232 (.cons t53 .nil)))) (by decide)

theorem t243 : ((([3,3,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,3,3,4,4,4,4],[2,2,2,2,2,2,2,3,3,3]] (.cons t233 (.cons t156 .nil)) (by decide)

theorem t244 : ((([1,1,2,2,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,2,2,3,4,4,4,4,4,4],[1,1,1,2,3,3,3,4,4,4,4,4],[1,1,2,2,2,2,2,2]] (.cons t239 (.cons t235 (.cons t57 .nil))) (by decide)

theorem t245 : ((([1,1,2,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[1,1,3,3,3,3,4,4,4,4,4],[1,1,2,2,3,3,3,3,4,4,4,4],[1,1,1,2,3,3,3,4,4,4,4,4]] (.cons t53 (.cons t238 (.cons t236 (.cons t235 .nil)))) (by decide)

theorem t246 : ((([1,1,3,3,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,2,2,2,2,3,3,3],[3,3,3,3,3,3,4,4,4,4],[1,1,2,2,3,3,3,3,4,4,4,4]] (.cons t156 (.cons t243 (.cons t236 .nil))) (by decide)

theorem t247 : ((([1,2,3,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3,4,4,4,4,4],[2,2,2,3,3,3,3,3,3],[1,2,2,2,3,4,4,4,4,4,4],[1,1,3,3,3,3,4,4,4,4,4]] (.cons t242 (.cons t172 (.cons t239 (.cons t238 .nil)))) (by decide)

theorem t248 : ((([2,2,2,2,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,3,3,3,3,4,4,4,4],[2,2,2,2,2,2,3,3,4,4,4,4],[1,1,1,1,2,2,2,2,2,3,3,3]] (.cons t236 (.cons t240 (.cons t155 .nil))) (by decide)

theorem t249 : ((([2,2,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,2,2,2,2,2],[2,2,2,3,3,3,3,4,4,4,4],[1,1,3,3,3,3,4,4,4,4,4]] (.cons t53 (.cons t241 (.cons t238 .nil))) (by decide)

theorem t250 : ((([1,1,3,3,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,3,3,4,4,4,4,4,4],[1,2,3,3,3,4,4,4,4,4,4],[1,1,2,3,3,3,3,4,4,4,4,4],[1,1,1,1,2,2,2,2,2,2]] (.cons t244 (.cons t247 (.cons t245 (.cons t73 .nil)))) (by decide)

theorem t251 : ((([1,2,3,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,3,3,4,4,4,4,4],[2,2,2,2,2,3,3,3,3,3],[1,1,3,3,3,3,3,3,4,4,4,4],[2,2,3,3,3,3,4,4,4,4,4]] (.cons t245 (.cons t178 (.cons t246 (.cons t249 .nil)))) (by decide)

theorem t252 : ((([2,2,2,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,3,3,4,4,4,4,4],[2,2,2,2,3,3,3,3,4,4,4,4],[1,1,1,1,2,2,2,2,2]] (.cons t249 (.cons t248 (.cons t53 .nil))) (by decide)

theorem t253 : ((([2,2,3,3,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,3,3,3,3,3,3,4,4,4,4],[1,1,2,2,2,2,2,2,2,3,3,3],[2,2,2,2,3,3,3,3,4,4,4,4]] (.cons t246 (.cons t177 (.cons t248 .nil))) (by decide)

theorem t254 : ((([2,3,3,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,3,3,4,4,4,4,4],[1,2,3,3,3,4,4,4,4,4,4],[1,1,1,1,2,2,2,2,2,2]] (.cons t249 (.cons t247 (.cons t73 .nil))) (by decide)

theorem t255 : ((([2,2,3,3,3,3,4,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,3,3,3,3,4,4,4,4,4,4],[1,1,1,1,2,2,2,2,2,2],[1,2,3,3,3,3,3,4,4,4,4,4],[2,2,2,3,3,3,3,4,4,4,4,4]] (.cons t250 (.cons t73 (.cons t251 (.cons t252 .nil)))) (by decide)

theorem t256 : ((([2,3,3,3,3,3,3,4,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,2,3,3,3,3,3,4,4,4,4,4],[2,2,2,3,3,3,3,4,4,4,4,4],[1,1,1,1,1,1,2,2,2,2,2],[2,2,3,3,3,3,3,3,4,4,4,4]] (.cons t251 (.cons t252 (.cons t71 (.cons t253 .nil)))) (by decide)

theorem t257 : ((([3,3,3,3,3,3,3,3,4,4,4,4] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,1,1,1,1,1,1,2,2,2,2],[2,2,2,2,2,2,2,2,2,3,3,3],[2,2,3,3,3,3,3,3,4,4,4,4]] (.cons t68 (.cons t193 (.cons t253 .nil))) (by decide)

theorem t258 : ((([2,2,2,3,3,3,5,5,5,5,5,5] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,2,2,4,4,4,4,4,4],[1,1,1,1,2,2,4,4,4,4,4,4],[1,1,1,2,2,2,3,4,4,4,4,4]] (.cons t226 (.cons t222 (.cons t224 .nil))) (by decide)

theorem t259 : ((([2,2,2,3,4,4,5,5,5,5,5,5] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[1,1,2,3,3,4,4,4,4,4,4],[1,1,1,1,3,3,4,4,4,4,4,4],[2,2,2,3,3,3,5,5,5,5,5,5],[1,1,1,2,3,3,3,4,4,4,4,4]] (.cons t237 (.cons t234 (.cons t258 (.cons t235 .nil)))) (by decide)

theorem t260 : ((([2,2,3,4,4,4,5,5,5,5,5,5] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,2,3,4,4,5,5,5,5,5,5],[1,1,2,2,3,3,4,4,4,4,4,4],[1,2,3,3,3,4,4,4,4,4,4],[1,1,2,3,3,3,3,4,4,4,4,4]] (.cons t259 (.cons t244 (.cons t247 (.cons t245 .nil)))) (by decide)

theorem t261 : ((([2,3,4,4,4,4,5,5,5,5,5,5] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,4,4,4,5,5,5,5,5,5],[1,1,3,3,3,3,4,4,4,4,4,4],[2,3,3,3,3,4,4,4,4,4,4],[1,2,3,3,3,3,3,4,4,4,4,4]] (.cons t260 (.cons t250 (.cons t254 (.cons t251 .nil)))) (by decide)

theorem t262 : ((([3,4,4,4,4,4,5,5,5,5,5,5] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,2,3,3,3,3,4,4,4,4,4,4],[2,3,3,3,3,3,3,4,4,4,4,4],[2,3,4,4,4,4,5,5,5,5,5,5]] (.cons t255 (.cons t256 (.cons t261 .nil))) (by decide)

theorem t263 : ((([4,4,4,4,4,4,4,5,5,5,5,5] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[2,3,3,3,3,3,3,4,4,4,4,4],[3,3,3,3,3,3,3,3,4,4,4,4]] (.cons t256 (.cons t257 .nil)) (by decide)

theorem t264 : ((([5,5,5,5,5,5,6,6,6,6,6,6] : List ℕ)) : Multiset ℕ) ∈ PP :=
  step _ [[3,4,4,4,4,4,5,5,5,5,5,5],[4,4,4,4,4,4,4,5,5,5,5,5]] (.cons t262 (.cons t263 .nil)) (by decide)

end BdrSol

theorem solution : ¬ (type_of% @_root_.Arxiv.«2605.23213».version_B_P_positions) := by
  intro h
  have := (h BdrSol.PP BdrSol.PP_isP 12 (by norm_num) (↑([5,5,5,5,5,5,6,6,6,6,6,6] : List ℕ)) rfl
    (by intro p hp; simp at hp; omega)).1 BdrSol.t264
  revert this
  unfold oddCountAllowed oddCount
  simp
