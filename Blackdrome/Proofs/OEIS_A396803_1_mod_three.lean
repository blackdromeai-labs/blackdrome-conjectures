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
import Blackdrome.Statements.OEIS_A396803_1

namespace BdA
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

def H (R : Type) := ℕ → R

def D (f : H R) : H R := fun n => f (n + 1)

def mulF : ℕ → H R → H R → R
  | 0, f, g => f 0 * g 0
  | n + 1, f, g => mulF n (D f) g + mulF n f (D g)

instance : Add (H R) := ⟨fun f g n => f n + g n⟩
instance : Neg (H R) := ⟨fun f n => - f n⟩
instance : Zero (H R) := ⟨fun _ => (0:R)⟩
instance : One (H R) := ⟨fun n => if n = 0 then (1:R) else 0⟩
instance : Mul (H R) := ⟨fun f g n => mulF n f g⟩

@[ext] theorem H.ext {f g : H R} (h : ∀ n, f n = g n) : f = g := funext h

@[simp] theorem add_ap (f g : H R) (n) : (f + g) n = f n + g n := rfl
@[simp] theorem neg_ap (f : H R) (n) : (-f) n = - f n := rfl
@[simp] theorem zero_ap (n) : (0 : H R) n = 0 := rfl
theorem one_ap (n) : (1 : H R) n = if n = 0 then 1 else 0 := rfl
theorem mul_ap (f g : H R) (n) : (f * g) n = mulF n f g := rfl
@[simp] theorem D_ap (f : H R) (n) : D f n = f (n+1) := rfl

theorem D_add (f g : H R) : D (f + g) = D f + D g := rfl
theorem D_zero : D (0 : H R) = 0 := rfl
theorem D_one : D (1 : H R) = 0 := by ext n; simp [one_ap]
theorem D_mul (f g : H R) : D (f * g) = D f * g + f * D g := rfl

theorem mulF_comm (n) : ∀ f g : H R, mulF n f g = mulF n g f := by
  induction n with
  | zero => intro f g; exact mul_comm _ _
  | succ n ih => intro f g; simp only [mulF]; rw [ih (D f), ih f, add_comm]

theorem mulF_add (n) : ∀ f g h : H R, mulF n (f + g) h = mulF n f h + mulF n g h := by
  induction n with
  | zero => intro f g h; exact add_mul _ _ _
  | succ n ih => intro f g h; simp only [mulF, D_add, ih]; ring

theorem mulF_zero (n) : ∀ g : H R, mulF n 0 g = 0 := by
  induction n with
  | zero => intro g; exact zero_mul _
  | succ n ih => intro g; simp only [mulF, D_zero, ih, add_zero]

theorem mulF_one (n) : ∀ g : H R, mulF n 1 g = g n := by
  induction n with
  | zero => intro g; simp [mulF, one_ap]
  | succ n ih => intro g; simp only [mulF, D_one, mulF_zero, ih, zero_add, D_ap]

theorem mul_comm' (f g : H R) : f * g = g * f := by ext n; exact mulF_comm n f g
theorem add_mul' (f g h : H R) : (f + g) * h = f * h + g * h := by ext n; exact mulF_add n f g h
theorem mul_add' (f g h : H R) : f * (g + h) = f * g + f * h := by
  rw [mul_comm', add_mul', mul_comm' g, mul_comm' h]

theorem mul_assoc_ap (n) : ∀ f g h : H R, ((f * g) * h) n = (f * (g * h)) n := by
  induction n with
  | zero => intro f g h; exact mul_assoc _ _ _
  | succ n ih =>
    intro f g h
    change D ((f * g) * h) n = D (f * (g * h)) n
    simp only [D_mul, add_mul', mul_add', add_ap, ih]
    ring

instance : CommRing (H R) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by ext n; simp [add_assoc])
    (fun a => by ext n; simp)
    (fun a => by ext n; simp)
    (fun a b c => by ext n; exact mul_assoc_ap n a b c)
    mul_comm'
    (fun a => by ext n; exact mulF_one n a)
    mul_add'

theorem D_X_pow_aux : True := trivial

theorem mulF_congr (n) : ∀ f f' g g' : H R, (∀ m ≤ n, f m = f' m) → (∀ m ≤ n, g m = g' m) →
    mulF n f g = mulF n f' g' := by
  induction n with
  | zero => intro f f' g g' hf hg; simp [mulF, hf 0 le_rfl, hg 0 le_rfl]
  | succ n ih =>
    intro f f' g g' hf hg
    simp only [mulF]
    rw [ih (D f) (D f') g g' (fun m hm => hf _ (by omega)) (fun m hm => hg _ (by omega)),
      ih f f' (D g) (D g') (fun m hm => hf _ (by omega)) (fun m hm => hg _ (by omega))]

def compF (g : H R) (n : ℕ) (f : H R) : R :=
  match n with
  | 0 => f 0
  | n + 1 => mulF n (fun m => if _h : m ≤ n then compF g m (D f) else 0) (D g)
termination_by n

def C (f g : H R) : H R := fun n => compF g n f

theorem C_zero (f g : H R) : C f g 0 = f 0 := by simp [C, compF]

theorem D_C (f g : H R) : D (C f g) = C (D f) g * D g := by
  ext n
  change compF g (n+1) f = mulF n (C (D f) g) (D g)
  rw [compF]
  apply mulF_congr
  · intro m hm; simp [hm, C]
  · intros; rfl

theorem C_succ (f g : H R) (n) : C f g (n+1) = (C (D f) g * D g) n := by
  rw [← D_C]; rfl

theorem C_add (f f' g : H R) : C (f + f') g = C f g + C f' g := by
  ext n
  induction n using Nat.strong_induction_on generalizing f f' with
  | _ n ih =>
    cases n with
    | zero => simp [C_zero]
    | succ n =>
      rw [add_ap, C_succ, C_succ, C_succ, ← add_ap, ← add_mul]
      apply mulF_congr
      · intro m hm; rw [D_add]; exact ih m (by omega) _ _
      · intros; rfl

theorem C_zero_l (g : H R) : C 0 g = 0 := by
  have := C_add 0 0 g
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem C_one (g : H R) : C 1 g = 1 := by
  ext n
  cases n with
  | zero => rw [C_zero]
  | succ n => rw [C_succ, D_one, C_zero_l, zero_mul, one_ap]; simp

theorem C_mul_ap (n) : ∀ a b g : H R, C (a * b) g n = (C a g * C b g) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b g
    cases n with
    | zero => rw [C_zero]; change a 0 * b 0 = C a g 0 * C b g 0; simp [C_zero]
    | succ n =>
      rw [C_succ]
      change _ = D (C a g * C b g) n
      have e : D (C a g * C b g) = (C (D a) g * C b g + C a g * C (D b) g) * D g := by
        rw [D_mul, D_C, D_C]; ring
      rw [e]
      apply mulF_congr
      · intro m hm
        rw [D_mul, C_add, add_ap, add_ap, ih m (by omega), ih m (by omega)]
      · intros; rfl

theorem C_mul (a b g : H R) : C (a * b) g = C a g * C b g := by
  ext n; exact C_mul_ap n a b g

theorem C_assoc (f g h : H R) : C (C f g) h = C f (C g h) := by
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    cases n with
    | zero => simp [C_zero]
    | succ n =>
      rw [C_succ, C_succ]
      have e : C (D (C f g)) h * D h = C (C (D f) g) h * D (C g h) := by
        rw [D_C, C_mul, D_C g h]; ring
      rw [e]
      apply mulF_congr
      · intro m hm; exact ih m (by omega) _
      · intros; rfl

def X : H R := fun n => if n = 1 then 1 else 0
def u : H R := fun _ => 1

theorem X_zero : (X : H R) 0 = 0 := by simp [X]
theorem D_X : D (X : H R) = 1 := by ext n; simp [X, one_ap]
theorem D_u : D (u : H R) = u := rfl

theorem C_X (g : H R) (g0 : g 0 = 0) : C X g = g := by
  ext n
  cases n with
  | zero => rw [C_zero, X_zero, g0]
  | succ n => rw [C_succ, D_X, C_one, one_mul]; rfl

theorem C_r_X (f : H R) : C f X = f := by
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    cases n with
    | zero => rw [C_zero]
    | succ n =>
      rw [C_succ, D_X, mul_one]
      exact ih n (by omega) _

theorem X_mul_ap (f : H R) (n : ℕ) : ((X : H R) * f) (n+1) = (n+1 : ℕ) * f n := by
  induction n generalizing f with
  | zero =>
    change D (X * f) 0 = _
    rw [D_mul, D_X, one_mul]
    change f 0 + (X : H R) 0 * D f 0 = _
    simp [X_zero]
  | succ n ih =>
    change D (X * f) (n+1) = _
    rw [D_mul, D_X, one_mul, add_ap, ih]
    simp only [D_ap]; push_cast; ring

theorem X_mul_zero (f : H R) : ((X : H R) * f) 0 = 0 := by
  change (X : H R) 0 * f 0 = 0
  rw [X_zero, zero_mul]

theorem exp_unique (E f : H R) (h0 : E 0 = 1) (h : D E = E * D f) : E = C u f := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [C_zero, h0]; rfl
    | succ n =>
      rw [C_succ, D_u]
      change D E n = _
      rw [h]
      apply mulF_congr
      · intro m hm; exact ih m (by omega)
      · intros; rfl

def Phi (A : H R) : H R := X * C u (C A (C A A))

def Agree (n : ℕ) (f g : H R) : Prop := ∀ m < n, f m = g m

theorem C_agree (n) : ∀ f f' g g' : H R, (∀ m ≤ n, f m = f' m) → (∀ m ≤ n, g m = g' m) →
    C f g n = C f' g' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f f' g g' hf hg
    cases n with
    | zero => rw [C_zero, C_zero, hf 0 le_rfl]
    | succ n =>
      rw [C_succ, C_succ]
      apply mulF_congr
      · intro m hm
        exact ih m (by omega) _ _ _ _ (fun k hk => hf _ (by omega)) (fun k hk => hg _ (by omega))
      · intro m hm; exact hg _ (by omega)

theorem Phi_contr (n : ℕ) (A B : H R) (h : Agree n A B) : Agree (n+1) (Phi A) (Phi B) := by
  intro m hm
  cases m with
  | zero => simp only [Phi, X_mul_zero]
  | succ m =>
    simp only [Phi, X_mul_ap]
    congr 1
    have hA : ∀ k ≤ m, A k = B k := fun k hk => h k (by omega)
    apply C_agree
    · intros; rfl
    · intro k hk
      apply C_agree
      · intro j hj; exact hA j (by omega)
      · intro j hj
        apply C_agree
        · intro i hi; exact hA i (by omega)
        · intro i hi; exact hA i (by omega)

theorem Phi_unique (A B : H R) (hA : Phi A = A) (hB : Phi B = B) : A = B := by
  have : ∀ n, Agree n A B := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      have := Phi_contr n A B ih
      rwa [hA, hB] at this
  ext n; exact this (n+1) n (by omega)

def it (m : ℕ) : H R := Phi^[m] 0

theorem it_agree (n k : ℕ) : Agree n (it n : H R) (it (n+k)) := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    have e : n+1+k = (n+k)+1 := by omega
    rw [e]
    unfold it at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Phi_contr _ _ _ ih

def A : H R := fun n => (it (n+1) : H R) n

theorem A_agree (n : ℕ) : Agree n (A : H R) (it n) := by
  intro m hm
  have := it_agree (R := R) (m+1) (n - (m+1)) m (by omega)
  rwa [show m+1 + (n-(m+1)) = n by omega] at this

theorem Phi_A : Phi (A : H R) = A := by
  ext n
  have := Phi_contr n _ _ (A_agree (R := R) n) n (by omega)
  rw [this]
  unfold A it
  rw [Function.iterate_succ_apply']

def mp (φ : R →+* S) (f : H R) : H S := fun n => φ (f n)

theorem mulF_map (φ : R →+* S) (n) : ∀ f g : H R, φ (mulF n f g) = mulF n (mp φ f) (mp φ g) := by
  induction n with
  | zero => intro f g; exact map_mul φ _ _
  | succ n ih => intro f g; simp only [mulF, map_add, ih]; rfl

theorem mp_mul (φ : R →+* S) (f g : H R) : mp φ (f * g) = mp φ f * mp φ g := by
  ext n; exact mulF_map φ n f g

theorem mp_C (φ : R →+* S) (f g : H R) : mp φ (C f g) = C (mp φ f) (mp φ g) := by
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    cases n with
    | zero => simp [mp, C_zero]
    | succ n =>
      change φ (C f g (n+1)) = _
      rw [C_succ, C_succ, mul_ap, mulF_map]
      apply mulF_congr
      · intro m hm; exact ih m (by omega) _
      · intros; rfl

theorem mp_X (φ : R →+* S) : mp φ X = X := by
  ext n; simp only [mp, X]; split <;> simp
theorem mp_u (φ : R →+* S) : mp φ u = u := by
  ext n; simp [mp, u]

theorem mp_Phi (φ : R →+* S) (f : H R) : mp φ (Phi f) = Phi (mp φ f) := by
  simp only [Phi, mp_mul, mp_C, mp_X, mp_u]

theorem three : (3 : H (ZMod 3)) = 0 := by
  have h : (1 + 1 + 1 : H (ZMod 3)) = 0 := by
    ext n
    simp only [add_ap, zero_ap, one_ap]
    split
    · decide
    · simp
  rw [← h]; norm_num

theorem X3 : (X : H (ZMod 3))^3 = 0 := by
  have h2 : (X : H (ZMod 3)) * X * X = 0 := by
    ext n
    rw [mul_assoc]
    cases n with
    | zero => rw [X_mul_zero (R := ZMod 3)]; rfl
    | succ n =>
      rw [X_mul_ap (R := ZMod 3)]
      cases n with
      | zero => rw [X_mul_zero (R := ZMod 3)]; simp
      | succ n =>
        rw [X_mul_ap (R := ZMod 3)]
        cases n with
        | zero => simp [X_zero]
        | succ n =>
          cases n with
          | zero =>
            simp only [X, zero_ap]
            decide
          | succ n => simp [X]
  rw [← h2]; ring

theorem u3 : (u : H (ZMod 3))^3 = 1 := by
  have key : D ((u : H (ZMod 3))^3) = 0 := by
    have : D ((u : H (ZMod 3))^3) = 3 * u^3 := by
      rw [pow_succ, pow_two, D_mul, D_mul, D_u]; ring
    rw [this, three, zero_mul]
  ext n
  cases n with
  | zero =>
    rw [pow_succ, pow_two]
    change (1:ZMod 3) * 1 * 1 = _
    simp [one_ap]
  | succ n =>
    have := congrFun key n
    change D ((u : H (ZMod 3))^3) n = _
    rw [key]; simp [one_ap]

abbrev x3 : H (ZMod 3) := X
abbrev w3 : H (ZMod 3) := u

theorem Phi_G : Phi (x3 * w3) = x3 * w3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = x3 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = w3 := ⟨_, rfl⟩
  rw [← hx, ← hw]
  have dx : D x = 1 := by rw [hx]; exact D_X
  have dw : D w = w := by rw [hw]; exact D_u
  have dpow : ∀ f : H (ZMod 3), D (f^2) = 2 * f * D f := by
    intro f; rw [pow_two, D_mul]; ring
  have d2 : D (2 : H (ZMod 3)) = 0 := by
    rw [← one_add_one_eq_two, D_add, D_one, add_zero]
  have hx3 : x^3 = 0 := by rw [hx]; exact X3
  have hw3 : w^3 - 1 = 0 := by rw [hw, sub_eq_zero]; exact u3
  have h3 : (3 : H (ZMod 3)) = 0 := three
  have G0 : (x * w) 0 = 0 := by rw [hx]; exact X_mul_zero (R := ZMod 3) _
  have CX : ∀ g : H (ZMod 3), g 0 = 0 → C x g = g := fun g h => by rw [hx]; exact C_X g h
  let E1 : H (ZMod 3) := w + 2*x*w + x*w^2 + 2*x^2 + 2*x^2*w + 2*x^2*w^2
  let E2 : H (ZMod 3) := w + x + 2*x*w + x^2 + 2*x^2*w^2
  let G2 : H (ZMod 3) := x*w^2 + x^2 + 2*x^2*w^2
  let G3 : H (ZMod 3) := x + x^2 + x^2*w + x^2*w^2
  let E3 : H (ZMod 3) := w + x^2*(1+w+w^2)
  have x0 : x 0 = 0 := by rw [hx]; exact X_zero
  have p0 : ∀ f g : H (ZMod 3), (f * g) 0 = f 0 * g 0 := fun _ _ => rfl
  have q0 : ∀ f : H (ZMod 3), (f^2) 0 = f 0 * f 0 := fun f => by rw [pow_two]; rfl
  have w0 : w 0 = 1 := by rw [hw]; rfl
  have h1 : E1 = C w (x * w) := by
    rw [hw]; apply exp_unique
    all_goals (try rw [← hw])
    · simp only [E1, add_ap, p0, q0, x0, w0]; simp
    · simp only [E1, D_add, D_mul, dpow, d2, dx, dw]
      linear_combination ((-2)*x^0*w^1 + (-2)*x^0*w^2 + (-2)*x^0*w^3) * hx3 + ((-1)*x^1*w^0 + (-3)*x^2*w^0) * hw3 + ((1)*x^0*w^1 + (2)*x^1*w^1 + (1)*x^1*w^2 + (1)*x^1*w^0 + (-1)*x^2*w^0) * h3
  have hG2 : C (x*w) (x*w) = G2 := by
    rw [C_mul, show C x (x*w) = x*w from CX _ G0, ← h1]
    simp only [E1, G2]
    linear_combination ((2)*x^0*w^1 + (2)*x^0*w^2 + (2)*x^0*w^3) * hx3 + ((1)*x^2*w^0) * hw3 + (0) * h3
  have h2 : E2 = C w G2 := by
    rw [hw]; apply exp_unique
    all_goals (try rw [← hw])
    · simp only [E2, add_ap, p0, q0, x0, w0]; simp
    · simp only [E2, G2, D_add, D_mul, dpow, d2, dx, dw]
      linear_combination ((-14)*x^0*w^2 + (-8)*x^0*w^3 + (-2)*x^0*w^0 + (-4)*x^1*w^2 + (-12)*x^0*w^4 + (-8)*x^1*w^4) * hx3 + ((-1)*x^0*w^0 + (-8)*x^1*w^0 + (-16)*x^2*w^0 + (-2)*x^2*w^1) * hw3 + ((1)*x^0*w^1 + (-2)*x^1*w^0 + (1)*x^1*w^2 + (-1)*x^2*w^2 + (-6)*x^2*w^0 + (-2)*x^2*w^1) * h3
  have G20 : G2 0 = 0 := by
    simp only [G2, add_ap, p0, q0, x0]; simp
  have hG3 : C (x*w) G2 = G3 := by
    rw [C_mul, CX _ G20, ← h2]
    simp only [E2, G2, G3]
    linear_combination ((3)*x^0*w^2 + (2)*x^0*w^4 + (1)*x^0*w^0 + (2)*x^0*w^1 + (1)*x^1*w^0 + (4)*x^1*w^2 + (4)*x^0*w^3 + (4)*x^1*w^4) * hx3 + ((1)*x^1*w^0 + (4)*x^2*w^0) * hw3 + ((1)*x^2*w^0) * h3
  have h3 : E3 = C w G3 := by
    rw [hw]; apply exp_unique
    all_goals (try rw [← hw])
    · simp only [E3, add_ap, p0, q0, x0, w0]; simp
    · simp only [E3, G3, D_add, D_mul, dpow, d2, D_one, dx, dw]
      linear_combination ((-2)*x^0*w^0 + (-4)*x^0*w^1 + (-1)*x^1*w^1 + (-6)*x^0*w^2 + (-3)*x^1*w^2 + (-4)*x^0*w^3 + (-3)*x^1*w^3 + (-2)*x^0*w^4 + (-2)*x^1*w^4) * hx3 + ((-2)*x^1*w^0 + (-2)*x^2*w^0) * hw3 + ((-1)*x^2*w^0) * h3
  unfold Phi
  rw [show (X : H (ZMod 3)) = x from hx.symm]
  have hu : (u : H (ZMod 3)) = w := hw.symm
  rw [hu]
  rw [hG2, hG3, ← h3]
  simp only [E3]
  have : x * (w + x^2*(1+w+w^2)) = x * w + x^3 * (1+w+w^2) := by ring
  have X3' : x^3 = 0 := by rw [hx]; exact X3
  rw [this, X3', zero_mul, add_zero]

def F : ℕ → H ℤ
  | 0 => X
  | k+1 => C A (F k)

def Sm (k : ℕ) : H ℤ := ∑ j ∈ Finset.Icc 1 k, F (j+2)

theorem A0 : (A : H ℤ) 0 = 0 := by
  rw [← Phi_A]; exact X_mul_zero (R := ℤ) _

theorem F0 (k) : F k 0 = 0 := by
  cases k with
  | zero => exact X_zero
  | succ k => simp [F, C_zero, A0]

theorem F1 : F 1 = A := C_r_X _

theorem F_comp (j k : ℕ) : C (F j) (F k) = F (j+k) := by
  induction j with
  | zero => rw [Nat.zero_add]; exact C_X _ (F0 k)
  | succ j ih =>
    rw [Nat.add_right_comm]
    change C (C A (F j)) (F k) = C A (F (j+k))
    rw [C_assoc, ih]

theorem A_F3 : (A : H ℤ) = X * C u (F 3) := by
  have : F 3 = C A (C A A) := by
    show C A (C A (C A X)) = _
    rw [C_r_X]
  rw [this]; exact Phi_A.symm

theorem F_step (k) : F (k+1) = F k * C u (F (k+3)) := by
  change C A (F k) = _
  conv_lhs => rw [A_F3]
  rw [C_mul, C_X _ (F0 k), C_assoc, F_comp, Nat.add_comm 3]

theorem F_ode (k) : X * D (F k) = F k * (1 + X * D (Sm k)) := by
  induction k with
  | zero =>
    have : Sm 0 = 0 := by simp [Sm]
    rw [this, D_zero]
    change X * D X = X * _
    rw [D_X]; ring
  | succ k ih =>
    have hS : Sm (k+1) = Sm k + F (k+3) := by
      unfold Sm; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hS, D_add, F_step, D_mul, D_C, D_u]
    linear_combination (C u (F (k+3))) * ih

theorem mul_sum_ap (f g : H R) (n : ℕ) :
    (f * g) n = ∑ i ∈ Finset.range (n+1), (n.choose i : R) * (f i * g (n-i)) := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.choose i : R) * (f i * g j))]
  induction n generalizing f g with
  | zero => simp [mul_ap, mulF]
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => f i * g j)]
    change mulF n (D f) g + mulF n f (D g) = _
    rw [← mul_ap, ← mul_ap, ih, ih, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Nat.choose_symm_of_eq_add hp.symm]
    rfl

theorem Sm_ap (k n : ℕ) : Sm k n = ∑ j ∈ Finset.Icc 1 k, F (j+2) n := by
  unfold Sm
  induction Finset.Icc 1 k using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_ap, ih]

theorem F_rec (k m : ℕ) : ((m:ℤ)+1) * F k (m+2) =
    ∑ s ∈ Finset.Ico 1 (m+2), (s:ℤ) * ((m+2).choose s) * F k (m+2-s) * Sm k s := by
  have h := congrFun (F_ode k) (m+2)
  rw [mul_add, mul_one, add_ap, X_mul_ap, mul_comm (F k), mul_sum_ap] at h
  rw [Finset.sum_range_succ] at h
  have last : ((X : H ℤ) * D (Sm k)) (m+2) * F k (m+2 - (m+2)) = 0 := by
    rw [Nat.sub_self, F0, mul_zero]
  rw [last, mul_zero, add_zero] at h
  have e : ∑ i ∈ Finset.range (m+2), ((m+2).choose i : ℤ) * (((X : H ℤ) * D (Sm k)) i * F k (m+2-i))
      = ∑ s ∈ Finset.Ico 1 (m+2), (s:ℤ) * ((m+2).choose s) * F k (m+2-s) * Sm k s := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [X_mul_zero, zero_mul, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Ico] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
    rw [X_mul_ap]
    simp only [D_ap, Int.cast_id]
    ring
  rw [e] at h
  rw [D_ap] at h
  push_cast at h ⊢
  linear_combination h

theorem F_one (k) : F k 1 = 1 := by
  induction k with
  | zero => simp [F, X]
  | succ k ih =>
    rw [F_step]
    change D (F k * C u (F (k+3))) 0 = 1
    rw [D_mul]
    change D (F k) 0 * C u (F (k+3)) 0 + F k 0 * _ = 1
    rw [F0, zero_mul, add_zero, C_zero, D_ap, ih]; rfl

theorem F_nonneg (n : ℕ) : ∀ k, 0 ≤ F k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n, ih with
    | 0, _ => rw [F0]
    | 1, _ => rw [F_one]; norm_num
    | m+2, ih =>
      have h := F_rec k m
      have : 0 ≤ ((m:ℤ)+1) * F k (m+2) := by
        rw [h]
        apply Finset.sum_nonneg
        intro s hs
        rw [Finset.mem_Ico] at hs
        rw [Sm_ap]
        apply mul_nonneg
        · exact mul_nonneg (by positivity) (ih _ (by omega) _)
        · exact Finset.sum_nonneg (fun j _ => ih _ (by omega) _)
      exact nonneg_of_mul_nonneg_right this (by positivity)

open OeisA396803

def row (K : ℕ) (T : List (List ℕ)) (i : ℕ) : List ℕ :=
  (List.range (K + 1)).map (fun k =>
      (∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * ((T[i + 2 - s]!).getD k 0) *
        (∑ j ∈ Finset.Icc 1 k, (T[s]!).getD (j + ell - 1) 0)) / (i + 1))

def tb (K i : ℕ) : List (List ℕ) :=
  (List.range i).foldl (fun T i => T ++ [row K T i]) [[], List.replicate (K + 1) 1]

theorem tb_succ (K i) : tb K (i+1) = tb K i ++ [row K (tb K i) i] := by
  simp [tb, List.range_succ, List.foldl_append]

theorem tb_len (K i) : (tb K i).length = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tb_succ]; simp [ih]

theorem tb_spec (K i : ℕ) : ∀ m, 1 ≤ m → m ≤ i+1 → ∀ k, k + 2*(m-1) ≤ K →
    ((((tb K i)[m]!).getD k 0 : ℕ) : ℤ) = F k m := by
  induction i with
  | zero =>
    intro m h1 h2 k hk
    obtain rfl : m = 1 := by omega
    have : k < K+1 := by omega
    rw [F_one]
    simp [tb, List.getD_eq_getElem?_getD, this]
  | succ i ih =>
    intro m h1 h2 k hk
    rw [tb_succ]
    by_cases hm : m ≤ i+1
    · have : (tb K i ++ [row K (tb K i) i])[m]! = (tb K i)[m]! := by
        have hl : m < (tb K i).length := by rw [tb_len]; omega
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hl]
      rw [this]; exact ih m h1 hm k hk
    · obtain rfl : m = i+2 := by omega
      have : (tb K i ++ [row K (tb K i) i])[i+2]! = row K (tb K i) i := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, tb_len]
      rw [this]
      have hk' : k < K+1 := by omega
      have : (row K (tb K i) i).getD k 0 =
          (∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * (((tb K i)[i + 2 - s]!).getD k 0) *
            (∑ j ∈ Finset.Icc 1 k, ((tb K i)[s]!).getD (j + ell - 1) 0)) / (i + 1) := by
        simp [row, List.getD_eq_getElem?_getD, hk']
      rw [this, Int.natCast_ediv]
      have hs : ((∑ s ∈ Finset.Ico 1 (i + 2), s * (i + 2).choose s * (((tb K i)[i + 2 - s]!).getD k 0) *
            (∑ j ∈ Finset.Icc 1 k, ((tb K i)[s]!).getD (j + ell - 1) 0) : ℕ) : ℤ)
          = ((i:ℤ)+1) * F k (i+2) := by
        rw [F_rec, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mem_Ico] at hs
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Sm_ap]
        congr 1
        · rw [ih (i+2-s) (by omega) (by omega) k (by omega)]
        · apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Icc] at hj
          have e : j + ell - 1 = j+2 := by unfold ell; omega
          rw [e, ih s (by omega) (by omega) (j+2) (by omega)]
      rw [hs]
      push_cast
      rw [Int.mul_ediv_cancel_left]
      omega

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = (A : H ℤ) n := by
  have e : a n = ((tb (ell + (n - 1) * (ell - 1) + 2) (n-1))[n]!).getD 1 0 := rfl
  rw [e, tb_spec _ _ n hn (by omega) 1 (by unfold ell; omega), F1]

theorem final (n : ℕ) (hn : 1 ≤ n) : a n ≡ n [MOD 3] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h1 : mp (Int.castRingHom (ZMod 3)) A = X * u := by
    apply Phi_unique
    · rw [← mp_Phi, Phi_A]
    · exact Phi_G
  have h2 := congrFun h1 n
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [X_mul_ap] at h2
  simp only [mp, u, mul_one] at h2
  rw [← a_eq _ hn] at h2
  simpa using h2

end
end BdA

theorem solution : type_of% @_root_.OeisA396803.mod_three := by
  intro n hn
  exact BdA.final n hn
