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
import Blackdrome.Statements.OEIS_A072872_1

namespace BdrA072872

def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else (n % d != 0) && trial n fuel (d + 1)

theorem trial_sound (n : ℕ) : ∀ fuel d, trial n fuel d = true →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [trial] at h
    split_ifs at h with h1
    · exact absurd (le_trans (Nat.mul_le_mul hdm hdm) hmm) (by omega)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h.1 (Nat.eq_zero_of_dvd_of_lt hdiv (by omega) |> fun _ => Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt hmm hdiv

def isP (n : ℕ) : Bool := 2 ≤ n && trial n n 2

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hd => trial_sound n n 2 h.2 m hm ?_ hd⟩
  exact Nat.le_sqrt.mp hms

theorem dvd_iff (n k : ℕ) : (n : ℤ) ∣ 2 ^ k - k ↔ 2 ^ k % n = k % n := by
  rw [← Int.modEq_iff_dvd]
  have : ((2:ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  unfold Int.ModEq
  rw [← Int.natCast_mod, ← Int.natCast_mod, Int.natCast_inj, eq_comm]

abbrev P (n : ℕ) : Prop := isP n = true

theorem c_step (i a b : ℕ) (h : Nat.count P (1000 * i) = a)
    (hc : Nat.count (fun k => P (1000 * i + k)) 1000 = b) :
    Nat.count P (1000 * (i + 1)) = a + b := by
  rw [show 1000 * (i + 1) = 1000 * i + 1000 by ring, Nat.count_add, h, hc]

theorem c0 : Nat.count P (1000 * 0) = 0 := rfl

theorem c1 : Nat.count P (1000 * 1) = 168 :=
  c_step 0 0 168 c0 (by decide +kernel)

theorem c2 : Nat.count P (1000 * 2) = 303 :=
  c_step 1 168 135 c1 (by decide +kernel)

theorem c3 : Nat.count P (1000 * 3) = 430 :=
  c_step 2 303 127 c2 (by decide +kernel)

theorem c4 : Nat.count P (1000 * 4) = 550 :=
  c_step 3 430 120 c3 (by decide +kernel)

theorem c5 : Nat.count P (1000 * 5) = 669 :=
  c_step 4 550 119 c4 (by decide +kernel)

theorem c6 : Nat.count P (1000 * 6) = 783 :=
  c_step 5 669 114 c5 (by decide +kernel)

theorem c7 : Nat.count P (1000 * 7) = 900 :=
  c_step 6 783 117 c6 (by decide +kernel)

theorem c8 : Nat.count P (1000 * 8) = 1007 :=
  c_step 7 900 107 c7 (by decide +kernel)

theorem c9 : Nat.count P (1000 * 9) = 1117 :=
  c_step 8 1007 110 c8 (by decide +kernel)

theorem c10 : Nat.count P (1000 * 10) = 1229 :=
  c_step 9 1117 112 c9 (by decide +kernel)

theorem c11 : Nat.count P (1000 * 11) = 1335 :=
  c_step 10 1229 106 c10 (by decide +kernel)

theorem c12 : Nat.count P (1000 * 12) = 1438 :=
  c_step 11 1335 103 c11 (by decide +kernel)

theorem c13 : Nat.count P (1000 * 13) = 1547 :=
  c_step 12 1438 109 c12 (by decide +kernel)

theorem c14 : Nat.count P (1000 * 14) = 1652 :=
  c_step 13 1547 105 c13 (by decide +kernel)

theorem c15 : Nat.count P (1000 * 15) = 1754 :=
  c_step 14 1652 102 c14 (by decide +kernel)

theorem c16 : Nat.count P (1000 * 16) = 1862 :=
  c_step 15 1754 108 c15 (by decide +kernel)

theorem c17 : Nat.count P (1000 * 17) = 1960 :=
  c_step 16 1862 98 c16 (by decide +kernel)

theorem c18 : Nat.count P (1000 * 18) = 2064 :=
  c_step 17 1960 104 c17 (by decide +kernel)

theorem c19 : Nat.count P (1000 * 19) = 2158 :=
  c_step 18 2064 94 c18 (by decide +kernel)

theorem c20 : Nat.count P (1000 * 20) = 2262 :=
  c_step 19 2158 104 c19 (by decide +kernel)

theorem c21 : Nat.count P (1000 * 21) = 2360 :=
  c_step 20 2262 98 c20 (by decide +kernel)

theorem c22 : Nat.count P (1000 * 22) = 2464 :=
  c_step 21 2360 104 c21 (by decide +kernel)

theorem c23 : Nat.count P (1000 * 23) = 2564 :=
  c_step 22 2464 100 c22 (by decide +kernel)

theorem c24 : Nat.count P (1000 * 24) = 2668 :=
  c_step 23 2564 104 c23 (by decide +kernel)

theorem c25 : Nat.count P (1000 * 25) = 2762 :=
  c_step 24 2668 94 c24 (by decide +kernel)

theorem c26 : Nat.count P (1000 * 26) = 2860 :=
  c_step 25 2762 98 c25 (by decide +kernel)

theorem c27 : Nat.count P (1000 * 27) = 2961 :=
  c_step 26 2860 101 c26 (by decide +kernel)

theorem c28 : Nat.count P (1000 * 28) = 3055 :=
  c_step 27 2961 94 c27 (by decide +kernel)

theorem c29 : Nat.count P (1000 * 29) = 3153 :=
  c_step 28 3055 98 c28 (by decide +kernel)

theorem c30 : Nat.count P (1000 * 30) = 3245 :=
  c_step 29 3153 92 c29 (by decide +kernel)

theorem c31 : Nat.count P (1000 * 31) = 3340 :=
  c_step 30 3245 95 c30 (by decide +kernel)

theorem c32 : Nat.count P (1000 * 32) = 3432 :=
  c_step 31 3340 92 c31 (by decide +kernel)

theorem c33 : Nat.count P (1000 * 33) = 3538 :=
  c_step 32 3432 106 c32 (by decide +kernel)

theorem c34 : Nat.count P (1000 * 34) = 3638 :=
  c_step 33 3538 100 c33 (by decide +kernel)

theorem c35 : Nat.count P (1000 * 35) = 3732 :=
  c_step 34 3638 94 c34 (by decide +kernel)

theorem c36 : Nat.count P (1000 * 36) = 3824 :=
  c_step 35 3732 92 c35 (by decide +kernel)

theorem c37 : Nat.count P (1000 * 37) = 3923 :=
  c_step 36 3824 99 c36 (by decide +kernel)

theorem c38 : Nat.count P (1000 * 38) = 4017 :=
  c_step 37 3923 94 c37 (by decide +kernel)

theorem c39 : Nat.count P (1000 * 39) = 4107 :=
  c_step 38 4017 90 c38 (by decide +kernel)

theorem c40 : Nat.count P (1000 * 40) = 4203 :=
  c_step 39 4107 96 c39 (by decide +kernel)

theorem c41 : Nat.count P (1000 * 41) = 4291 :=
  c_step 40 4203 88 c40 (by decide +kernel)

theorem c42 : Nat.count P (1000 * 42) = 4392 :=
  c_step 41 4291 101 c41 (by decide +kernel)

theorem c43 : Nat.count P (1000 * 43) = 4494 :=
  c_step 42 4392 102 c42 (by decide +kernel)

theorem c44 : Nat.count P (1000 * 44) = 4579 :=
  c_step 43 4494 85 c43 (by decide +kernel)

theorem c45 : Nat.count P (1000 * 45) = 4675 :=
  c_step 44 4579 96 c44 (by decide +kernel)

theorem c46 : Nat.count P (1000 * 46) = 4761 :=
  c_step 45 4675 86 c45 (by decide +kernel)

theorem c47 : Nat.count P (1000 * 47) = 4851 :=
  c_step 46 4761 90 c46 (by decide +kernel)

theorem c48 : Nat.count P (1000 * 48) = 4946 :=
  c_step 47 4851 95 c47 (by decide +kernel)

theorem c49 : Nat.count P (1000 * 49) = 5035 :=
  c_step 48 4946 89 c48 (by decide +kernel)

theorem c50 : Nat.count P (1000 * 50) = 5133 :=
  c_step 49 5035 98 c49 (by decide +kernel)

theorem c51 : Nat.count P (1000 * 51) = 5222 :=
  c_step 50 5133 89 c50 (by decide +kernel)

theorem c52 : Nat.count P (1000 * 52) = 5319 :=
  c_step 51 5222 97 c51 (by decide +kernel)

theorem c53 : Nat.count P (1000 * 53) = 5408 :=
  c_step 52 5319 89 c52 (by decide +kernel)

theorem c54 : Nat.count P (1000 * 54) = 5500 :=
  c_step 53 5408 92 c53 (by decide +kernel)

theorem c55 : Nat.count P (1000 * 55) = 5590 :=
  c_step 54 5500 90 c54 (by decide +kernel)

theorem c56 : Nat.count P (1000 * 56) = 5683 :=
  c_step 55 5590 93 c55 (by decide +kernel)

theorem c57 : Nat.count P (1000 * 57) = 5782 :=
  c_step 56 5683 99 c56 (by decide +kernel)

theorem c58 : Nat.count P (1000 * 58) = 5873 :=
  c_step 57 5782 91 c57 (by decide +kernel)

theorem c59 : Nat.count P (1000 * 59) = 5963 :=
  c_step 58 5873 90 c58 (by decide +kernel)

theorem c60 : Nat.count P (1000 * 60) = 6057 :=
  c_step 59 5963 94 c59 (by decide +kernel)

theorem c61 : Nat.count P (1000 * 61) = 6145 :=
  c_step 60 6057 88 c60 (by decide +kernel)

theorem c62 : Nat.count P (1000 * 62) = 6232 :=
  c_step 61 6145 87 c61 (by decide +kernel)

theorem c63 : Nat.count P (1000 * 63) = 6320 :=
  c_step 62 6232 88 c62 (by decide +kernel)

theorem w_all : ∀ i < 63, ∀ j < 1000, 2 ^ (1000 * i + j) % 6298 ≠ (1000 * i + j) % 6298 := by
  decide +kernel

theorem no_wit (k : ℕ) (hk : k < 63000) : ¬ OeisA072872.IsWitness 6298 k := by
  rintro ⟨-, h⟩
  rw [dvd_iff] at h
  have := w_all (k / 1000) (by omega) (k % 1000) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this
  exact this (by exact_mod_cast h)

theorem prime_lt : OeisA072872.prime 6298 < 63000 := by
  unfold OeisA072872.prime
  apply Nat.nth_lt_of_lt_count
  have h1 := Nat.count_mono_left (n := 63000) (p := P) (q := Nat.Prime) (fun k _ hk => isP_sound k hk)
  have h2 : Nat.count P 63000 = 6320 := c63
  omega

end BdrA072872

theorem solution : ¬ (type_of% @_root_.OeisA072872.exists_witness_lt_prime) := by
  intro h
  obtain ⟨k, hk, hw⟩ := h 6298 (by norm_num)
  exact BdrA072872.no_wit k (lt_trans hk BdrA072872.prime_lt) hw
