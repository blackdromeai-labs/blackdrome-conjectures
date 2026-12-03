# Highlights

The OOOOOOB result uses the rule that empty piles are removed.

## 1. Ku, Conjecture 5.4: disproved

**Source:** Kuo-Han Ku, *Monochromatic k in a row*, [arXiv:2606.12880](https://arxiv.org/abs/2606.12880), Section 5.1.1.

**Conjecture.** For every k divisible by 3, no set A ⊆ (ℤ/kℤ)² with |A| ≤ 2k + 2 meets every
axis-parallel and diagonal line of the k×k torus in at least two points.

**Counterexample (k = 6).** The 14-point set

```
A = {(0,0), (0,1), (0,3), (1,0), (1,1), (1,4), (2,0), (2,3),
     (3,2), (3,5), (4,0), (4,2), (5,4), (5,5)}
```

has 14 = 2k + 2 points and meets every line on the 6×6 torus at least twice.

- Statement: `Blackdrome/Statements/ARXIV_2606_12880_1.lean`
- Proof: `Blackdrome/Proofs/ARXIV_2606_12880_1_ku_conjecture_5_4.lean`

---

## 2. Generalizing OOOOOOB, Conjecture 2.2: disproved

**Source:** Alon Danai, Paul Ellis, Thotsaporn Aek Thanatipanonda, *Generalizing OOOOOOB*,
[arXiv:2605.23213](https://arxiv.org/abs/2605.23213), Conjecture 2.2.

**Game (Version B).** A position is a collection of piles. A move removes one token from a single
pile, or one token from every pile; piles that become empty are removed. The last player to move
wins.

**Conjecture.** Let n ≥ 3, and let a position have aᵢ piles of size i (1 ≤ i ≤ n) with
aₙ ≥ 2n − 4. Then its outcome depends only on the parities of a₁, …, aₙ₋₁.

**Counterexample (n = 7).** The positions (a₁, …, a₇) = (0,1,0,0,0,0,10) and (0,1,0,0,0,4,10) have
the same parities in a₁, …, a₆ and a₇ = 10 = 2n − 4, yet the first is a P-position and the second
an N-position.

- Statement: `Blackdrome/Statements/ARXIV_2605_23213_3.lean`
- Proof: `Blackdrome/Proofs/ARXIV_2605_23213_3_version_B_parity_function.lean`

---

## 3. Gutiérrez–Paul, Conjecture 7: disproved

**Source:** Juan Gutiérrez, Kaustav Paul, *Improved Domination–Packing Bounds in Claw-Free Cubic
Graphs and Unit Disk Graphs*, [arXiv:2606.29199](https://arxiv.org/abs/2606.29199), Conjecture 7.

**Conjecture.** Every bridgeless claw-free cubic graph G satisfies γ(G) ≤ (5/4) ρ(G), where γ is the
domination number and ρ the packing number.

**Counterexample.** The triangular prism (two triangles joined by a perfect matching) is
bridgeless, claw-free and cubic, with γ = 2 and ρ = 1, and 2 > 5/4.

- Statement: `Blackdrome/Statements/ARXIV_2606_29199_1.lean`
- Proof: `Blackdrome/Proofs/ARXIV_2606_29199_1_claw_free_cubic_domination_packing.lean`
