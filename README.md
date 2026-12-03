<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="media/logo-light.svg">
    <img src="media/logo.svg" alt="Blackdrome" width="260">
  </picture>
</p>

<p align="center">
  <img src="media/hero.gif" alt="100+ conjectures solved in 24 hours. 298 Lean-checked results across 271 problems, 3 first resolutions to our knowledge, 21 disproofs." width="100%">
</p>

<p align="center">
  <img alt="Lean 4.33.1" src="https://img.shields.io/badge/Lean-v4.33.1-7DD0C0?labelColor=08243B">
  <img alt="Mathlib" src="https://img.shields.io/badge/Mathlib-v4.33.1-7DD0C0?labelColor=08243B">
  <img alt="298 Lean-checked results" src="https://img.shields.io/badge/Lean--checked%20results-298-E8A35C?labelColor=08243B">
  <img alt="sorry-free" src="https://img.shields.io/badge/sorry-0-7DD0C0?labelColor=08243B">
  <a href="https://huggingface.co/datasets/BlackdromeAILabs/blackdrome-conjectures"><img alt="Dataset on Hugging Face" src="https://img.shields.io/badge/dataset-Hugging%20Face-7DD0C0?labelColor=08243B"></a>
  <a href="LICENSE"><img alt="License: Apache 2.0" src="https://img.shields.io/badge/license-Apache%202.0-7DD0C0?labelColor=08243B"></a>
</p>

<p align="center">
  <a href="#highlights"><b>Firsts</b></a> ·
  <a href="#by-the-numbers"><b>Numbers</b></a> ·
  <a href="#how-it-works"><b>How it works</b></a> ·
  <a href="#check-it-yourself"><b>Verify</b></a> ·
  <a href="results.csv"><b>All results</b></a> ·
  <a href="#citation"><b>Cite</b></a>
</p>

In 24 hours, Blackdrome agents solved more than 100 mathematical conjectures, with a Lean proof
for each one. This repository holds the full set: 298 proofs and disproofs across 271 problems.

Three are, to our knowledge, first resolutions: counterexamples to conjectures from three 2026 papers.

Clone the repository and Lean will check the results on your own machine.

## Highlights

Three results we chose to write up.

| Conjecture | Source | What the agents found |
|---|---|---|
| Ku, Conjecture 5.4 | [arXiv:2606.12880](https://arxiv.org/abs/2606.12880) | **False.** A set of 14 points on the 6×6 torus meets every line at least twice. |
| Danai, Ellis and Thanatipanonda, Conjecture 2.2 | [arXiv:2605.23213](https://arxiv.org/abs/2605.23213) | **False.** At n = 7, two positions with the same parities have different outcomes. |
| Gutiérrez and Paul, Conjecture 7 | [arXiv:2606.29199](https://arxiv.org/abs/2606.29199) | **False.** The triangular prism has γ = 2 and ρ = 1. |

The Generalizing OOOOOOB result uses the rule that empty piles are removed.

Ku's conjecture about point sets on a torus fell to a single explicit configuration of 14
points. The game conjecture fell to explicit positions. Lean checks each one.

Full write-ups of all three are in [HIGHLIGHTS.md](HIGHLIGHTS.md).

## By the numbers

<p align="center">
  <img src="media/results.png" alt="298 Lean-checked results: 3 first resolutions to our knowledge and 295 others. OEIS 286, arXiv papers 6, Written on the Wall II 6. 277 proofs, 21 disproofs." width="100%">
</p>

- **100+** conjectures solved in 24 hours
- **298** Lean-checked results across **271** problems
- **3** first resolutions, to our knowledge
- **21** disproofs
- **74,000+** lines of Lean proof; the longest single proof runs past 7,000 lines
- No `sorry` in any proof file (statement files use it by design)

The problems come from the [OEIS](https://oeis.org), recent arXiv papers and *Written on the Wall II*, a
long-running list of graph theory conjectures.

## How it works

<p align="center">
  <img src="media/pipeline.gif" alt="Animated diagram: problems flow from the OEIS, arXiv papers, Written on the Wall II and the Erdős problems into a shared environment of agents connected to a shared brain, overseen by steering agents. Finished proofs are checked by Lean 4, and an automated review records a verdict. The count rises to 298." width="100%">
</p>

Blackdrome agents run as one large team rather than as separate attempts. Many agents work at
the same time in a shared environment, each on its own conjecture. Whenever one of them proves a
useful lemma, finds a construction, or learns that an approach is a dead end, it writes that down
in a shared brain. Every other agent reads it. A trick that cracked one OEIS sequence gets tried
on the next one, so no agent starts from zero.

Above the team sit steering agents. They watch the whole run, decide which problems deserve
more effort, pull agents off approaches that have stalled, and hand the hardest problems to
stronger solvers along with notes on what has already been tried.

A proof has to compile, in full, against a fixed formal statement. An automated review then compares
the statement with the source and looks for earlier solutions. Verdicts varied by result. More in [docs/how-it-works.md](docs/how-it-works.md).

## Why you can trust it

Lean checks that a proof establishes its formal statement. It can't check that the statement matches
the source, so read the statements too. The Lean kernel accepts a proof
only if every step follows from the axioms, and each file here ends in a theorem that names its
target directly:

```lean
theorem solution : ¬ (type_of% @_root_.Arxiv.«2606.12880».ku_conjecture_5_4) := by ...
```

The `¬` means this one is a disproof. Lean checks it against the exact statement in
`Blackdrome/Statements`, or against the upstream statement in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) for
the problems that came from there. Those upstream statements are used unchanged.

## Check it yourself

Install [elan](https://github.com/leanprover/elan), the Lean version manager, and then:

```bash
git clone https://github.com/blackdromeai-labs/blackdrome-conjectures
cd blackdrome-conjectures
lake exe cache get      # download prebuilt Mathlib
lake build              # compile every statement and every proof
./scripts/verify.sh     # confirm each proof uses only the three standard axioms
```

One proof (`OEIS_A072872_1`) needs more than 14 GB of memory to check.

## What's in the repository

Every result is listed in [`results.csv`](results.csv) with its label, source, formal statement
and proof file. The same results, with plain-English statements alongside the Lean, are on
Hugging Face as [BlackdromeAILabs/blackdrome-conjectures](https://huggingface.co/datasets/BlackdromeAILabs/blackdrome-conjectures).

| Label | Results |
|---|---:|
| First resolution, to our knowledge | 3 |
| Lean-checked | 295 |

```
Blackdrome/
├── Statements/   formal statements of the conjectures
└── Proofs/       one file per result, each ending in `theorem solution`
media/            figures used in this README
docs/             how the system works
results.csv       index of every result
HIGHLIGHTS.md     write-ups of the three highlights
```

## Citation

```bibtex
@software{blackdrome_conjectures_2026,
  author    = {Saxena, Atul and {Blackdrome AI Labs}},
  title     = {Blackdrome Conjectures: Machine-Checked Resolutions of Mathematical Conjectures},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.XXXXXXX},
  url       = {https://github.com/blackdromeai-labs/blackdrome-conjectures}
}
```

## License

[Apache 2.0](LICENSE). Statements taken from formal-conjectures stay under their original
Apache 2.0 license; see [NOTICE](NOTICE).

<p align="center"><picture><source media="(prefers-color-scheme: dark)" srcset="media/logo-light.svg"><img src="media/logo.svg" alt="Blackdrome" width="120"></picture><br><sub>Built by <b>Blackdrome AI Labs</b>.</sub></p>
