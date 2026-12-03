# How Blackdrome agents work

Blackdrome agents are a multi-agent research system built by Blackdrome AI Labs. This page
explains the design at a high level.

<p align="center"><img src="../media/pipeline.gif" alt="Animated diagram of the Blackdrome agents pipeline" width="100%"></p>

```
                 ┌──────────────────────────────┐
                 │        Steering agents       │  set priorities, assign problems,
                 │     (senior strategists)     │  redirect stalled work
                 └──────────────┬───────────────┘
                                │
     ┌──────────────────────────▼──────────────────────────┐
     │                 Shared environment                  │
     │                                                     │
     │   agent   agent   agent   agent   agent   agent  …  │  many agents in parallel,
     │     │       │       │       │       │       │       │  each on its own problem
     │     └───────┴───────┴───┬───┴───────┴───────┘       │
     │                         │                           │
     │                ┌────────▼────────┐                  │
     │                │  Shared brain   │                  │  every insight, lemma and
     │                │ (common memory) │                  │  dead end is written here
     │                └─────────────────┘                  │  and read by every agent
     └──────────────────────────┬──────────────────────────┘
                                │ candidate proof
                 ┌──────────────▼───────────────┐
                 │      Lean 4 verifier gate    │  kernel-checked, standard axioms only
                 └──────────────┬───────────────┘
                                │
                 ┌──────────────▼───────────────┐
                 │      Automated review        │  is the formal statement faithful?
                 └──────────────────────────────┘  is the result new?
```

## One environment, one shared brain

All agents work in the same environment. When an agent proves a lemma, finds a useful
construction, or rules out an approach, it writes that to the shared brain. Every other agent
reads it before starting, so the system learns as it runs, and a technique found on one problem
is reused on the next.

## Senior agents steer the swarm

Steering agents watch the whole run. They decide which problems deserve more effort, move
agents off dead ends, and pass hard problems to more capable solvers with notes on what has
already been tried.

## Lean is the judge

Natural-language mathematics can hide gaps. Here, a result only counts if it compiles as a
complete Lean 4 proof against a fixed formal statement of the conjecture, with no `sorry` and
no axioms beyond Lean's standard three. A proof the kernel accepts is correct.

## Automated review

A separate automated review compares each formal statement with its source and looks for earlier
solutions. Its verdicts vary by result.

## What it produced

- 100+ conjectures solved in 24 hours
- 298 Lean-checked results across 271 problems
- 3 first resolutions, to our knowledge
