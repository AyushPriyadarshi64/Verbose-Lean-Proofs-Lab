# Verbose Lean Proofs Lab

My solutions to the twelve exercise sheets of *Introduction to proofs with Lean*, written in
[Verbose Lean](https://github.com/PatrickMassot/verbose-lean4/), a controlled natural language
for Lean 4 in which proofs read like textbook mathematics. Each Lean proof is accompanied by
handwritten versions of the same arguments.

The sheets run from basic logic to real analysis: algebraic computation, quantifiers,
implication and equivalence, conjunction and disjunction, limits of sequences, subsequences
and Cauchy sequences, negation, excluded middle and contradiction, and a final sheet on
continuity, suprema and the Intermediate Value Theorem.

**Status:** all 89 exercises across sheets 1–12 are solved, with no `sorry` remaining.

## Contents

| Sheet | File | Topic |
|---|---|---|
| 1 | `Exercises/f01_equalities_inequalities.lean` | Computations, equalities and inequalities |
| 2 | `Exercises/f02_forall.lean` | Universal quantifier |
| 3 | `Exercises/f03_exists.lean` | Existential quantifier |
| 4 | `Exercises/f04_implication_equivalence.lean` | Implications and equivalences |
| 5 | `Exercises/f05_or.lean` | Disjunctions |
| 6 | `Exercises/f06_and.lean` | Conjunctions |
| 7 | `Exercises/f07_limit_sequence.lean` | Convergent sequences |
| 8 | `Exercises/f08_subsequences.lean` | Subsequences, cluster points and Cauchy sequences |
| 9 | `Exercises/f09_elementary_negation.lean` | Negations |
| 10 | `Exercises/f10_excluded_middle.lean` | Excluded middle, contradiction and contraposition |
| 11 | `Exercises/f11_negation_limits_sequences.lean` | Negation and limits of sequences |
| 12 | `Exercises/f12_final.lean` | The grand finale: continuity, suprema, Intermediate Value Theorem |

Other files:

- `Mathematical Proofs/`: handwritten proofs for Labs 1–10.
- `ProofsWithLean/`: the support library used by the sheets (definitions and notation for
  sequences, limits, gcd and negation).
- `draft-guide..md`: a reference guide to Verbose Lean's English syntax.

## Building

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The project uses
Lean `v4.26.0` (pinned in `lean-toolchain`).

```bash
./build.sh
```

This runs `lake update`, downloads the prebuilt Mathlib cache with `lake exe cache get`, and then
runs `lake build`. To check a single sheet:

```bash
lake env lean Exercises/f12_final.lean
```

## Credits

The exercise sheets and the Verbose Lean library are not my work. The solutions and handwritten
proofs are.

- **Patrick Massot** wrote the exercises and Verbose Lean
  ([PatrickMassot/proofs_with_lean](https://github.com/PatrickMassot/proofs_with_lean)), for
  the course *Logique et démonstrations assistées par ordinateur* at Université Paris-Saclay. The
  exercises were designed with Frédéric Bourgeois, Christine Paulin-Mohring and Valérie de
  Clippel.
- **Siddhartha Gadgil** translated the remaining French text to English and migrated the project
  to a recent Lean version
  ([siddhartha-gadgil/proofs_with_verbose_lean](https://github.com/siddhartha-gadgil/proofs_with_verbose_lean)).
  This repository is a copy of that version.
