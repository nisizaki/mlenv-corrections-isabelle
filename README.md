# Errors in a Polymorphic Environment Calculus and its Type-Inference Algorithm — Isabelle/HOL formalization

This repository contains the Isabelle/HOL formalization that accompanies the paper

> S. Nishizaki. *Errors in a Polymorphic Environment Calculus and its Type-Inference
> Algorithm, Checked in Isabelle/HOL.* (2026, preprint)

The paper checks the 22 claims of

> S. Nishizaki. A polymorphic environment calculus and its type-inference algorithm.
> *Higher-Order and Symbolic Computation* 13 (2000) 239–278.

It shows errors of that paper by counterexamples and gives minimal corrections.
After the corrections, 20 of the 22 claims hold.
The principal typing theorems (Theorems 9 and 10) fail; there is even a closed program without
a principal typing.
Every result of the paper that is marked as formalized is proved here.
No proof uses `sorry` or an oracle.

The extension of the type system in which the principal typing theorems hold for all terms is
the subject of the companion paper and its repository
[mlenv-principal-typing-isabelle](https://github.com/nisizaki/mlenv-principal-typing-isabelle).

## Requirements

- [Isabelle2025-2](https://isabelle.in.tum.de/) (with the session `HOL-Library`).

## Sessions

| Directory | Session | Contents | Paper |
|---|---|---|---|
| `MLEnv/LambdaEnv2` | `LambdaEnv2_Base` | Base session: abstract rewriting, terms of λenv, weak reduction and confluence, monotypes, simple typing, type substitution, unification (from an earlier formalization by the author of Nishizaki, Publ. RIMS 30 (1994)). | Sec. 2 |
| `MLEnv` | `MLEnv` | The type system of the 2000 paper after the minimal corrections (notes G1–G49), and the counterexamples to its claims. | Sec. 2–4 |

## Building

```
isabelle build -d . -v MLEnv
```

## Main results

Item numbers are those of the 2000 paper.
Section 5 of the paper has the full correspondence table.

| Result | Theory | Isabelle name |
|---|---|---|
| Theorems 9, 10 fail | `MLEnv/Infer` | `Theorem_9_fails`, `Theorem_10_fails`, `Theorem_9_false`, `Theorem_10_false` |
| The restriction of Theorem 9 cannot be extended to let-expressions | `MLEnv/Infer_Examples` | `Theorem_9_fails_let` |
| A closed term without a principal typing | `MLEnv/No_Principal` | `np_no_principal`, `np_infer_fails` |
| Lemma 4 and Theorem 8 fail with the printed closure (note G21) | `MLEnv/Subject_Reduction`, `MLEnv/Infer_Examples` | `G21_Lemma_4_fails`, `G21_M0_untypable`, `G21_infer` |
| Lemma 7 needs separated contexts | `MLEnv/Subject_Reduction` | `Lemma_7_fails_unseparated` |
| The printed unification transformation does not terminate (note G45) | `MLEnv/Unify_Original` | `original_etype2_not_SN` |
| The claims that hold after the corrections | several | `Theorem_1`, …, `Theorem_8`, `Lemma_1`, …, `Lemma_9`, `Proposition_1`, …, `Proposition_3` |
| Theorems 9, 10 for terms without composition | `MLEnv/Infer` | `Theorem_9_comp_free`, `Theorem_10_comp_free` |

## Notes on the comments in the theories

The theories were developed in a private repository.
Their comments refer to development documents that are not part of this repository:

- `md/*.md`: section-by-section notes on the 2000 paper;
- `PLAN.md`, `PRINCIPAL_TYPING.md` and `WORKLOG.md`: the plan and the log of the development.

The revision notes G1–G49 that the comments cite are listed in Appendix A of the paper.
The comments "decision n of PLAN.md" explain design choices; Section 5 of the paper
describes them.

The formalization was developed with the help of Claude Code, an AI assistant.

## License

BSD 3-Clause License. See `LICENSE`.
