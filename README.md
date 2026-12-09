# Errors, Corrections and Principal Typings in a Polymorphic Environment Calculus — Isabelle/HOL formalization

This repository contains the Isabelle/HOL formalization that accompanies the paper

> S. Nishizaki. *Errors, Corrections and Principal Typings in a Polymorphic Environment
> Calculus, Checked in Isabelle/HOL.* (2026, preprint)

The paper studies the type system of

> S. Nishizaki. A polymorphic environment calculus and its type-inference algorithm.
> *Higher-Order and Symbolic Computation* 13 (2000) 239–278.

It shows errors of that paper by counterexamples, corrects its type system, extends it,
and proves the properties of the extended system, including the principal typing theorems.
Every result of the paper that is marked as formalized is proved here.
No proof uses `sorry` or an oracle.

## Requirements

- [Isabelle2025-2](https://isabelle.in.tum.de/) (with the session `HOL-Library`).

## Sessions

| Directory | Session | Contents | Paper |
|---|---|---|---|
| `MLEnv/LambdaEnv2` | `LambdaEnv2_Base` | Base session: abstract rewriting, terms of λenv, weak reduction and confluence, monotypes, simple typing, type substitution, unification (from an earlier formalization by the author of Nishizaki, Publ. RIMS 30 (1994)). | Sec. 2 |
| `MLEnv` | `MLEnv` | The type system of the 2000 paper after the minimal corrections (notes G1–G49), and the counterexamples to its claims. | Sec. 2–4 |
| `MLEnv2` | `MLEnv2` | The extended type system (notes H1–H23): subject reduction, type inference, and the principal typing Theorems 9 and 10 for all terms. | Sec. 4–5 |
| `MLEnvCmp` | `MLEnvCmp` | The extended system types every term that the paper's system types, with the same type. | Sec. 5.8 |

## Building

```
isabelle build -d . -v MLEnv MLEnvCmp
```

`MLEnvCmp` depends on `MLEnv2`, so this command builds all four sessions.
The script `tools/check_copies.sh` checks that

- the theories `MLEnvCmp/P1_*.thy` are copies of the theories of `MLEnv` with only the theory
  name and the imports changed, and
- the theories `Untyped`, `Lambda_Calculus`, `Semantics` and `Unify` of `MLEnv2` are identical
  to those of `MLEnv`.

## Main results

Item numbers are those of the 2000 paper.
New items have suffix numbers (for example Lemma 8.1).
Section 6 of the paper has the full correspondence table.

| Result | Theory | Isabelle name |
|---|---|---|
| Theorems 9, 10 fail in the paper's system | `MLEnv/Infer` | `Theorem_9_fails`, `Theorem_10_fails` |
| A closed term without a principal typing | `MLEnv/No_Principal` | `np_no_principal`, `np_infer_fails` |
| Lemma 4 and Theorem 8 fail with the printed closure (note G21) | `MLEnv/Subject_Reduction`, `MLEnv/Infer_Examples` | `G21_Lemma_4_fails`, `G21_infer` |
| The printed unification transformation does not terminate (note G45) | `MLEnv/Unify_Original` | `original_etype2_not_SN` |
| Monotonicity of the closure (Lemma 8.1) | `MLEnv2/Syntax_Directed` | `closure_ssubst_mono` |
| Subject reduction (Theorem 2) | `MLEnv2/Subject_Reduction` | `Theorem_2` |
| Termination and soundness of `infer` (Theorems 6–8) | `MLEnv2/Infer` | `Theorem_6`, `Theorem_7`, `Theorem_8` |
| Principal typing (Theorems 9, 10) | `MLEnv2/Infer` | `Theorem_9`, `Theorem_10` |
| The extended system contains the paper's system | `MLEnvCmp/Paper_Comparison` | `p1_sdtyping_emb`, `p1_mltyping_emb` |

## Notes on the comments in the theories

The theories were developed in a private repository.
Their comments refer to development documents that are not part of this repository:

- `md/*.md`: section-by-section notes on the 2000 paper;
- `PLAN.md`, `PRINCIPAL_TYPING.md` and `WORKLOG.md`: the plan and the log of the development.

The revision notes G1–G49 (corrections of the 2000 paper) and H1–H23 (the extension) that
the comments cite are listed in Appendix A of the paper.
The comments "decision n of PLAN.md" explain design choices; Section 6 of the paper
describes them.

The formalization was developed with the help of Claude Code, an AI assistant.

## License

BSD 3-Clause License. See `LICENSE`.
