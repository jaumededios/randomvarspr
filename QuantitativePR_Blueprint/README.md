# Quantitative Phase Retrieval - Blueprint

This folder records the target architecture for the rebuild.

It is intentionally an end-state blueprint, not a mirror of the current stub
layout in the PR. The point of this rewrite is to pick module boundaries that
match the proof flow, so the Lean code only needs to be migrated once.

## Design Principles

- Split lower layers by proof idiom, not by mathematical label alone.
- Make the geometric pipeline `Fin`-native above the algebraic core.
- Split concentration by proof phase: block construction, finite argument,
  transfer, and cross corollaries.
- Keep deterministic sign combinatorics separate from probabilistic lifting.
- Every canonical file must own the public declarations used downstream.
- Re-export shims are forbidden.
- If a theorem is used only inside one file, keep it private in that file.

## Assignment Contract

This blueprint is written for isolated proof-development work.

- Each file should be handoff-ready on its own.
- A worker assigned to one file may add `private` lemmas only in that file.
- Therefore every cross-file dependency must be listed explicitly and exported
  by the owning file.
- If a theorem appears in another file's dependency list, it must appear in the
  owner's `Public Exports`.
- If a file has no public contract of its own, it should not exist.

## Target Structure

```text
QuantitativePR/
  Core/
    Defs.md
    FiniteModel.md
  Imported/
    L2Theory.md
    Symmetrization.md
    IndicatorTails.md
    Rademacher/
      Basic.md
      Moments.md
      SignInvariance.md
      SymmetricSums.md
      Sperner.md
      RandomSperner.md
    ElementaryBounds.md
  Head/
    HeadMatrix.md
  Tail/
    SignMismatch.md
    OneLine.md
  OneD/
    Blocks.md
    FiniteConcentration.md
    Transfer.md
    Cross.md
  Main/
    UniformAB.md
  Showcase.md
```

## Why This Structure

- `Core/Defs` stays as the algebraic and measure-theoretic bedrock.
- `Core/FiniteModel` becomes the canonical home of `finLinComb`, `finEps`,
  `finModulusGap`, `headSetFin`, `restrictCoeff`, `tailCoeff`, and other
  `Fin n`-shaped objects.
- `Core/FiniteModel` also owns the canonical head-set geometry facts such as
  the `dStar` cardinal bound and the `lambda` tail bound for `headSetFin`.
- `Imported/Symmetrization` owns product-space difference constructions such as
  `iIndepFun_differences`; these do not belong to sign-flip invariance.
- `Imported/IndicatorTails` owns Bernoulli/Chebyshev active-count estimates; it
  is logically separate from both symmetrization and Rademacher combinatorics.
- The Rademacher folder is split into deterministic sign algebra
  (`Basic`, `Moments`, `Sperner`) and probabilistic lifting
  (`SignInvariance`, `SymmetricSums`, `RandomSperner`).
- `OneD` is split along the actual proof pipeline instead of a single omnibus
  concentration file.

## Import DAG

```text
Core/Defs
-> Core/FiniteModel

Core/Defs + Core/FiniteModel
-> Imported/L2Theory
-> Imported/Symmetrization

Mathlib
-> Imported/IndicatorTails

Imported/Rademacher/Basic
-> Imported/Rademacher/Moments
-> Imported/Rademacher/SignInvariance
-> Imported/Rademacher/Sperner

Imported/Rademacher/Moments + Imported/Rademacher/SignInvariance
-> Imported/Rademacher/SymmetricSums

Imported/Rademacher/Sperner
+ Imported/Rademacher/SignInvariance
+ Imported/IndicatorTails
-> Imported/Rademacher/RandomSperner

Imported/L2Theory + Imported/Symmetrization
+ Imported/Rademacher/SymmetricSums
-> Imported/ElementaryBounds

Core/FiniteModel + Imported/L2Theory + Imported/ElementaryBounds
-> Head/HeadMatrix

Core/FiniteModel + Imported/L2Theory + Imported/ElementaryBounds
-> Tail/SignMismatch

Head/HeadMatrix + Tail/SignMismatch
-> Tail/OneLine

Core/FiniteModel
-> OneD/Blocks

OneD/Blocks + Imported/L2Theory + Imported/Symmetrization
+ Imported/IndicatorTails + Imported/Rademacher/RandomSperner
+ Imported/ElementaryBounds
-> OneD/FiniteConcentration

OneD/FiniteConcentration + Imported/L2Theory
+ Imported/Symmetrization
-> OneD/Transfer

OneD/Transfer
-> OneD/Cross

Tail/OneLine + OneD/Cross + Imported/L2Theory
-> Main/UniformAB

Main/UniformAB
-> Showcase
```

More explicitly:

- `Imported/L2Theory` imports `Core/Defs` and `Core/FiniteModel`.
- `Imported/Symmetrization` may stay nearly Mathlib-only, but any project
  specializations should depend only on the core layer.
- `Imported/Rademacher/SymmetricSums` imports `Moments` and `SignInvariance`.
- `Imported/Rademacher/RandomSperner` imports `Sperner`,
  `SignInvariance`, and `IndicatorTails`.
- `Imported/ElementaryBounds` imports `L2Theory`, `Symmetrization`,
  and `Rademacher/SymmetricSums`.
- `Head/HeadMatrix` imports `FiniteModel`, `L2Theory`,
  and `ElementaryBounds`.
- `Tail/SignMismatch` imports `FiniteModel`, `L2Theory`,
  and `ElementaryBounds`.
- `Tail/OneLine` imports `HeadMatrix` and `SignMismatch`.
- `OneD/FiniteConcentration` imports `Blocks`, `L2Theory`,
  `Symmetrization`, `IndicatorTails`, `RandomSperner`,
  and `ElementaryBounds`.
- `OneD/Transfer` imports `FiniteConcentration`, `L2Theory`,
  and `Symmetrization`.
- `OneD/Cross` imports `Transfer` and packages the two-sided corollaries used by
  `Main/UniformAB`.
- `Main/UniformAB` should depend on `OneD/Cross` and `Tail/OneLine`, not on the
  internals of the concentration proof.

## Public-Dependency Rule

For this rebuild, the important graph is not only the import DAG. It is the
theorem DAG.

- Each blueprint file must list the public declarations it owns.
- Each public theorem must list the upstream public theorems it is allowed to
  use.
- Those upstream dependencies must already appear in the `Public Exports` of
  their owner files.
- Any same-file helper outside that contract should stay `private`.

This is the condition that lets multiple contributors work independently and
merge without reopening module boundaries.

## Migration Map From The Current PR

- `Imported/ProbabilisticTools` splits into `Imported/Symmetrization` and
  `Imported/IndicatorTails`.
- `Imported/Rademacher/Khintchine` splits into `Basic`, `Moments`,
  and `SymmetricSums`.
- `Imported/Rademacher/SignFlip` becomes `SignInvariance`, except
  `iIndepFun_differences`, which moves to `Symmetrization`.
- `Imported/Rademacher/Sperner` keeps only the deterministic antichain layer;
  the probabilistic sign-averaging theorem moves to `RandomSperner`.
- `OneD/Concentration` splits into `Blocks`, `FiniteConcentration`,
  `Transfer`, and `Cross`.
- Any remaining padded-coefficient API disappears from the canonical tree.

## Interface Freeze Before Signature Rewrite

Before rewriting signatures across the Lean files, the following contracts
should be treated as fixed:

- `Core/FiniteModel` owns `finLinComb`, `finEps`, `finModulusGap`,
  `headSetFin`, `restrictCoeff`, `tailCoeff`,
  `headSetFin_card_le_dStar`, and `headSetFin_tail_max_le_lambda`.
- `Imported/Symmetrization` owns `iIndepFun_differences`,
  `unsymmetrization_product_space`, and the desymmetrization L1 bound.
- `Imported/Rademacher/SignInvariance` owns
  `sign_flip_integral_eq` and `avg_signed_eq_unsigned` as public lemmas.
- `Imported/Rademacher/SymmetricSums` owns
  `indep_symmetric_sum_l1_lower` without explicit integrability hypotheses.
- `Imported/Rademacher/RandomSperner` owns `sperner_sign_flip_bound`.
- `OneD/FiniteConcentration` owns the symmetrized finite estimate.
- `OneD/Transfer` owns `concentration_finitary`.
- `OneD/Cross` owns the diffuse cross branch theorem consumed by
  `Main/UniformAB`.

If those boundaries move during the signature rewrite, the rewrite should stop
and the blueprint should be adjusted first.

## Main Constants

- `K(A,B) := max (4 / A^2) (2 / (1 - B))`
- `theta(A) := A^2 / 8`
- `s0(A) := A^4 / 2^20`
- `lambda(A) := A^3 / 2^20`
- `dStar(A) := 2 + 2^41 / A^6`
- `cCross(A) := A^8 / 2^57`
- `cLine(A,B) := A^2 / (2^8 * dStar(A) * K(A,B))`
- `cOrth(A,B) := (1 / 2) * min(cCross(A), cLine(A,B))`
- `Cexplicit(A,B) := max (2^58 / A^8) (2^9 * dStar(A) * K(A,B) / A^2)`
