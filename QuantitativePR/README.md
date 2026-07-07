# QuantitativePR

This folder contains the Lean formalization of quantitative stable phase
retrieval for independent real random variables. The reviewer-facing entry point
is the top-level [Showcase.lean](../Showcase.lean).

The public file exposes one theorem statement:

- `quantitative_stable_phase_retrieval_L2`: the closed-span `L²` extension for
  countably many random variables.

The public definition

- `closedSpan`

is stated directly in `Showcase.lean`, rather than hidden in an auxiliary file.

## Folder Layout

- `Core/`: basic definitions for finite coefficient models and random-variable
  norms.
- `Imported/`: reusable probability, `L²`, symmetrization, and combinatorial
  estimates.
- `Head/`, `Tail/`, `OneD/`: the finite quantitative proof pipeline.
- `Main/`: assembly of the stable phase retrieval estimate.
- `ShowcaseAux.lean`: proof support for the finite public theorem.
- `ShowcaseLpAux.lean`: proof support for the closed-span `L²` theorem.
- `Comparator/`: standalone Mathlib-only challenge, solution wrapper, and
  comparator config for the public API.

## Useful Entry Points

- [../Showcase.lean](../Showcase.lean): cleaned public API.
- [Comparator/Challenge.lean](Comparator/Challenge.lean): standalone comparator
  challenge importing only Mathlib.
- [Comparator/Solution.lean](Comparator/Solution.lean): wrapper importing
  `Showcase`.
- [Comparator/config.json](Comparator/config.json): comparator configuration.
- [../QuantitativePR_Blueprint/README.md](../QuantitativePR_Blueprint/README.md):
  architectural overview and proof-flow notes.

## Build And Check

From the repository root:

```bash
lake build QuantitativePR
lake build Showcase QuantitativePR.Comparator.Challenge QuantitativePR.Comparator.Solution
```

Run the comparator from the repository root with:

```bash
./scripts/run_local_comparator.sh
```
