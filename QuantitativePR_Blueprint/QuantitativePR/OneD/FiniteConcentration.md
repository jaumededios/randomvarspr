# OneD/FiniteConcentration.lean - Blueprint

## Role

`OneD/FiniteConcentration` is the core finite-support anti-concentration
argument.

## Public Exports

- `symmetrized_small_ball_le`
- `finite_concentration'`

## Inputs

- block data from `OneD/Blocks`
- analytic identities from `Imported/L2Theory`
- product-space symmetrization from `Imported/Symmetrization`
- active-count tails from `Imported/IndicatorTails`
- probabilistic Sperner bound from `Imported/Rademacher/RandomSperner`
- block lower bounds from `Imported/ElementaryBounds`

## Explicit Dependencies

- `symmetrized_small_ball_le`
  - allowed project dependencies:
    `four_etaBlock_M`,
    `exists_block_partition_with_bounds`,
    `finite_projected_sum_two_sided_mass`,
    `chebyshev_active_count`,
    `sperner_sign_flip_bound`
- `finite_concentration'`
  - allowed project dependencies:
    `symmetrized_small_ball_le`

## Proof Phases

1. partition the coordinates into blocks with controlled `l2` mass
2. prove each block sum has nontrivial two-sided mass
3. show many blocks are active with high probability
4. apply the probabilistic Sperner bound on the event of many active blocks
5. combine the active and inactive cases to get the finite small-ball bound

## Boundary Rules

- This file should stop at the symmetrized finite theorem.
- The unsymmetrized final concentration interface belongs in `OneD/Transfer`.
- Any cross-branch corollary for `UniformAB` belongs in `OneD/Cross`.
