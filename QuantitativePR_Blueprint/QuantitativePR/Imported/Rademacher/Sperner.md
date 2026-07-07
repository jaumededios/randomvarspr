# Imported/Rademacher/Sperner.lean - Blueprint

## Role

`Imported/Rademacher/Sperner` is the deterministic antichain layer.
It should contain only the combinatorics of sign patterns and short intervals.

## Public Exports

- `weighted_sign_interval_antichain`
- `choose_middle_div_two_pow_le`
- `weighted_sign_interval_prob_le_inv_sqrt`

## Explicit Dependencies

- `weighted_sign_interval_antichain`
  - allowed project dependencies:
    `signed`,
    `weightedSignSum`,
    `weightedSignSum_split`,
    `sum_finSuccBool_split`
- `choose_middle_div_two_pow_le`
  - allowed project dependencies: none beyond `Core/Defs`
- `weighted_sign_interval_prob_le_inv_sqrt`
  - allowed project dependencies:
    `weighted_sign_interval_antichain`,
    `choose_middle_div_two_pow_le`

## Why This Boundary Exists

The antichain argument is pointwise and combinatorial. It does not know about
random variables or measures. Keeping it separate makes the later probabilistic
lifting file much smaller and clearer.

## Boundary Rules

- No `IdentDistrib` arguments belong here.
- No active-count probability estimates belong here.
- No integration on the ambient probability space belongs here.
