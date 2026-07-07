# Imported/Rademacher/SymmetricSums.lean - Blueprint

## Role

`Imported/Rademacher/SymmetricSums` is the deterministic-to-probabilistic lift
for symmetric sums.

## Public Exports

The public theorems should be:

```lean
theorem indep_symmetric_sum_l1_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ) (c : Fin n → ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, Measure.map (Z i) μ = Measure.map (fun ω => -(Z i ω)) μ)
    (h_asm : ∀ i, AEStronglyMeasurable (Z i) μ)
    (h_l2 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1) :
    (1 / 2 : ℝ) * randL1Norm μ
        (fun ω => Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ)))
      ≤ randL1Norm μ (fun ω => ∑ i, c i * Z i ω)

theorem symmetric_khintchine_l1_l2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ) (c : Fin n → ℝ) (A : ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, Measure.map (Z i) μ = Measure.map (fun ω => -(Z i ω)) μ)
    (h_asm : ∀ i, AEStronglyMeasurable (Z i) μ)
    (h_l2 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1)
    (h_l1 : ∀ i, A ≤ ∫ ω, |Z i ω| ∂μ) :
    (A / 2) * Real.sqrt (∑ i, c i ^ (2 : ℕ))
      ≤ randL1Norm μ (fun ω => ∑ i, c i * Z i ω)
```

This freezes the main simplification: no explicit
`h_int` or `h_int_sqrt` hypotheses. They are derived internally from
`h_asm`, `h_l2`, and the probability-space assumptions.

## Explicit Dependencies

- `indep_symmetric_sum_l1_lower`
  - allowed project dependencies:
    `rademacher_l1_lower`,
    `avg_signed_eq_unsigned`
- `symmetric_khintchine_l1_l2`
  - allowed project dependencies:
    `indep_symmetric_sum_l1_lower`

## Why This Boundary Exists

This file consumes two independent ingredients:

- deterministic Rademacher moments from `Moments`
- probabilistic averaging identities from `SignInvariance`

That is exactly why it should be its own module. If these theorems sit back in
`Moments`, the proof boundary is wrong. If they sit back in `SignInvariance`,
the file stops being a clean fixed-sign layer.

## Proof Flow

- pointwise lower bound from `rademacher_l1_lower`
- integrate the pointwise inequality
- use `avg_signed_eq_unsigned` to replace the sign average by the original
  expectation
- derive the `A/2` lower bound once the variables have unit variance and
  uniform L1 lower control

## Ownership Rule

If a theorem simultaneously needs `rademacher_l1_lower` and
`avg_signed_eq_unsigned`, it belongs here.
