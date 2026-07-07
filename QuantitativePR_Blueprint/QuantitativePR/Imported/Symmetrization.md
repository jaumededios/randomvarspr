# Imported/Symmetrization.lean - Blueprint

## Role

`Imported/Symmetrization` owns product-space constructions on
`(Omega x Omega, mu.prod mu)`.
This is the natural home for proofs that compare a variable to an independent
copy or turn a non-symmetric problem into a symmetric one by taking
differences.

## Public Exports

The public surface to freeze here is:

```lean
theorem iIndepFun_differences
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (ζ : Fin n → Ω → ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) ζ μ)
    (h_meas : ∀ i, Measurable (ζ i)) :
    iIndepFun (m := fun _ => inferInstance)
      (fun i (p : Ω × Ω) => ζ i p.1 - ζ i p.2) (μ.prod μ)

theorem unsymmetrization_product_space
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (r t : ℝ) (hW : Measurable W) :
    (μ {ω | |W ω - t| ≤ r}) ^ 2 ≤
      (μ.prod μ) {p : Ω × Ω | |W p.1 - W p.2| ≤ 2 * r}

theorem desymmetrization_l1_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (hS : Integrable S μ) :
    randL1Norm (μ.prod μ) (fun p : Ω × Ω => S p.1 - S p.2)
      ≤ 2 * randL1Norm μ S
```

The third theorem is the interface freeze for `ElementaryBounds`.
If it is missing, the later signature rewrite of
`finite_indep_sum_l1_lower` will keep re-encoding the same product-space
triangle argument.

## Explicit Dependencies

- `iIndepFun_differences`
  - allowed project dependencies: none beyond `Core/Defs`
- `unsymmetrization_product_space`
  - allowed project dependencies: none beyond `Core/Defs`
- `desymmetrization_l1_bound`
  - allowed project dependencies: none beyond `Core/Defs`

## Why This Boundary Exists

These lemmas are not about sign-flip invariance.
They are about two independent copies of the ambient probability space.
Putting them under the Rademacher sign-flip layer makes the eventual proof
transfer awkward because product-space symmetrization is reused outside the
sign-flip story.

## Boundary Rules

- No Bool/sign algebra belongs here.
- No active-count or Chebyshev counting lemmas belong here.
- Theorems here may be nearly Mathlib-only; project-specific wrappers should
  depend only on the core and finite-model layers.
- No theorem in another file may appeal to hidden product-space helper lemmas
  living outside this public surface.

## Ownership Rule

If a theorem's main probability space is `μ.prod μ`, it belongs here unless it
is purely a Bernoulli counting lemma.
