# Imported/Rademacher/SignInvariance.lean - Blueprint

## Role

`Imported/Rademacher/SignInvariance` is the probabilistic fixed-sign layer.
It says that for independent symmetric variables, multiplying each coordinate by
a fixed sign pattern does not change the joint law.

## Public Exports

These theorems should be public and should keep the following shape:

```lean
lemma identDistrib_signed_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ}
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (ε : Fin n → Bool) (i : Fin n) :
    IdentDistrib (fun ω => signed (ε i) * Z i ω) (Z i) μ μ

lemma identDistrib_signed_vec
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (ε : Fin n → Bool) :
    IdentDistrib
      (fun ω (i : Fin n) => signed (ε i) * Z i ω)
      (fun ω (i : Fin n) => Z i ω)
      μ μ

theorem sign_flip_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {c : Fin n → ℝ}
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (ε : Fin n → Bool) :
    randL1Norm μ (fun ω => ∑ i, c i * (signed (ε i) * Z i ω)) =
      randL1Norm μ (fun ω => ∑ i, c i * Z i ω)

theorem avg_signed_eq_unsigned
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {c : Fin n → ℝ}
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ) :
    (∑ ε : Fin n → Bool,
      randL1Norm μ (fun ω => ∑ i, c i * (signed (ε i) * Z i ω))) /
        (2 : ℝ) ^ n =
      randL1Norm μ (fun ω => ∑ i, c i * Z i ω)
```

The important freeze point is that `sign_flip_integral_eq` and
`avg_signed_eq_unsigned` are public and do not carry extra integrability
hypotheses.

## Explicit Dependencies

- `identDistrib_signed_mul`
  - allowed project dependencies: `signed`
- `identDistrib_signed_vec`
  - allowed project dependencies: `identDistrib_signed_mul`
- `sign_flip_integral_eq`
  - allowed project dependencies: `identDistrib_signed_vec`
- `avg_signed_eq_unsigned`
  - allowed project dependencies: `sign_flip_integral_eq`

## Why This Boundary Exists

These theorems are exactly the bridge from a deterministic sign average to a
probabilistic integral. They are not product-space symmetrization and they are
not the Khintchine moment computation itself.

## Boundary Rules

- `iIndepFun_differences` does not belong here.
- No fourth-moment or Khintchine proof belongs here.
- No Sperner combinatorics belongs here.

The output of this file is an averaging API that later modules can consume
without reopening the distributional bookkeeping each time.
