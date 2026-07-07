# PhaseReduction.lean - Blueprint

## Role

`Main/PhaseReduction` is an additive layer above the existing orthogonal
estimate. It must treat `orthogonal_modulus_lower_bound` as a black box and
must not change the head/tail, diffuse, one-line, or epsilon-to-modulus proof.

The purpose is to remove the public orthogonality and unit-norm assumptions by
using the standard two-dimensional reduction inside the span of `a` and `b`.

## Public Internal Exports

- `finPhaseDistance`
- `stable_modulus_lower_bound`

## Definitions

```lean
def finPhaseDistance {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  min
    (Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)))
    (Real.sqrt (∑ i, (a i + b i) ^ (2 : ℕ)))
```

This definition is for internal readability. `Showcase.lean` may inline the
same expression so novice-facing theorem statements remain self-contained.

## Main Internal Theorem Shape

```lean
theorem stable_modulus_lower_bound {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ)
    (hA : 0 < A) (hB : B < 1) :
    cStable A B * finPhaseDistance a b ≤ finModulusGap qd a b
```

The exact internal constant name may be adjusted. The public
`StabilityConstant` in `Showcase.lean` should absorb every numerical loss, so
the final novice-facing theorem has no dangling factors such as `Real.sqrt 2`.

## Public Showcase Theorem Shape

```lean
theorem quantitative_stable_phase_retrieval
    {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (ξ i))
    (hIndep : iIndepFun (m := fun _ => inferInstance) ξ ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(ξ i) ^ (2 : ℕ)] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i.val ≠ 0 → 𝔼[|ξ i|] ≤ B)
    (a b : Fin n → ℝ) :
    StabilityConstant A B *
        min
          (Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)))
          (Real.sqrt (∑ i, (a i + b i) ^ (2 : ℕ)))
      ≤
    Real.sqrt (𝔼[(|∑ i, a i • ξ i| - |∑ i, b i • ξ i|) ^ (2 : ℕ)])
```

The old orthogonal theorem may remain available, but the new theorem is the
preferred public stable phase retrieval statement.

## Proof Plan

1. Prove small finite-vector algebra lemmas for `finCoeffL2Sq`, `finCoeffInner`,
   scaling, addition, subtraction, and sign selection.
2. Prove a pointwise real inequality:

   ```lean
   ||x - t * y| - |y - t * x|| ≤ (1 + t) * ||x| - |y||
   ```

   under `0 ≤ t` and `t ≤ 1`.
3. Normalize nonzero vectors and handle zero phase distance as a trivial case.
4. Choose the sign of `b` so that the phase distance is realized by `a - b`.
5. For nonzero phase distance, set

   ```text
   rho = <a, b> / (||a|| * ||b||)
   s   = sqrt(1 - rho^2)
   t   = rho / (1 + s)
   F   = a - t b
   G   = b - t a
   ```

   after normalizing `a` and `b`.
6. Prove `F` and `G` have equal nonzero norm and are orthogonal.
7. Apply `orthogonal_modulus_lower_bound` to `F / ||F||` and `G / ||G||`.
8. Transfer the lower bound back to `a` and `b` using the pointwise inequality
   and homogeneity of `finModulusGap`.
9. Spend any remaining square-root factors inside the internal constant before
   exposing the theorem in `Showcase.lean`.

## Boundary Rules

- Do not modify the existing orthogonal proof.
- Do not expose the reduction parameter `t` in `Showcase.lean`.
- Keep `Showcase.lean` readable for Lean novices: public assumptions first,
  then vectors `a b`, then the single stability inequality.
