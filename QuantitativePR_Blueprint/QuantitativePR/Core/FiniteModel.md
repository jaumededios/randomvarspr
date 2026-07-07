# Core/FiniteModel.lean - Blueprint

## Role

`Core/FiniteModel` is the canonical finite-dimensional coefficient layer.
Once the proof specializes to finitely supported coefficients, this file should
be the single source of truth for the relevant definitions and basic API.

## Public Exports

- `finCoeffL2Sq`, `finCoeffL2Norm`, `finCoeffInner`
- `restrictCoeff`, `tailCoeff`
- `headSetFin`, `aHeadFin`, `bHeadFin`, `aTailFin`, `bTailFin`
- `finD`, `finDH`, `finFrobeniusNormSq`, `finFrobeniusNorm`
- `finLinComb`, `finEps`, `finModulusGap`
- `finCoeffL2Sq_nonneg`, `finFrobeniusNormSq_nonneg`
- `finEps_nonneg`, `finModulusGap_nonneg`
- `headSetFin_card_le_dStar`
- `headSetFin_tail_max_le_lambda`

The following signatures are part of the architectural freeze:

```lean
def restrictCoeff {n : ℕ} (H : Finset (Fin n)) (c : Fin n → ℝ) : Fin n → ℝ
def tailCoeff {n : ℕ} (H : Finset (Fin n)) (c : Fin n → ℝ) : Fin n → ℝ

def finLinComb {A B : ℝ} (qd : QuantitativeData A B)
    {n : ℕ} (c : Fin n → ℝ) : qd.Ω → ℝ

def finEps {A B : ℝ} (qd : QuantitativeData A B)
    {n : ℕ} (a b : Fin n → ℝ) : ℝ

def finModulusGap {A B : ℝ} (qd : QuantitativeData A B)
    {n : ℕ} (a b : Fin n → ℝ) : ℝ

noncomputable def headSetFin (A : ℝ) {n : ℕ}
    (a b : Fin n → ℝ) : Finset (Fin n)
```

`restrictCoeff` keeps the coordinates in `H` and zeros the rest.
`tailCoeff` zeros the coordinates in `H` and keeps the complement.

The two geometric theorems listed above are also part of the freeze. Without
them, `Tail/OneLine` and `Main/UniformAB` would still need to reconstruct
canonical head-set geometry locally.

## Explicit Dependencies

- Every export in this file may depend only on `Core/Defs`.
- `headSetFin_card_le_dStar` must depend only on the definition of `headSetFin`
  and the constants from `Core/Defs`.
- `headSetFin_tail_max_le_lambda` must depend only on `headSetFin`, `aTailFin`,
  `bTailFin`, and `lambda`.

## Boundary Rules

- Above this layer, the natural theorem statements should use `finLinComb`,
  `finEps`, and `finModulusGap`.
- Above this layer, head sets should be `Finset (Fin n)` via `headSetFin`.
- Above this layer, finite head/tail decompositions should use
  `restrictCoeff` and `tailCoeff`.
- Above this layer, the canonical head-set cardinal bound and the canonical tail
  `lambda` bound should be imported from here, not reproved elsewhere.

## Signature Conventions For Downstream Theorems

Every downstream theorem that is fundamentally finite-dimensional should prefer:

```lean
(haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
(hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
(hab : ∑ i, a i * b i = 0)
```

and not:

```lean
(haNorm : some removed padded-coefficient norm statement)
(hbNorm : some removed padded-coefficient norm statement)
(hab : some removed padded-coefficient orthogonality statement)
```

Likewise, theorems about head and tail pieces should be stated in terms of
`restrictCoeff H a` and `tailCoeff H a`, not via ad hoc support-conversion
expressions.

## Downstream Contract

- Keep `finLinComb` / `finEps` / `finModulusGap` as the canonical names.
- Make `headSetFin` the public head-set object.
- Promote `restrictCoeff` from an internal helper to the canonical finite
  restriction API.
- Make `Head`, `Tail`, `OneD`, and `Main` speak `Fin`-native norm hypotheses
  directly.
- Make `headSetFin_card_le_dStar` and `headSetFin_tail_max_le_lambda` the only
  geometric theorems about the canonical head set that downstream files are
  allowed to use.
