import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Standalone comparator challenge: stable phase retrieval

This challenge imports only Mathlib and restates the public theorem type from
`Showcase`. The comparator checks that the public solution module
proves exactly this statement with only the permitted standard axioms.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

variable {Ω : Type*}
         [MeasureSpace Ω]
         [IsProbabilityMeasure (ℙ : Measure Ω)]

-- The explicit stability constant.
def StabilityConstant (A B : ℝ) : ℝ :=
  2 ^ 64 * max (A⁻¹ ^ 10) (A⁻¹ ^ 8 / (1 - B))

variable (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω))
         (hIndep : iIndepFun (fun i => ξ i) ℙ)
         (hMean : ∀ i, 𝔼[ξ i] = 0)
         (hVar : ∀ i, 𝔼[(ξ i : Ω → ℝ) ^ 2] = 1)

-- The closed L² span of the random variables ξᵢ.
def closedSpan (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω)) :
    Submodule ℝ (Lp ℝ 2 (ℙ : Measure Ω)) :=
  (Submodule.span ℝ (Set.range ξ)).topologicalClosure

include hIndep hMean hVar

/-- The closed-span `L²` stable phase retrieval theorem. -/
theorem quantitative_stable_phase_retrieval_L2
    {A B : ℝ}
    (hA : 0 < A) (hB : B < 1)
    (hL1A : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1B : ∀ i, i > 0 → 𝔼[|ξ i|] ≤ B)
    {X Y : Lp ℝ 2 (ℙ : Measure Ω)}
    (hX : X ∈ closedSpan ξ) (hY : Y ∈ closedSpan ξ) :
    min ‖X - Y‖ ‖X + Y‖ ≤ StabilityConstant A B * ‖|X| - |Y|‖ := by
  sorry
