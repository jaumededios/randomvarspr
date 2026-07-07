import QuantitativePR.ShowcaseLpAux
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePR

-- Fix a probability space (Ω, ℙ)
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

theorem quantitative_stable_phase_retrieval_L2
    {A B : ℝ}
    (hA : 0 < A) (hB : B < 1)
    (hL1A : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1B : ∀ i, i > 0 → 𝔼[|ξ i|] ≤ B)
    {X Y : Lp ℝ 2 (ℙ : Measure Ω)}
    (hX : X ∈ closedSpan ξ) (hY : Y ∈ closedSpan ξ) :
    min ‖X - Y‖ ‖X + Y‖ ≤ StabilityConstant A B * ‖|X| - |Y|‖ := by
  convert quantitative_stable_phase_retrieval_L2_aux
      ξ (fun i => (Lp.stronglyMeasurable (ξ i)).measurable) hIndep hMean
      (fun i => by simpa [Pi.pow_apply] using hVar i)
      hA hB hL1A
      (fun i hi => hL1B i (Nat.pos_of_ne_zero hi)) X Y hX hY using 1
  simp only [StabilityConstant, Int.reduceNeg, zpow_neg, inv_pow]
  rfl
