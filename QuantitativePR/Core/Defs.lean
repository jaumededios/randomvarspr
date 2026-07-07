import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

structure QuantitativeData (A B : ℝ) (n : ℕ) where
  Ω : Type*
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  ξ : Fin n → Ω → ℝ
  measurable_ξ : ∀ i, Measurable (ξ i)
  indep : iIndepFun (m := fun _ => inferInstance) ξ μ
  mean_zero : ∀ i, ∫ ω, ξ i ω ∂μ = 0
  second_moment : ∀ i, ∫ ω, (ξ i ω) ^ (2 : ℕ) ∂μ = 1
  l1_lower : ∀ i, A ≤ ∫ ω, |ξ i ω| ∂μ
  l1_upper : ∀ i, i.val ≠ 0 → ∫ ω, |ξ i ω| ∂μ ≤ B
  A_lt_one : A < 1
  isProbabilityMeasure : IsProbabilityMeasure μ

lemma QuantitativeData.aestronglyMeasurable {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (i : Fin n) :
    letI := qd.mΩ; AEStronglyMeasurable (qd.ξ i) qd.μ :=
  letI := qd.mΩ
  (qd.measurable_ξ i).aestronglyMeasurable

def K (A B : ℝ) : ℝ := max (4 / A ^ (2 : ℕ)) (2 / (1 - B))

def theta (A : ℝ) : ℝ := A ^ (2 : ℕ) / 8

def s0 (A : ℝ) : ℝ := theta A ^ (2 : ℕ) / 16384

def lambda (A : ℝ) : ℝ := A ^ (3 : ℕ) / (2 : ℝ) ^ (20 : ℕ)

def dStar (A : ℝ) : ℝ := 2 + (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ)

def cCross (A : ℝ) : ℝ := A ^ (8 : ℕ) / (2 : ℝ) ^ (57 : ℕ)

def cLine (A B : ℝ) : ℝ := A ^ (2 : ℕ) / ((2 : ℝ) ^ (8 : ℕ) * dStar A * K A B)

def cOrth (A B : ℝ) : ℝ := (1 / 2 : ℝ) * min (cCross A) (cLine A B)

def Cexplicit (A B : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (58 : ℕ) / A ^ (8 : ℕ))
    ((2 : ℝ) ^ (9 : ℕ) * dStar A * K A B / A ^ (2 : ℕ))

lemma theta_eq (A : ℝ) : theta A = A ^ (2 : ℕ) / 8 := rfl

lemma s0_eq (A : ℝ) : s0 A = A ^ (4 : ℕ) / (2 : ℝ) ^ (20 : ℕ) := by
  unfold s0 theta
  ring

lemma lambda_eq (A : ℝ) : lambda A = A ^ (3 : ℕ) / (2 : ℝ) ^ (20 : ℕ) := rfl

lemma lambda_sq (A : ℝ) : lambda A ^ (2 : ℕ) = A ^ (6 : ℕ) / (2 : ℝ) ^ (40 : ℕ) := by
  unfold lambda
  ring

def randL1Norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, |f ω| ∂μ

def randL2Sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, |f ω| ^ (2 : ℕ) ∂μ

def randL2Norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (randL2Sq μ f)

lemma randL1Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ randL1Norm μ f := by
  unfold randL1Norm
  exact integral_nonneg fun _ => abs_nonneg _

lemma randL2Sq_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ randL2Sq μ f := by
  unfold randL2Sq
  exact integral_nonneg fun _ => sq_nonneg _

def smallBallMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (r t : ℝ) : ℝ :=
  (μ {ω | |X ω - t| ≤ r}).toReal

def concFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ => smallBallMass μ X r t)

end QuantitativePR
