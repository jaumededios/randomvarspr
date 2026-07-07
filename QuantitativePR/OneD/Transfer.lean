import QuantitativePR.OneD.FiniteConcentration
import QuantitativePR.Imported.L2Theory
import QuantitativePR.Imported.Symmetrization

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

theorem concentration_finitary
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (s : ℝ) (c : Fin n → ℝ)
    (hs_pos : 0 < s)
    (hs : s ≤ ∑ i, c i ^ (2 : ℕ))
    (hmax : ∀ i, |c i| ≤ lambda0 A s) :
    letI := qd.mΩ
    ∀ t : ℝ, smallBallMass qd.μ (finLinComb qd c) (r0 A s) t ≤ 3 / 8 :=
  finite_concentration' qd hA hB s c hs_pos hs hmax

end QuantitativePR
