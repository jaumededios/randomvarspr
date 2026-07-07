import QuantitativePR.Core.Defs

noncomputable section

open scoped BigOperators

namespace QuantitativePR

/-- Convert a Boolean sign into `±1`. -/
def signed (ε : Bool) : ℝ := if ε then 1 else -1

/-- Weighted sign sum over a finite sign pattern. -/
def weightedSignSum {n : ℕ} (b : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i, signed (ε i) * b i

/-- Split a sign vector on `Fin (n + 1)` into its head bit and tail vector. -/
noncomputable def finSuccBoolEquiv {n : ℕ} : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
  (Fin.consEquiv (fun _ => Bool)).symm

/-- Pointwise split of a weighted sign sum along the first coordinate. -/
theorem weightedSignSum_split {n : ℕ} (b : Fin (n + 1) → ℝ) (p : Bool × (Fin n → Bool)) :
    weightedSignSum b (finSuccBoolEquiv.symm p) =
      signed p.1 * b 0 + weightedSignSum (fun i => b i.succ) p.2 := by
  simp [weightedSignSum, finSuccBoolEquiv, Fin.consEquiv, Fin.sum_univ_succ, signed]

/-- Split the sum over all sign vectors using `finSuccBoolEquiv`. -/
theorem sum_finSuccBool_split {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    (∑ ε : Fin (n + 1) → Bool, F ε) =
      ∑ p : Bool × (Fin n → Bool), F (finSuccBoolEquiv.symm p) := by
  rw [← Equiv.sum_comp finSuccBoolEquiv.symm]

end QuantitativePR
