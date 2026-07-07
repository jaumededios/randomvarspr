import QuantitativePR.Imported.L2Theory
import QuantitativePR.OneD.Cross
import QuantitativePR.Tail.OneLine

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace QuantitativePR

/-! ### Tail sign dichotomy (dead `_hMass` hypothesis removed) -/

private lemma sixteen_s0_eq_theta_div_32_sq (A : ℝ) :
    16 * s0 A = (theta A / 32) ^ (2 : ℕ) := by
  unfold s0 theta; ring

/-- If the L2-squared norm is below the threshold `16 * s0 A`, the L2 norm is below `theta A / 32`.
    This is the core step converting a squared-norm bound to a norm bound via `√`. -/
private lemma finCoeffL2Norm_lt_of_sq_lt {n : ℕ} (A : ℝ)
    (c : Fin n → ℝ) (h : finCoeffL2Sq c < 16 * s0 A) :
    finCoeffL2Norm c < theta A / 32 := by
  unfold finCoeffL2Norm
  rwa [Real.sqrt_lt (finCoeffL2Sq_nonneg c) (by unfold theta; positivity),
    ← sixteen_s0_eq_theta_div_32_sq]

private theorem tail_sign_dichotomy
    {n : ℕ} (A : ℝ) (H : Finset (Fin n)) (a b : Fin n → ℝ) :
    (16 * s0 A ≤ finCoeffL2Sq (fun i => tailCoeff H a i - tailCoeff H b i) ∧
      16 * s0 A ≤ finCoeffL2Sq (fun i => tailCoeff H a i + tailCoeff H b i))
    ∨
      (∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        finCoeffL2Norm (fun i => tailCoeff H a i - τ * tailCoeff H b i) < theta A / 32) := by
  by_cases hMinus : 16 * s0 A ≤ finCoeffL2Sq (fun i => tailCoeff H a i - tailCoeff H b i)
  · by_cases hPlus : 16 * s0 A ≤ finCoeffL2Sq (fun i => tailCoeff H a i + tailCoeff H b i)
    · exact Or.inl ⟨hMinus, hPlus⟩
    · refine Or.inr ⟨-1, Or.inr rfl, ?_⟩
      have : finCoeffL2Norm (fun i => tailCoeff H a i - -1 * tailCoeff H b i) =
          finCoeffL2Norm (fun i => tailCoeff H a i + tailCoeff H b i) := by congr 1; ext i; ring
      rw [this]; exact finCoeffL2Norm_lt_of_sq_lt A _ (lt_of_not_ge hPlus)
  · refine Or.inr ⟨1, Or.inl rfl, ?_⟩
    have : finCoeffL2Norm (fun i => tailCoeff H a i - 1 * tailCoeff H b i) =
        finCoeffL2Norm (fun i => tailCoeff H a i - tailCoeff H b i) := by congr 1; ext i; ring
    rw [this]; exact finCoeffL2Norm_lt_of_sq_lt A _ (lt_of_not_ge hMinus)

/-! ### One-line branch main (no redundant hypotheses) -/

private theorem one_line_branch_main {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ) (τ : ℝ)
    (hA : 0 < A) (hB : B < 1) (hTau : τ = 1 ∨ τ = -1)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0)
    (hTail : finCoeffL2Norm (fun i => aTailFin A a b i -
        τ * bTailFin A a b i) < theta A / 32) :
    finEps qd a b ≥ cLine A B :=
  headSet_one_line_branch qd a b τ hA hB hTau haNorm hbNorm hab (le_of_lt hTail)

private theorem cLine_le_headBound
    (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) (hB : B < 1) :
    cLine A B ≤ 1 / (dStar A * K A B) := by
  unfold cLine
  have hdK : 0 < dStar A * K A B := by unfold dStar K; positivity
  have hA1 : A < 1 := lt_of_le_of_lt hAB hB
  have hAsq : A ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hA.le hA1.le
  calc A ^ (2 : ℕ) / ((2 : ℝ) ^ (8 : ℕ) * dStar A * K A B)
      ≤ 1 / ((2 : ℝ) ^ (8 : ℕ) * dStar A * K A B) := by
        apply div_le_div_of_nonneg_right hAsq; unfold dStar K; positivity
    _ ≤ 1 / (dStar A * K A B) := by
        apply div_le_div_of_nonneg_left (by positivity) hdK
        nlinarith

/-! ### Main lower bounds (Fin-native, no redundant hypotheses) -/

theorem orthogonal_eps_lower_bound {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ)
    (hA : 0 < A) (hB : B < 1)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) :
    finEps qd a b ≥ min (cCross A) (cLine A B) := by
  set H := headSetFin A a b
  rcases tail_sign_dichotomy A H a b with ⟨hMinus, hPlus⟩ | ⟨τ, hTau, hTail⟩
  · -- Diffuse case: both tails large
    have hMax := headSetFin_tail_max_le_lambda A hA a b
    exact le_trans (min_le_left _ _)
      (diffuse_cross_branch_fin qd hA hB H a b hMinus hPlus hMax haNorm hbNorm hab)
  · -- Concentrated case: one signed tail is small
    exact le_trans (min_le_right _ _)
      (one_line_branch_main qd a b τ hA hB hTau haNorm hbNorm hab hTail)

theorem orthogonal_modulus_lower_bound {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ)
    (hA : 0 < A) (hB : B < 1)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) :
    cOrth A B ≤ finModulusGap qd a b := by
  have hEps := orthogonal_eps_lower_bound qd a b hA hB haNorm hbNorm hab
  have hEM := finEps_le_two_mul_finModulusGap qd a b haNorm hbNorm
  unfold cOrth
  linarith

end QuantitativePR
