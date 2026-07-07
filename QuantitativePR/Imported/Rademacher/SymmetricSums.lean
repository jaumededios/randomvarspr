import QuantitativePR.Imported.Rademacher.Moments
import QuantitativePR.Imported.Rademacher.SignInvariance

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-! ### Integrability helpers -/

/-- L² integrability implies L¹ integrability on a probability space.
Thin wrapper around `MemLp.integrable` and `memLp_two_iff_integrable_sq`. -/
private lemma integrable_of_l2_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h_l2 : ∫ ω, (f ω) ^ (2 : ℕ) ∂μ = 1) :
    Integrable f μ := by
  have h_sq_int : Integrable (fun ω => f ω ^ (2 : ℕ)) μ := by
    by_contra h; simp [integral_undef h] at h_l2
  exact ((memLp_two_iff_integrable_sq hf).mpr h_sq_int).integrable (by norm_num)

private lemma integrable_signed_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n : ℕ} {Z : Fin n → Ω → ℝ} {c : Fin n → ℝ}
    (h_asm : ∀ i, AEStronglyMeasurable (Z i) μ)
    (h_l2 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1)
    (ε : Fin n → Bool) :
    Integrable (fun ω => |∑ i, c i * (signed (ε i) * Z i ω)|) μ := by
  apply Integrable.abs; apply integrable_finset_sum; intro i _
  have : Integrable (fun ω => c i * signed (ε i) * Z i ω) μ :=
    (integrable_of_l2_eq_one (h_asm i) (h_l2 i)).const_mul _
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

private lemma integrable_sqrt_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {n : ℕ} {Z : Fin n → Ω → ℝ} {c : Fin n → ℝ}
    (h_asm : ∀ i, AEStronglyMeasurable (Z i) μ)
    (h_l2 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1) :
    Integrable (fun ω => Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ))) μ := by
  have h_asm_sqrt : AEStronglyMeasurable
      (fun ω => Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ))) μ := by
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _; exact ((h_asm i).const_mul (c i)).pow _
  apply Integrable.mono'
    (integrable_finset_sum _ (fun i _ =>
      ((integrable_of_l2_eq_one (h_asm i) (h_l2 i)).abs.const_mul |c i|)))
    h_asm_sqrt
  · apply Filter.Eventually.of_forall; intro ω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ))
        ≤ ∑ i, |c i * Z i ω| := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg (fun i _ => abs_nonneg (c i * Z i ω)))]
          apply Real.sqrt_le_sqrt
          calc ∑ i, (c i * Z i ω) ^ (2 : ℕ)
              = ∑ i, |c i * Z i ω| ^ (2 : ℕ) := by
                congr 1; ext i; exact (sq_abs _).symm
            _ ≤ (∑ i, |c i * Z i ω|) ^ (2 : ℕ) :=
                Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
      _ = ∑ i, |c i| * |Z i ω| := by congr 1; ext i; exact abs_mul _ _

/-! ### Pointwise Khintchine -/

private lemma pointwise_khintchine {n : ℕ} (c : Fin n → ℝ)
    {Ω : Type*} (Z : Fin n → Ω → ℝ) (ω : Ω) :
    (1 / 2 : ℝ) * Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ)) ≤
    (∑ ε : Fin n → Bool, |∑ i, signed (ε i) * (c i * Z i ω)|) / (2 : ℝ) ^ n := by
  have h := rademacher_l1_lower n (fun i => c i * Z i ω)
  simp only [weightedSignSum] at h
  exact h

/-! ### Main theorems -/

set_option maxHeartbeats 400000 in
-- sign-flip averaging + pointwise Khintchine involves large term unification
/-- Lower `L¹` bound for sums of independent symmetric coordinates. -/
theorem indep_symmetric_sum_l1_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ) (c : Fin n → ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, Measure.map (Z i) μ = Measure.map (fun ω => -(Z i ω)) μ)
    (h_asm : ∀ i, AEStronglyMeasurable (Z i) μ)
    (h_l2 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1) :
    (1 / 2 : ℝ) * randL1Norm μ
        (fun ω => Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ)))
      ≤ randL1Norm μ (fun ω => ∑ i, c i * Z i ω) := by
  have h_meas : ∀ i, AEMeasurable (Z i) μ := fun i => (h_asm i).aemeasurable
  have h_int := integrable_signed_sum (c := c) h_asm h_l2
  have h_int_sqrt := integrable_sqrt_sum (c := c) h_asm h_l2
  -- Unfold randL1Norm
  unfold randL1Norm
  simp_rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  -- Use sign-flip invariance: each ε gives the same integral
  have havg := avg_signed_eq_unsigned h_indep h_symm h_meas (c := c)
  unfold randL1Norm at havg
  rw [← havg]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [← integral_finset_sum _ (fun ε _ => h_int ε)]
  rw [le_div_iff₀ h2n_pos, mul_comm]
  rw [← integral_const_mul (1 / 2 : ℝ), ← integral_const_mul ((2 : ℝ) ^ n)]
  apply integral_mono
    ((h_int_sqrt.const_mul _).const_mul _)
    (integrable_finset_sum _ (fun ε _ => h_int ε))
  intro ω
  have hmul : ∀ ε : Fin n → Bool, (∑ i, c i * (signed (ε i) * Z i ω)) =
      (∑ i, signed (ε i) * (c i * Z i ω)) := by
    intro ε; congr 1; ext i; ring
  simp_rw [hmul]
  have hle := (le_div_iff₀ h2n_pos).mp (pointwise_khintchine c Z ω)
  linarith

/-! ### Cauchy-Schwarz helpers for Khintchine L1-L2 -/

private lemma cs_sq_bound {n : ℕ} (c z : Fin n → ℝ) :
    (∑ i, c i ^ (2 : ℕ) * |z i|) ^ (2 : ℕ) ≤
      (∑ i, c i ^ (2 : ℕ)) * (∑ i, (c i * z i) ^ (2 : ℕ)) := by
  calc (∑ i, c i ^ (2 : ℕ) * |z i|) ^ (2 : ℕ)
      = (∑ i ∈ Finset.univ, |c i| * (|c i| * |z i|)) ^ (2 : ℕ) := by
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [← sq_abs (c i)]; ring
    _ ≤ (∑ i ∈ Finset.univ, |c i| ^ (2 : ℕ)) *
        (∑ i ∈ Finset.univ, (|c i| * |z i|) ^ (2 : ℕ)) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, c i ^ (2 : ℕ)) * (∑ i, (c i * z i) ^ (2 : ℕ)) := by
      congr 1
      · apply Finset.sum_congr rfl; intro i _; exact sq_abs _
      · apply Finset.sum_congr rfl; intro i _
        rw [mul_pow, sq_abs, sq_abs]; ring

private lemma sqrt_weighted_sq_lower {n : ℕ} (c z : Fin n → ℝ)
    (hV : 0 < ∑ i, c i ^ (2 : ℕ)) :
    (∑ i, c i ^ (2 : ℕ) * |z i|) / Real.sqrt (∑ i, c i ^ (2 : ℕ))
      ≤ Real.sqrt (∑ i, (c i * z i) ^ (2 : ℕ)) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hV)]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [← Real.sqrt_sq
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  exact Real.sqrt_le_sqrt (by nlinarith [cs_sq_bound c z])

set_option maxHeartbeats 400000 in
-- Cauchy-Schwarz chain with sqrt/integral interplay requires extended unification
/-- Khintchine lower bound under unit variance and uniform `L¹` control. -/
theorem symmetric_khintchine_l1_l2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ) (c : Fin n → ℝ) (A : ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, Measure.map (Z i) μ = Measure.map (fun ω => -(Z i ω)) μ)
    (h_asm : ∀ i, AEStronglyMeasurable (Z i) μ)
    (h_l2 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1)
    (h_l1 : ∀ i, A ≤ ∫ ω, |Z i ω| ∂μ) :
    (A / 2) * Real.sqrt (∑ i, c i ^ (2 : ℕ))
      ≤ randL1Norm μ (fun ω => ∑ i, c i * Z i ω) := by
  by_cases hA : A ≤ 0
  · calc (A / 2) * Real.sqrt (∑ i, c i ^ (2 : ℕ))
        ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg <;> [linarith; exact Real.sqrt_nonneg _]
      _ ≤ _ := randL1Norm_nonneg μ _
  push_neg at hA
  by_cases hV : ∑ i, c i ^ (2 : ℕ) = 0
  · simp only [hV, Real.sqrt_zero, mul_zero]; exact randL1Norm_nonneg μ _
  have hV_pos : 0 < ∑ i, c i ^ (2 : ℕ) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hV)
  have h_meas : ∀ i, AEMeasurable (Z i) μ := fun i => (h_asm i).aemeasurable
  -- Step 1: indep_symmetric_sum_l1_lower
  have h_isll := indep_symmetric_sum_l1_lower μ Z c h_indep h_symm h_asm h_l2
  -- Step 2: Show A * √(∑cᵢ²) ≤ randL1Norm μ (√(∑(cᵢZᵢ)²))
  suffices hsuff : A * Real.sqrt (∑ i, c i ^ (2 : ℕ))
      ≤ randL1Norm μ (fun ω => Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ))) by
    calc (A / 2) * Real.sqrt (∑ i, c i ^ (2 : ℕ))
        = (1 / 2) * (A * Real.sqrt (∑ i, c i ^ (2 : ℕ))) := by ring
      _ ≤ (1 / 2) * randL1Norm μ
            (fun ω => Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ))) := by linarith
      _ ≤ randL1Norm μ (fun ω => ∑ i, c i * Z i ω) := h_isll
  unfold randL1Norm
  simp_rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  set V := ∑ i, c i ^ (2 : ℕ)
  have h_int_abs : ∀ i, Integrable (fun ω => |Z i ω|) μ :=
    fun i => (integrable_of_l2_eq_one (h_asm i) (h_l2 i)).abs
  have h_lower : (∑ i, c i ^ (2 : ℕ) * ∫ ω, |Z i ω| ∂μ) / Real.sqrt V
      ≤ ∫ ω, Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ)) ∂μ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hV_pos)]
    have h_eq : ∑ i, c i ^ (2 : ℕ) * ∫ ω, |Z i ω| ∂μ =
        ∫ ω, ∑ i, c i ^ (2 : ℕ) * |Z i ω| ∂μ := by
      simp_rw [← integral_const_mul (μ := μ)]
      exact (integral_finset_sum _ (fun i _ => (h_int_abs i).const_mul _)).symm
    rw [h_eq, mul_comm, ← integral_const_mul (μ := μ)]
    apply integral_mono
    · exact integrable_finset_sum _ (fun i _ => (h_int_abs i).const_mul _)
    · exact (integrable_sqrt_sum h_asm h_l2).const_mul _
    intro ω
    have h := sqrt_weighted_sq_lower c (fun i => Z i ω) hV_pos
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hV_pos)] at h; linarith
  have hSV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  calc A * Real.sqrt V
      ≤ (∑ i, c i ^ (2 : ℕ) * ∫ ω, |Z i ω| ∂μ) / Real.sqrt V := by
        rw [le_div_iff₀ hSV]
        calc A * Real.sqrt V * Real.sqrt V
            = A * (Real.sqrt V * Real.sqrt V) := by ring
          _ = A * V := by rw [Real.mul_self_sqrt (le_of_lt hV_pos)]
          _ = ∑ i, A * c i ^ (2 : ℕ) := by rw [Finset.mul_sum]
          _ ≤ ∑ i, c i ^ (2 : ℕ) * ∫ ω, |Z i ω| ∂μ := by
            apply Finset.sum_le_sum; intro i _
            nlinarith [h_l1 i, sq_nonneg (c i)]
    _ ≤ ∫ ω, Real.sqrt (∑ i, (c i * Z i ω) ^ (2 : ℕ)) ∂μ := h_lower

end QuantitativePR
