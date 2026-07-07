import QuantitativePR.Core.FiniteModel
import QuantitativePR.Imported.ElementaryBounds
import QuantitativePR.Imported.L2Theory
import Mathlib.Probability.Independence.Integration

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace QuantitativePR

/-! ### Helper lemmas for probes -/

-- to_mathlib: Mathlib/Analysis/SpecialFunctions/Sign
private lemma mul_real_sign (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, mul_neg_one, abs_of_neg hx]
  · simp
  · rw [Real.sign_of_pos hx, mul_one, abs_of_pos hx]

-- to_mathlib: Mathlib/Analysis/SpecialFunctions/Sign
private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; norm_num
  · simp
  · rw [Real.sign_of_pos hx]; norm_num

private lemma abs_sq_sub_one_ge (x : ℝ) :
    abs (abs x - 1) ≤ |x ^ (2 : ℕ) - 1| := by
  rw [(sq_abs x).symm]
  have : |x| ^ (2 : ℕ) - 1 = (|x| - 1) * (|x| + 1) := by ring
  rw [this, abs_mul]
  calc abs (|x| - 1) = abs (|x| - 1) * 1 := (mul_one _).symm
    _ ≤ abs (|x| - 1) * abs (|x| + 1) :=
        mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg x])
          (abs_nonneg _)

-- to_mathlib: Mathlib/MeasureTheory/Function/SpecialFunctions/Basic
private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact measurable_const.ite measurableSet_Iio
    (measurable_const.ite measurableSet_Ioi measurable_const)

private lemma aestronglyMeasurable_sign_comp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω => Real.sign (f ω)) μ :=
  measurable_real_sign.aestronglyMeasurable.comp_aemeasurable hf.aemeasurable

private lemma probReal_univ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 :=
  MeasureTheory.probReal_univ

/-! ### Probes (factored) -/

private theorem exists_linear_probe_factored
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hξ_meas : AEStronglyMeasurable ξ μ)
    (hξ_int : Integrable ξ μ)
    (hmean : ∫ ω, ξ ω ∂μ = 0)
    (hl1 : A ≤ ∫ ω, |ξ ω| ∂μ) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∫ ω, g (ξ ω) ∂μ = 0) ∧
      (∫ ω, ξ ω * g (ξ ω) ∂μ = 1) ∧
      (∀ x, |g x| ≤ 2 / A) := by
  set denom := ∫ ω, |ξ ω| ∂μ
  set cc := ∫ ω, Real.sign (ξ ω) ∂μ
  have hd : 0 < denom := lt_of_lt_of_le hA hl1
  have hcc : |cc| ≤ 1 := calc
    |cc| ≤ ∫ ω, |Real.sign (ξ ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, 1 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_const 1) (ae_of_all _ fun ω => abs_real_sign_le_one (ξ ω))
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hS_int : Integrable (fun ω => Real.sign (ξ ω)) μ :=
    (integrable_const 1).mono' (aestronglyMeasurable_sign_comp hξ_meas)
      (ae_of_all _ fun ω => by simp [Real.norm_eq_abs, abs_real_sign_le_one])
  refine ⟨fun x => (Real.sign x - cc) / denom,
          (measurable_real_sign.sub measurable_const).div_const _,
          ?_, ?_, ?_⟩
  · rw [integral_div, integral_sub hS_int (integrable_const cc), integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  · have : Integrable (fun ω => ξ ω * Real.sign (ξ ω)) μ := by
      convert hξ_int.abs using 1; ext ω; exact mul_real_sign (ξ ω)
    rw [show (fun ω => ξ ω * ((Real.sign (ξ ω) - cc) / denom)) =
      fun ω => (ξ ω * Real.sign (ξ ω) - ξ ω * cc) / denom from by ext; ring]
    rw [integral_div, integral_sub this (hξ_int.mul_const cc), integral_mul_const,
      show ∫ ω, ξ ω * Real.sign (ξ ω) ∂μ = denom from by
        congr 1; ext; exact mul_real_sign _]
    rw [hmean, zero_mul, sub_zero, div_self (ne_of_gt hd)]
  · intro x; simp only [abs_div, abs_of_pos hd]
    calc |Real.sign x - cc| / denom
        ≤ (1 + 1) / denom := by
          apply div_le_div_of_nonneg_right _ hd.le
          exact (abs_sub _ _).trans (by linarith [abs_real_sign_le_one x])
      _ ≤ 2 / A := by
          norm_num; exact div_le_div_of_nonneg_left (by norm_num) hA hl1

private theorem exists_quadratic_probe_factored
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ) (B : ℝ)
    (hξ_meas : AEStronglyMeasurable ξ μ)
    (hξ_int : Integrable ξ μ)
    (hξ2_int : Integrable (fun ω => ξ ω ^ (2 : ℕ)) μ)
    (_ : ∫ ω, ξ ω ∂μ = 0)
    (hl2 : ∫ ω, ξ ω ^ (2 : ℕ) ∂μ = 1)
    (hl1_upper : ∫ ω, |ξ ω| ∂μ ≤ B)
    (hB : B < 1) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∫ ω, g (ξ ω) ∂μ = 0) ∧
      (∫ ω, (ξ ω ^ (2 : ℕ) - 1) * g (ξ ω) ∂μ = 1) ∧
      (∀ x, |g x| ≤ 2 / (1 - B)) := by
  set η := fun ω => ξ ω ^ (2 : ℕ) - 1
  set denom := ∫ ω, |η ω| ∂μ
  set cc := ∫ ω, Real.sign (η ω) ∂μ
  have hη_int : Integrable η μ := hξ2_int.sub (integrable_const 1)
  have h1B : 0 < 1 - B := by linarith
  have hdl : 1 - B ≤ denom := by
    have h1 : |∫ ω, (|ξ ω| - 1) ∂μ| ≤ denom := le_trans abs_integral_le_integral_abs <|
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hη_int.abs
        (ae_of_all _ fun ω => abs_sq_sub_one_ge (ξ ω))
    have h2 : ∫ ω, (|ξ ω| - 1) ∂μ = ∫ ω, |ξ ω| ∂μ - 1 := by
      rw [integral_sub hξ_int.abs (integrable_const 1), integral_const,
        probReal_univ, one_smul]
    linarith [neg_abs_le (∫ ω, (|ξ ω| - 1) ∂μ)]
  have hd : 0 < denom := lt_of_lt_of_le h1B hdl
  have hη_asm : AEStronglyMeasurable η μ := (hξ_meas.pow 2).sub aestronglyMeasurable_const
  have hT_int : Integrable (fun ω => Real.sign (η ω)) μ :=
    (integrable_const 1).mono' (aestronglyMeasurable_sign_comp hη_asm)
      (ae_of_all _ fun ω => by simp [Real.norm_eq_abs, abs_real_sign_le_one])
  have hcc : |cc| ≤ 1 := calc
    |cc| ≤ ∫ ω, |Real.sign (η ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, 1 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_const 1) (ae_of_all _ fun ω => abs_real_sign_le_one (η ω))
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hηT_int : Integrable (fun ω => η ω * Real.sign (η ω)) μ := by
    convert hη_int.abs using 1; ext; exact mul_real_sign _
  refine ⟨fun x => (Real.sign (x ^ (2 : ℕ) - 1) - cc) / denom,
    ((measurable_real_sign.comp ((measurable_id.pow_const 2).sub measurable_const)).sub
      measurable_const).div_const _, ?_, ?_, ?_⟩
  · rw [integral_div, integral_sub hT_int (integrable_const cc), integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  · rw [show (fun ω => (ξ ω ^ (2 : ℕ) - 1) *
      ((Real.sign (ξ ω ^ (2 : ℕ) - 1) - cc) / denom)) =
      fun ω => (η ω * Real.sign (η ω) - η ω * cc) / denom from by ext; ring]
    rw [integral_div, integral_sub hηT_int (hη_int.mul_const cc), integral_mul_const,
      show ∫ ω, η ω * Real.sign (η ω) ∂μ = denom from by
        congr 1; ext; exact mul_real_sign _]
    have : ∫ ω, η ω ∂μ = 0 := by
      rw [integral_sub hξ2_int (integrable_const 1),
          integral_const, probReal_univ, one_smul, hl2, sub_self]
    rw [this, zero_mul, sub_zero, div_self (ne_of_gt hd)]
  · intro x; simp only [abs_div, abs_of_pos hd]
    calc |Real.sign (x ^ (2 : ℕ) - 1) - cc| / denom
        ≤ (1 + 1) / denom := by
          apply div_le_div_of_nonneg_right _ hd.le
          exact (abs_sub _ _).trans (by
            linarith [abs_real_sign_le_one (x ^ (2 : ℕ) - 1)])
      _ ≤ 2 / (1 - B) := by
          norm_num; exact div_le_div_of_nonneg_left (by norm_num) h1B hdl

-- Note: this is a special case of MeasureTheory.MemLp.integrable_mul
/-- Product of two L² random variables is L¹. -/
private lemma integrable_mul_of_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf2 : Integrable (fun ω => f ω ^ (2 : ℕ)) μ)
    (hg2 : Integrable (fun ω => g ω ^ (2 : ℕ)) μ) :
    Integrable (fun ω => f ω * g ω) μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2).integrable_mul
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg2)

/-! ### Independence helpers for entry bounds -/

/-- R = ∑_{k≠i} c_k * ξ_k is independent of g(ξ_i). -/
private lemma indepFun_rest_gxi {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (c : Fin n → ℝ) (i : Fin n) (g : ℝ → ℝ) (hg : Measurable g) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure;
    IndepFun (fun ω => ∑ k ∈ Finset.univ.erase i, c k * qd.ξ k ω)
      (fun ω => g (qd.ξ i ω)) qd.μ := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  have hdisjoint : Disjoint (Finset.univ.erase i) ({i} : Finset (Fin n)) := by
    simp [Finset.disjoint_left]
  have htuple := qd.indep.indepFun_finset _ _ hdisjoint (fun k => qd.measurable_ξ k)
  let F : (↥(Finset.univ.erase i) → ℝ) → ℝ := fun x =>
    ∑ k : ↥(Finset.univ.erase i), c k * x k
  let G : (↥(({i} : Finset (Fin n))) → ℝ) → ℝ := fun x =>
    g (x ⟨i, Finset.mem_singleton_self i⟩)
  have hFm : Measurable F := Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (measurable_pi_apply k)
  have hGm : Measurable G := hg.comp (measurable_pi_apply _)
  exact (htuple.comp hFm hGm).congr
    (ae_of_all _ fun ω => by
      simp only [F, Function.comp_def, Finset.univ_eq_attach,
        Finset.sum_attach (f := fun k => c ↑k * qd.ξ ↑k ω)])
    (ae_of_all _ fun ω => by simp only [G, Function.comp_def])

/-- ∫ (finLinComb c)² · g(ξᵢ) = cᵢ² when g is a quadratic probe for ξᵢ. -/
private lemma integral_sq_finLinComb_probe {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (c : Fin n → ℝ) (i : Fin n)
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hg_mean : ∫ ω, g (qd.ξ i ω) ∂qd.μ = 0)
    (hg_probe : ∫ ω, (qd.ξ i ω ^ (2 : ℕ) - 1) * g (qd.ξ i ω) ∂qd.μ = 1) :
    letI := qd.mΩ;
    ∫ ω, (finLinComb qd c ω) ^ (2 : ℕ) * g (qd.ξ i ω) ∂qd.μ = c i ^ (2 : ℕ) := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  -- Split: X = cᵢξᵢ + R where R = ∑_{k≠i} cₖξₖ
  set R : qd.Ω → ℝ := fun ω => ∑ k ∈ Finset.univ.erase i, c k * qd.ξ k ω
  have hXsplit : ∀ ω, finLinComb qd c ω = c i * qd.ξ i ω + R ω := by
    intro ω; simp only [finLinComb]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_asm : AEStronglyMeasurable (fun ω => g (qd.ξ i ω)) qd.μ :=
    (hg_meas.comp (qd.measurable_ξ i)).aestronglyMeasurable
  have hg_norm : ∀ ω, ‖g (qd.ξ i ω)‖ ≤ C := fun ω => by
    simp only [Real.norm_eq_abs]; exact hC _
  have hR_meas : Measurable R := Finset.measurable_sum _ fun k _ =>
    (qd.measurable_ξ ↑k).const_mul _
  have hR_int : Integrable R qd.μ :=
    integrable_finset_sum _ fun k _ => (xi_integrable qd ↑k).const_mul _
  -- Term 1: ∫ ξᵢ² g(ξᵢ) = 1
  have h_xi2g : ∫ ω, qd.ξ i ω ^ (2 : ℕ) * g (qd.ξ i ω) ∂qd.μ = 1 := by
    have hξ2m1_int : Integrable (fun ω => qd.ξ i ω ^ (2 : ℕ) - 1) qd.μ :=
      (xi_sq_integrable qd i).sub (integrable_const 1)
    have hint1 : Integrable (fun ω => (qd.ξ i ω ^ (2 : ℕ) - 1) * g (qd.ξ i ω)) qd.μ :=
      (hξ2m1_int.bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
        (ae_of_all _ fun ω => by simp [mul_comm])
    have hint2 : Integrable (fun ω => g (qd.ξ i ω)) qd.μ :=
      (integrable_const C).mono' hg_asm (ae_of_all _ hg_norm)
    have : (fun ω => qd.ξ i ω ^ (2 : ℕ) * g (qd.ξ i ω)) =
        fun ω => (qd.ξ i ω ^ (2 : ℕ) - 1) * g (qd.ξ i ω) + g (qd.ξ i ω) := by ext; ring
    rw [this, integral_add hint1 hint2, hg_probe, hg_mean, add_zero]
  -- Term 2: ∫ (ξᵢ g(ξᵢ)) · R = E[ξᵢ g(ξᵢ)] · E[R] (by independence)
  have hR_mean : ∫ ω, R ω ∂qd.μ = 0 := by
    simp only [R]
    rw [integral_finset_sum _ (fun k _ => (xi_integrable qd ↑k).const_mul (c k))]
    exact Finset.sum_eq_zero fun k _ => by
      rw [integral_const_mul, qd.mean_zero ↑k, mul_zero]
  -- Independence: R ⊥ ξᵢ
  have hRi : IndepFun R (qd.ξ i) qd.μ := by
    have h := indepFun_rest_gxi qd c i id measurable_id
    simp only [id] at h; exact h
  have hxig_indep : IndepFun (fun ω => qd.ξ i ω * g (qd.ξ i ω)) R qd.μ :=
    (hRi.symm.comp (measurable_id.mul hg_meas) measurable_id).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hxig_int : Integrable (fun ω => qd.ξ i ω * g (qd.ξ i ω)) qd.μ :=
    ((xi_integrable qd i).bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  have h_xigR : ∫ ω, (qd.ξ i ω * g (qd.ξ i ω)) * R ω ∂qd.μ = 0 := by
    rw [hxig_indep.integral_fun_mul_eq_mul_integral
      hxig_int.aestronglyMeasurable hR_int.aestronglyMeasurable,
      hR_mean, mul_zero]
  -- Term 3: ∫ R² g(ξᵢ) = E[R²] · E[g(ξᵢ)] = 0 (by independence)
  have hR2g_indep : IndepFun (fun ω => R ω ^ (2 : ℕ)) (fun ω => g (qd.ξ i ω)) qd.μ :=
    (hRi.comp (measurable_id.pow_const 2) hg_meas).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hR2_int : Integrable (fun ω => R ω ^ (2 : ℕ)) qd.μ := by
    change Integrable (fun ω => (∑ k ∈ Finset.univ.erase i,
      c k * qd.ξ ↑k ω) ^ (2 : ℕ)) qd.μ
    rw [show (fun ω => (∑ k ∈ Finset.univ.erase i, c k * qd.ξ ↑k ω) ^ (2 : ℕ)) =
      fun ω => ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i,
        (c k * qd.ξ ↑k ω) * (c l * qd.ξ ↑l ω) from by
      ext ω; simp only [sq]; rw [Finset.sum_mul_sum]]
    exact integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ =>
        ((xi_mul_integrable qd ↑k ↑l).const_mul (c k * c l)).congr
          (ae_of_all _ fun ω => by ring)
  have h_R2g : ∫ ω, R ω ^ (2 : ℕ) * g (qd.ξ i ω) ∂qd.μ = 0 := by
    rw [hR2g_indep.integral_fun_mul_eq_mul_integral
      hR2_int.aestronglyMeasurable
        ((integrable_const C).mono' hg_asm (ae_of_all _ hg_norm)).aestronglyMeasurable,
      hg_mean, mul_zero]
  -- Expand X² = (cᵢξᵢ + R)² and integrate with g(ξᵢ)
  have hXsq_expand : (fun ω => (finLinComb qd c ω) ^ (2 : ℕ) * g (qd.ξ i ω)) =
      fun ω => (c i) ^ 2 * (qd.ξ i ω ^ 2 * g (qd.ξ i ω)) +
        2 * (c i) * ((qd.ξ i ω * g (qd.ξ i ω)) * R ω) +
        (R ω ^ 2 * g (qd.ξ i ω)) := by
    ext ω; rw [hXsplit]; ring
  have hT1_int : Integrable (fun ω => qd.ξ i ω ^ 2 * g (qd.ξ i ω)) qd.μ :=
    ((xi_sq_integrable qd i).bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  have hT2_int : Integrable (fun ω => (qd.ξ i ω * g (qd.ξ i ω)) * R ω) qd.μ := by
    have hξR_int : Integrable (fun ω => qd.ξ i ω * R ω) qd.μ :=
      integrable_mul_of_sq (xi_integrable qd i) hR_int (xi_sq_integrable qd i) hR2_int
    exact (hξR_int.bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  have hT3_int : Integrable (fun ω => R ω ^ 2 * g (qd.ξ i ω)) qd.μ :=
    (hR2_int.bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  rw [hXsq_expand]
  have hgoal : ∫ ω, (c i ^ 2 * (qd.ξ i ω ^ 2 * g (qd.ξ i ω)) +
      2 * c i * (qd.ξ i ω * g (qd.ξ i ω) * R ω) +
      R ω ^ 2 * g (qd.ξ i ω)) ∂qd.μ =
      c i ^ 2 * 1 + 2 * c i * 0 + 0 := by
    calc ∫ ω, (c i ^ 2 * (qd.ξ i ω ^ 2 * g (qd.ξ i ω)) +
        2 * c i * (qd.ξ i ω * g (qd.ξ i ω) * R ω) +
        R ω ^ 2 * g (qd.ξ i ω)) ∂qd.μ
      = ∫ ω, (c i ^ 2 * (qd.ξ i ω ^ 2 * g (qd.ξ i ω)) +
          2 * c i * (qd.ξ i ω * g (qd.ξ i ω) * R ω)) ∂qd.μ +
        ∫ ω, R ω ^ 2 * g (qd.ξ i ω) ∂qd.μ :=
          integral_add ((hT1_int.const_mul _).add (hT2_int.const_mul _)) hT3_int
      _ = (∫ ω, c i ^ 2 * (qd.ξ i ω ^ 2 * g (qd.ξ i ω)) ∂qd.μ +
          ∫ ω, 2 * c i * (qd.ξ i ω * g (qd.ξ i ω) * R ω) ∂qd.μ) +
        ∫ ω, R ω ^ 2 * g (qd.ξ i ω) ∂qd.μ := by
          congr 1; exact integral_add (hT1_int.const_mul _) (hT2_int.const_mul _)
      _ = c i ^ 2 * ∫ ω, qd.ξ i ω ^ 2 * g (qd.ξ i ω) ∂qd.μ +
          2 * c i * ∫ ω, qd.ξ i ω * g (qd.ξ i ω) * R ω ∂qd.μ +
          ∫ ω, R ω ^ 2 * g (qd.ξ i ω) ∂qd.μ := by
          congr 2 <;> exact integral_const_mul _ _
    rw [h_xi2g, h_xigR, h_R2g]
  linarith

/-! ### Entry bounds (finitary, no redundant integrability hypotheses) -/

private theorem diag_entry_bound_fin {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (_ : 0 < A) (hB : B < 1)
    (a b : Fin n → ℝ) (H : Finset (Fin n)) {i : Fin n}
    (hH : i ∈ H) (hi_ne_zero : i.val ≠ 0) :
    |finDH H a b i i| ≤
      K A B * finEps qd a b := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  -- DH entry = aᵢ² - bᵢ²
  have hDH : finDH H a b i i = a i ^ (2 : ℕ) - b i ^ (2 : ℕ) := by
    simp [finDH, finD, restrictCoeff, hH, sq]
  rw [hDH]
  -- Get quadratic probe
  obtain ⟨g, hg_meas, hg_mean, hg_probe, hg_bound⟩ :=
    exists_quadratic_probe_factored qd.μ (qd.ξ i) B
      (qd.aestronglyMeasurable i) (xi_integrable qd i) (xi_sq_integrable qd i)
      (qd.mean_zero i) (qd.second_moment i) (qd.l1_upper i hi_ne_zero) hB
  -- Independence computation
  have hIntA := integral_sq_finLinComb_probe qd a i g hg_meas ⟨_, hg_bound⟩ hg_mean hg_probe
  have hIntB := integral_sq_finLinComb_probe qd b i g hg_meas ⟨_, hg_bound⟩ hg_mean hg_probe
  -- Integrability
  have hXsq_int := finLinComb_sq_integrable qd a
  have hYsq_int := finLinComb_sq_integrable qd b
  have hg_norm : ∀ ω, ‖g (qd.ξ i ω)‖ ≤ 2 / (1 - B) := fun ω => by
    simp only [Real.norm_eq_abs]; exact hg_bound _
  have hg_asm : AEStronglyMeasurable (fun ω => g (qd.ξ i ω)) qd.μ :=
    (hg_meas.comp (qd.measurable_ξ i)).aestronglyMeasurable
  have hXg : Integrable (fun ω => finLinComb qd a ω ^ 2 * g (qd.ξ i ω)) qd.μ :=
    (hXsq_int.bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  have hYg : Integrable (fun ω => finLinComb qd b ω ^ 2 * g (qd.ξ i ω)) qd.μ :=
    (hYsq_int.bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  -- Integral equality
  have hInt : ∫ ω, ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
      g (qd.ξ i ω) ∂qd.μ = a i ^ 2 - b i ^ 2 := by
    rw [show (fun ω => ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
      g (qd.ξ i ω)) =
      fun ω => finLinComb qd a ω ^ 2 * g (qd.ξ i ω) -
        finLinComb qd b ω ^ 2 * g (qd.ξ i ω) from by ext; ring]
    rw [integral_sub hXg hYg, hIntA, hIntB]
  -- Bound: |aᵢ²-bᵢ²| = |∫ diff·g| ≤ (2/(1-B)) * ∫|diff| ≤ K * eps
  have h1B : (0 : ℝ) < 1 - B := by linarith
  have hDiff_int : Integrable (fun ω => (finLinComb qd a ω) ^ 2 -
      (finLinComb qd b ω) ^ 2) qd.μ := hXsq_int.sub hYsq_int
  calc |a i ^ 2 - b i ^ 2|
      = |∫ ω, ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
          g (qd.ξ i ω) ∂qd.μ| := by rw [hInt]
    _ ≤ ∫ ω, |((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
          g (qd.ξ i ω)| ∂qd.μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (2 / (1 - B)) * |(finLinComb qd a ω) ^ 2 -
          (finLinComb qd b ω) ^ 2| ∂qd.μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hDiff_int.abs.const_mul _)
        exact ae_of_all _ fun ω => by
          simp only
          rw [abs_mul]
          calc |finLinComb qd a ω ^ 2 - finLinComb qd b ω ^ 2| * |g (qd.ξ i ω)|
              ≤ |finLinComb qd a ω ^ 2 - finLinComb qd b ω ^ 2| * (2 / (1 - B)) :=
                mul_le_mul_of_nonneg_left (hg_bound _) (abs_nonneg _)
            _ = 2 / (1 - B) * |finLinComb qd a ω ^ 2 - finLinComb qd b ω ^ 2| := by ring
    _ = (2 / (1 - B)) * finEps qd a b := by
        rw [integral_const_mul]; rfl
    _ ≤ K A B * finEps qd a b :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (finEps_nonneg qd a b)

/-- Linear probe extraction: ∫ (finLinComb c) · g(ξᵢ) = cᵢ. -/
private lemma integral_finLinComb_linear_probe {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n)
    (c : Fin n → ℝ) (i : Fin n)
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hg_mean : ∫ ω, g (qd.ξ i ω) ∂qd.μ = 0)
    (hg_probe : ∫ ω, qd.ξ i ω * g (qd.ξ i ω) ∂qd.μ = 1) :
    letI := qd.mΩ;
    ∫ ω, finLinComb qd c ω * g (qd.ξ i ω) ∂qd.μ = c i := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_asm : AEStronglyMeasurable (fun ω => g (qd.ξ i ω)) qd.μ :=
    (hg_meas.comp (qd.measurable_ξ i)).aestronglyMeasurable
  have hg_norm : ∀ ω, ‖g (qd.ξ i ω)‖ ≤ C := fun ω => by
    simp only [Real.norm_eq_abs]; exact hC _
  -- Split: finLinComb c = c_i * ξ_i + R
  set R : qd.Ω → ℝ := fun ω => ∑ k ∈ Finset.univ.erase i, c k * qd.ξ k ω
  have hXsplit : ∀ ω, finLinComb qd c ω = c i * qd.ξ i ω + R ω := by
    intro ω; simp only [finLinComb]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  -- ∫ (c_i ξ_i + R) * g(ξ_i) = c_i ∫ ξ_i g(ξ_i) + ∫ R * g(ξ_i) = c_i * 1 + 0
  have hR_int : Integrable R qd.μ :=
    integrable_finset_sum _ fun k _ => (xi_integrable qd ↑k).const_mul _
  have hξg_int : Integrable (fun ω => qd.ξ i ω * g (qd.ξ i ω)) qd.μ :=
    ((xi_integrable qd i).bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring)
  -- Independence: R ⊥ g(ξ_i)
  have hRgi : IndepFun R (fun ω => g (qd.ξ i ω)) qd.μ := by
    have := indepFun_rest_gxi qd c i g hg_meas
    exact this
  -- ∫ R * g(ξ_i) = (∫ R) * (∫ g(ξ_i)) = 0 (since ∫ g = 0)
  have hRg : ∫ ω, R ω * g (qd.ξ i ω) ∂qd.μ = 0 := by
    rw [hRgi.integral_fun_mul_eq_mul_integral
      hR_int.aestronglyMeasurable
      ((integrable_const C).mono' hg_asm (ae_of_all _ hg_norm)).aestronglyMeasurable,
      hg_mean, mul_zero]
  -- Combine
  conv_lhs => arg 2; ext ω; rw [hXsplit ω, add_mul]
  rw [integral_add ((hξg_int.const_mul _).congr (ae_of_all _ fun ω => by ring))
    ((hR_int.bdd_mul hg_asm (ae_of_all _ hg_norm)).congr
      (ae_of_all _ fun ω => by ring))]
  have : ∫ ω, c i * qd.ξ i ω * g (qd.ξ i ω) ∂qd.μ = c i := by
    rw [show (fun ω => c i * qd.ξ i ω * g (qd.ξ i ω)) =
      fun ω => c i * (qd.ξ i ω * g (qd.ξ i ω)) from by ext; ring]
    rw [integral_const_mul, hg_probe, mul_one]
  rw [this, hRg, add_zero]

private theorem offDiag_entry_bound_fin {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (_ : B < 1)
    (a b : Fin n → ℝ) (H : Finset (Fin n)) {i j : Fin n}
    (hHi : i ∈ H) (hHj : j ∈ H) (hij : i ≠ j) :
    |finDH H a b i j| ≤
      K A B * finEps qd a b := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  -- DH off-diagonal entry = aᵢaⱼ - bᵢbⱼ
  have hDH : finDH H a b i j = a i * a j - b i * b j := by
    simp [finDH, finD, restrictCoeff, hHi, hHj]
  rw [hDH]
  -- Get linear probes
  obtain ⟨gi, hgi_meas, hgi_mean, hgi_probe, hgi_bound⟩ :=
    exists_linear_probe_factored qd.μ (qd.ξ i) A hA
      (qd.aestronglyMeasurable i) (xi_integrable qd i) (qd.mean_zero i) (qd.l1_lower i)
  obtain ⟨gj, hgj_meas, hgj_mean, hgj_probe, hgj_bound⟩ :=
    exists_linear_probe_factored qd.μ (qd.ξ j) A hA
      (qd.aestronglyMeasurable j) (xi_integrable qd j) (qd.mean_zero j) (qd.l1_lower j)
  -- Product probe bound
  have hprod_bound : ∀ ω, |gi (qd.ξ i ω) * gj (qd.ξ j ω)| ≤ (2 / A) ^ 2 := fun ω => by
    rw [abs_mul]
    calc |gi (qd.ξ i ω)| * |gj (qd.ξ j ω)|
        ≤ (2 / A) * (2 / A) :=
          mul_le_mul (hgi_bound _) (hgj_bound _) (abs_nonneg _) (by positivity)
      _ = (2 / A) ^ 2 := by ring
  have hprod_norm : ∀ ω, ‖gi (qd.ξ i ω) * gj (qd.ξ j ω)‖ ≤ (2 / A) ^ 2 := fun ω => by
    rw [Real.norm_eq_abs]; exact hprod_bound ω
  have hprod_asm : AEStronglyMeasurable (fun ω => gi (qd.ξ i ω) * gj (qd.ξ j ω)) qd.μ :=
    ((hgi_meas.comp (qd.measurable_ξ i)).mul
      (hgj_meas.comp (qd.measurable_ξ j))).aestronglyMeasurable
  -- Independence: ξ_i ⊥ ξ_j, so g_i(ξ_i) functions factor
  have hIndep_ij : IndepFun (qd.ξ i) (qd.ξ j) qd.μ :=
    qd.indep.indepFun hij
  -- Key computation: ∫ X² · gᵢ(ξᵢ) · gⱼ(ξⱼ) = 2cᵢcⱼ
  -- We'll compute ∫ (X_a² - X_b²) · prod = 2(aᵢaⱼ - bᵢbⱼ) directly
  -- via a bound instead of the full independence computation
  -- Use: |aᵢaⱼ - bᵢbⱼ| ≤ (1/2)(|aᵢ²-bᵢ²| + |aⱼ²-bⱼ²|) is FALSE in general
  -- Instead, use the integral representation with two probes
  -- Integrability
  have hXsq_int := finLinComb_sq_integrable qd a
  have hYsq_int := finLinComb_sq_integrable qd b
  have hXg : Integrable (fun ω => finLinComb qd a ω ^ 2 *
      (gi (qd.ξ i ω) * gj (qd.ξ j ω))) qd.μ :=
    (hXsq_int.bdd_mul hprod_asm (ae_of_all _ hprod_norm)).congr
      (ae_of_all _ fun ω => by ring)
  have hYg : Integrable (fun ω => finLinComb qd b ω ^ 2 *
      (gi (qd.ξ i ω) * gj (qd.ξ j ω))) qd.μ :=
    (hYsq_int.bdd_mul hprod_asm (ae_of_all _ hprod_norm)).congr
      (ae_of_all _ fun ω => by ring)
  -- Compute ∫ X² · gᵢ · gⱼ for coefficient vector c
  -- The result is 2*c_i*c_j, but proving this requires the full independence argument.
  -- Instead, we bound: |∫(X_a²-X_b²) gᵢ gⱼ| ≤ (2/A)² * eps
  -- and |aᵢaⱼ - bᵢbⱼ| = (1/2)|∫ (X_a²-X_b²) gᵢ gⱼ|
  -- For this we need the integral computation. Let's use it as a sorry'd intermediate
  -- and revisit if needed.
  -- Actually, let's take the direct bound approach:
  -- |aᵢaⱼ - bᵢbⱼ| ≤ ∫|X_a²-X_b²| * |gᵢ| * |gⱼ| / 2 (from the integral identity)
  -- but we need the integral identity.
  -- SIMPLER: use |aᵢaⱼ - bᵢbⱼ| ≤ (|aᵢ| + |bᵢ|)/2 * |aⱼ-bⱼ|...
  -- NO, let me just compute ∫ X²·gᵢ·gⱼ = 2cᵢcⱼ via a helper.
  have hIntComputation : ∀ c : Fin n → ℝ,
      ∫ ω, finLinComb qd c ω ^ 2 * (gi (qd.ξ i ω) * gj (qd.ξ j ω)) ∂qd.μ =
      2 * c i * c j := by
    intro c
    -- Split: X = cᵢξᵢ + cⱼξⱼ + R where R = ∑_{k≠i,k≠j} cₖξₖ
    set S := (Finset.univ.erase i).erase j
    set R : qd.Ω → ℝ := fun ω => ∑ k ∈ S, c k * qd.ξ k ω
    have hXsplit : ∀ ω, finLinComb qd c ω = c i * qd.ξ i ω + c j * qd.ξ j ω + R ω := by
      intro ω; simp only [finLinComb]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      ring
    -- Independence: ξ_i, ξ_j, R are mutually independent
    -- We use: ξ_i ⊥ ξ_j and both ⊥ R
    -- For the product ∫ f(ξ_i) * g(ξ_j) = (∫ f(ξ_i)) * (∫ g(ξ_j)) by independence
    have hgi_int : Integrable (fun ω => gi (qd.ξ i ω)) qd.μ :=
      (integrable_const (2/A)).mono' ((hgi_meas.comp (qd.measurable_ξ i)).aestronglyMeasurable)
        (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs]; exact hgi_bound _)
    have hgj_int : Integrable (fun ω => gj (qd.ξ j ω)) qd.μ :=
      (integrable_const (2/A)).mono' ((hgj_meas.comp (qd.measurable_ξ j)).aestronglyMeasurable)
        (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs]; exact hgj_bound _)
    -- Strategy: write X = c_j ξ_j + R_j where R_j = finLinComb qd c' (c' = c with c'_j = 0)
    -- X² = c_j² ξ_j² + R_j² + 2c_j ξ_j R_j. Multiply by gi·gj, factor via independence.
    -- Terms 1,2 vanish (∫gi=0 or ∫gj=0). Term 3 uses integral_finLinComb_linear_probe.
    set c' : Fin n → ℝ := fun k => if k = j then 0 else c k
    have hc'i : c' i = c i := by simp [c', hij]
    have hXsplit' : ∀ ω, finLinComb qd c ω = c j * qd.ξ j ω + finLinComb qd c' ω := by
      intro ω; simp only [finLinComb, c']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [← Finset.sum_subset (Finset.erase_subset j Finset.univ)
        (fun k _ hk => by simp [Finset.mem_erase] at hk; simp [hk])]
      exact Finset.sum_congr rfl fun k hk => by
        rw [if_neg (Finset.mem_erase.mp hk).1]
    -- Independence: R_j (= finLinComb c') ⊥ gj(ξ_j)
    have hRj_gj_indep : IndepFun (finLinComb qd c')
        (fun ω => gj (qd.ξ j ω)) qd.μ := by
      have h := indepFun_rest_gxi qd c' j gj hgj_meas
      convert h using 1; ext ω; simp only [finLinComb, c']
      rw [← Finset.sum_subset (Finset.erase_subset j Finset.univ)
        (fun k _ hk => by simp [Finset.mem_erase] at hk; simp [hk])]
    -- Key integral: ∫ R_j · gi(ξ_i) = c_i (by integral_finLinComb_linear_probe)
    have hRj_gi_eq : ∫ ω, finLinComb qd c' ω * gi (qd.ξ i ω) ∂qd.μ = c i := by
      rw [integral_finLinComb_linear_probe qd c' i gi hgi_meas ⟨_, hgi_bound⟩
        hgi_mean hgi_probe, hc'i]
    -- Integrability/measurability
    have hRj_int : Integrable (finLinComb qd c') qd.μ :=
      integrable_finset_sum _ fun k _ => (xi_integrable qd k).const_mul _
    have hRj_sq_int := finLinComb_sq_integrable qd c'
    have hgi_asm : AEStronglyMeasurable (fun ω => gi (qd.ξ i ω)) qd.μ :=
      (hgi_meas.comp (qd.measurable_ξ i)).aestronglyMeasurable
    have hgj_asm : AEStronglyMeasurable (fun ω => gj (qd.ξ j ω)) qd.μ :=
      (hgj_meas.comp (qd.measurable_ξ j)).aestronglyMeasurable
    have hgi_norm : ∀ ω, ‖gi (qd.ξ i ω)‖ ≤ 2 / A := fun ω => by
      rw [Real.norm_eq_abs]; exact hgi_bound _
    have hgj_norm : ∀ ω, ‖gj (qd.ξ j ω)‖ ≤ 2 / A := fun ω => by
      rw [Real.norm_eq_abs]; exact hgj_bound _
    have hξjgj_int : Integrable (fun ω => qd.ξ j ω * gj (qd.ξ j ω)) qd.μ :=
      ((xi_integrable qd j).bdd_mul hgj_asm (ae_of_all _ hgj_norm)).congr
        (ae_of_all _ fun ω => by ring)
    have hRjgi_int : Integrable (fun ω => finLinComb qd c' ω * gi (qd.ξ i ω)) qd.μ :=
      (hRj_int.bdd_mul hgi_asm (ae_of_all _ hgi_norm)).congr
        (ae_of_all _ fun ω => by ring)
    -- Expand X² = (c_j ξ_j + R_j)² and rewrite the integrand
    conv_lhs => arg 2; ext ω; rw [hXsplit' ω,
      show (c j * qd.ξ j ω + finLinComb qd c' ω) ^ 2 * (gi (qd.ξ i ω) * gj (qd.ξ j ω)) =
        c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) +
        (finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω)) * gj (qd.ξ j ω) +
        2 * c j * (finLinComb qd c' ω * gi (qd.ξ i ω) * (qd.ξ j ω * gj (qd.ξ j ω)))
        from by ring]
    -- Term integrability
    have hT1_int : Integrable (fun ω => gi (qd.ξ i ω) *
        (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) qd.μ := by
      have h1 : Integrable (fun ω => qd.ξ j ω ^ 2 * gj (qd.ξ j ω)) qd.μ :=
        ((xi_sq_integrable qd j).bdd_mul hgj_asm (ae_of_all _ hgj_norm)).congr
          (ae_of_all _ fun ω => by ring)
      exact (h1.bdd_mul hgi_asm (ae_of_all _ hgi_norm)).congr
        (ae_of_all _ fun ω => by ring)
    have hT2_int : Integrable (fun ω => (finLinComb qd c' ω ^ 2 *
        gi (qd.ξ i ω)) * gj (qd.ξ j ω)) qd.μ := by
      exact ((hRj_sq_int.bdd_mul hgi_asm (ae_of_all _ hgi_norm)).bdd_mul
        hgj_asm (ae_of_all _ hgj_norm)).congr (ae_of_all _ fun ω => by ring)
    -- Squared integrability for hT3_int: (R_j * gi)^2 = R_j^2 * gi^2 (bounded)
    have hgi2_asm : AEStronglyMeasurable (fun ω => gi (qd.ξ i ω) ^ 2) qd.μ :=
      ((hgi_meas.comp (qd.measurable_ξ i)).pow_const 2).aestronglyMeasurable
    have hgi2_norm : ∀ ω, ‖gi (qd.ξ i ω) ^ 2‖ ≤ (2 / A) ^ 2 := fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact hgi_norm ω) 2
    have hgj2_asm : AEStronglyMeasurable (fun ω => gj (qd.ξ j ω) ^ 2) qd.μ :=
      ((hgj_meas.comp (qd.measurable_ξ j)).pow_const 2).aestronglyMeasurable
    have hgj2_norm : ∀ ω, ‖gj (qd.ξ j ω) ^ 2‖ ≤ (2 / A) ^ 2 := fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact hgj_norm ω) 2
    have hRjgi_sq_int : Integrable (fun ω => (finLinComb qd c' ω * gi (qd.ξ i ω)) ^ 2) qd.μ :=
      (hRj_sq_int.bdd_mul hgi2_asm (ae_of_all _ hgi2_norm)).congr
        (ae_of_all _ fun ω => by ring)
    have hξjgj_sq_int : Integrable (fun ω => (qd.ξ j ω * gj (qd.ξ j ω)) ^ 2) qd.μ :=
      ((xi_sq_integrable qd j).bdd_mul hgj2_asm (ae_of_all _ hgj2_norm)).congr
        (ae_of_all _ fun ω => by ring)
    have hT3_int : Integrable (fun ω => finLinComb qd c' ω * gi (qd.ξ i ω) *
        (qd.ξ j ω * gj (qd.ξ j ω))) qd.μ :=
      integrable_mul_of_sq hRjgi_int hξjgj_int hRjgi_sq_int hξjgj_sq_int
    -- Split the integral into three terms and compute each
    -- For independence, we use the partition {k≠j} vs {j} from qd.indep
    have hdisjointJ : Disjoint (Finset.univ.erase j) ({j} : Finset (Fin n)) := by
      simp [Finset.disjoint_left]
    have htupleJ := qd.indep.indepFun_finset _ _ hdisjointJ (fun k => qd.measurable_ξ k)
    -- Membership witnesses
    have hiJ : i ∈ Finset.univ.erase j := by simp [hij]
    have hjJ : j ∈ ({j} : Finset (Fin n)) := Finset.mem_singleton_self j
    have hT1 : ∫ ω, gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω)) ∂qd.μ = 0 := by
      have hind : IndepFun (fun ω => gi (qd.ξ i ω))
          (fun ω => qd.ξ j ω ^ 2 * gj (qd.ξ j ω)) qd.μ :=
        (hIndep_ij.comp hgi_meas ((measurable_id.pow_const 2).mul hgj_meas)).congr
          (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => by simp)
      rw [hind.integral_fun_mul_eq_mul_integral hgi_int.aestronglyMeasurable
        ((xi_sq_integrable qd j).bdd_mul hgj_asm (ae_of_all _ hgj_norm)
          |>.congr (ae_of_all _ fun ω => by ring)).aestronglyMeasurable,
        hgi_mean, zero_mul]
    -- Helper: subtype sum over univ.erase j equals finLinComb c' (since c'_j = 0)
    have hc'_sum : ∀ ω, (∑ k : ↥(Finset.univ.erase j), c' ↑k * qd.ξ ↑k ω) =
        finLinComb qd c' ω := fun ω => by
      simp only [finLinComb, Finset.univ_eq_attach,
        ← Finset.sum_attach (f := fun k => c' k * qd.ξ k ω)]
      simp only [Finset.sum_attach (f := fun k => c' k * qd.ξ k ω)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp [show c' j = 0 from by simp [c']]
    have hT2 : ∫ ω, finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) *
        gj (qd.ξ j ω) ∂qd.μ = 0 := by
      -- (finLinComb c')^2 * gi(ξ_i) depends only on {ξ_k : k≠j}
      -- gj(ξ_j) depends only on ξ_j
      -- Independence follows from qd.indep via partition {k≠j} vs {j}
      have hFgj : IndepFun (fun ω => finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω))
          (fun ω => gj (qd.ξ j ω)) qd.μ := by
        let FL : (↥(Finset.univ.erase j) → ℝ) → ℝ := fun x =>
          (∑ k : ↥(Finset.univ.erase j), c' ↑k * x k) ^ 2 *
          gi (x ⟨i, hiJ⟩)
        have hFLm : Measurable FL := by
          apply Measurable.mul
          · exact (Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (measurable_pi_apply k)).pow_const 2
          · exact hgi_meas.comp (measurable_pi_apply (⟨i, hiJ⟩ : ↥(Finset.univ.erase j)))
        have hGLm : Measurable (fun (x : ↥({j} : Finset (Fin n)) → ℝ) => gj (x ⟨j, hjJ⟩)) :=
          hgj_meas.comp (measurable_pi_apply (⟨j, hjJ⟩ : ↥({j} : Finset (Fin n))))
        exact (htupleJ.comp hFLm hGLm).congr
          (ae_of_all _ fun ω => by
            simp only [FL, Function.comp_def]
            rw [hc'_sum ω])
          (ae_of_all _ fun ω => by simp only [Function.comp_def])
      rw [show (fun ω => finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω)) =
        fun ω => (finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω)) * gj (qd.ξ j ω) from by ext; ring,
        hFgj.integral_fun_mul_eq_mul_integral
          ((hRj_sq_int.bdd_mul hgi_asm (ae_of_all _ hgi_norm)).congr
            (ae_of_all _ fun ω => by ring)).aestronglyMeasurable
          hgj_int.aestronglyMeasurable,
        hgj_mean, mul_zero]
    have hT3 : ∫ ω, finLinComb qd c' ω * gi (qd.ξ i ω) *
        (qd.ξ j ω * gj (qd.ξ j ω)) ∂qd.μ = c i := by
      -- finLinComb c' * gi(ξ_i) depends on {ξ_k : k≠j}
      -- ξ_j * gj(ξ_j) depends on ξ_j
      -- Independence follows from qd.indep via partition {k≠j} vs {j}
      have hind : IndepFun (fun ω => finLinComb qd c' ω * gi (qd.ξ i ω))
          (fun ω => qd.ξ j ω * gj (qd.ξ j ω)) qd.μ := by
        let FL2 : (↥(Finset.univ.erase j) → ℝ) → ℝ := fun x =>
          (∑ k : ↥(Finset.univ.erase j), c' ↑k * x k) * gi (x ⟨i, hiJ⟩)
        let GL2 : (↥({j} : Finset (Fin n)) → ℝ) → ℝ := fun x =>
          x ⟨j, hjJ⟩ * gj (x ⟨j, hjJ⟩)
        have hFL2m : Measurable FL2 :=
          (Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (measurable_pi_apply k)).mul
            (hgi_meas.comp (measurable_pi_apply (⟨i, hiJ⟩ : ↥(Finset.univ.erase j))))
        have hGL2m : Measurable GL2 :=
          (measurable_pi_apply (⟨j, hjJ⟩ : ↥({j} : Finset (Fin n)))).mul
            (hgj_meas.comp (measurable_pi_apply (⟨j, hjJ⟩ : ↥({j} : Finset (Fin n)))))
        exact (htupleJ.comp hFL2m hGL2m).congr
          (ae_of_all _ fun ω => by
            simp only [FL2, Function.comp_def]
            rw [hc'_sum ω])
          (ae_of_all _ fun ω => by simp only [GL2, Function.comp_def])
      rw [hind.integral_fun_mul_eq_mul_integral
        hRjgi_int.aestronglyMeasurable hξjgj_int.aestronglyMeasurable,
        hRj_gi_eq, hgj_probe, mul_one]
    -- Combine: ∫ (A + B + C) = ∫A + ∫B + ∫C, then substitute hT1, hT2, hT3
    have hcombine :
        ∫ ω, (c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) +
          finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) +
          2 * c j * (finLinComb qd c' ω * gi (qd.ξ i ω) *
            (qd.ξ j ω * gj (qd.ξ j ω)))) ∂qd.μ =
        c j ^ 2 * ∫ ω, gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω)) ∂qd.μ +
          ∫ ω, finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) ∂qd.μ +
          2 * c j * ∫ ω, finLinComb qd c' ω * gi (qd.ξ i ω) *
            (qd.ξ j ω * gj (qd.ξ j ω)) ∂qd.μ := by
      have step1 : ∫ ω, c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) +
          finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) +
          2 * c j * (finLinComb qd c' ω * gi (qd.ξ i ω) * (qd.ξ j ω * gj (qd.ξ j ω))) ∂qd.μ =
        ∫ ω, c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) +
            finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) ∂qd.μ +
        ∫ ω, 2 * c j * (finLinComb qd c' ω * gi (qd.ξ i ω) *
            (qd.ξ j ω * gj (qd.ξ j ω))) ∂qd.μ :=
        integral_add ((hT1_int.const_mul _).add hT2_int) (hT3_int.const_mul _)
      have step2 : ∫ ω, c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) +
          finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) ∂qd.μ =
        ∫ ω, c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) ∂qd.μ +
        ∫ ω, finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) ∂qd.μ :=
        integral_add (hT1_int.const_mul _) hT2_int
      rw [step1, step2, integral_const_mul, integral_const_mul]
    calc ∫ ω, (c j ^ 2 * (gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω))) +
        finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) +
        2 * c j * (finLinComb qd c' ω * gi (qd.ξ i ω) *
          (qd.ξ j ω * gj (qd.ξ j ω)))) ∂qd.μ
      = c j ^ 2 * ∫ ω, gi (qd.ξ i ω) * (qd.ξ j ω ^ 2 * gj (qd.ξ j ω)) ∂qd.μ +
        ∫ ω, finLinComb qd c' ω ^ 2 * gi (qd.ξ i ω) * gj (qd.ξ j ω) ∂qd.μ +
        2 * c j * ∫ ω, finLinComb qd c' ω * gi (qd.ξ i ω) *
          (qd.ξ j ω * gj (qd.ξ j ω)) ∂qd.μ := hcombine
      _ = 2 * c i * c j := by rw [hT1, hT2, hT3]; ring
  have hInt : ∫ ω, ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
      (gi (qd.ξ i ω) * gj (qd.ξ j ω)) ∂qd.μ = 2 * (a i * a j - b i * b j) := by
    rw [show (fun ω => ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
      (gi (qd.ξ i ω) * gj (qd.ξ j ω))) =
      fun ω => finLinComb qd a ω ^ 2 * (gi (qd.ξ i ω) * gj (qd.ξ j ω)) -
        finLinComb qd b ω ^ 2 * (gi (qd.ξ i ω) * gj (qd.ξ j ω)) from by ext; ring]
    rw [integral_sub hXg hYg, hIntComputation a, hIntComputation b]; ring
  -- Bound chain
  have hDiff_int : Integrable (fun ω => (finLinComb qd a ω) ^ 2 -
      (finLinComb qd b ω) ^ 2) qd.μ := hXsq_int.sub hYsq_int
  have hstep0 : |a i * a j - b i * b j| = (1 / 2) * |∫ ω,
      ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
      (gi (qd.ξ i ω) * gj (qd.ξ j ω)) ∂qd.μ| := by
    rw [hInt, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
  calc |a i * a j - b i * b j|
      = (1 / 2) * |∫ ω, ((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
          (gi (qd.ξ i ω) * gj (qd.ξ j ω)) ∂qd.μ| := hstep0
    _ ≤ (1 / 2) * ∫ ω, |((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
          (gi (qd.ξ i ω) * gj (qd.ξ j ω))| ∂qd.μ :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ (1 / 2) * ((2 / A) ^ 2 * finEps qd a b) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold finEps randL1Norm
        calc ∫ ω, |((finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2) *
              (gi (qd.ξ i ω) * gj (qd.ξ j ω))| ∂qd.μ
            ≤ ∫ ω, (2 / A) ^ 2 * |(finLinComb qd a ω) ^ 2 -
                (finLinComb qd b ω) ^ 2| ∂qd.μ := by
              apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (hDiff_int.abs.const_mul _)
              exact ae_of_all _ fun ω => by
                simp only
                rw [abs_mul]
                calc |finLinComb qd a ω ^ 2 - finLinComb qd b ω ^ 2| *
                      |gi (qd.ξ i ω) * gj (qd.ξ j ω)|
                    ≤ |finLinComb qd a ω ^ 2 - finLinComb qd b ω ^ 2| * (2 / A) ^ 2 :=
                      mul_le_mul_of_nonneg_left (hprod_bound _) (abs_nonneg _)
                  _ = (2 / A) ^ 2 * |finLinComb qd a ω ^ 2 - finLinComb qd b ω ^ 2| := by ring
          _ = (2 / A) ^ 2 * ∫ ω, |(finLinComb qd a ω) ^ 2 - (finLinComb qd b ω) ^ 2| ∂qd.μ :=
              integral_const_mul _ _
    _ = 2 / A ^ 2 * finEps qd a b := by ring
    _ ≤ K A B * finEps qd a b := by
        apply mul_le_mul_of_nonneg_right _ (finEps_nonneg qd a b)
        calc 2 / A ^ 2 ≤ 4 / A ^ 2 := by
              apply div_le_div_of_nonneg_right _ (sq_nonneg A); norm_num
          _ ≤ K A B := le_max_left _ _

theorem head_entry_bound_fin {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (a b : Fin n → ℝ) (H : Finset (Fin n)) {i j : Fin n}
    (hHi : i ∈ H) (hHj : j ∈ H) (hgood : i ≠ j ∨ i.val ≠ 0) :
    |finDH H a b i j| ≤
      K A B * finEps qd a b := by
  by_cases hij : i = j
  · subst hij
    exact diag_entry_bound_fin qd hA hB a b H hHi (hgood.resolve_left (fun h => h rfl))
  · exact offDiag_entry_bound_fin qd hA hB a b H hHi hHj hij

private lemma finCoeffInner_restrict_eq_sum {n : ℕ} (H : Finset (Fin n)) (a b : Fin n → ℝ) :
    finCoeffInner (restrictCoeff H a) (restrictCoeff H b) = Finset.sum H (fun i => a i * b i) := by
  unfold finCoeffInner restrictCoeff
  conv_lhs =>
    arg 2; ext i
    rw [show (if i ∈ H then a i else 0) * (if i ∈ H then b i else 0) =
      if i ∈ H then a i * b i else 0 from by split_ifs <;> ring]
  rw [Finset.sum_ite_mem Finset.univ H (fun i => a i * b i)]
  simp

lemma finFrobeniusNormSq_finDH_eq_sum {n : ℕ}
    (H : Finset (Fin n)) (a b : Fin n → ℝ) :
    finFrobeniusNormSq (finDH H a b) =
      Finset.sum H (fun i => Finset.sum H (fun j => finDH H a b i j ^ (2 : ℕ))) := by
  unfold finFrobeniusNormSq
  have hzero : ∀ i j, i ∉ H ∨ j ∉ H → finDH H a b i j = 0 := by
    intro i j hij; unfold finDH finD restrictCoeff; rcases hij with hi | hj <;> simp [*]
  rw [show (∑ i : Fin n, ∑ j : Fin n, finDH H a b i j ^ 2) =
    ∑ i ∈ H, ∑ j ∈ H, finDH H a b i j ^ 2 from by
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · congr 1; ext i
      rw [← Finset.sum_subset (Finset.subset_univ H)]
      intro j _ hjH; rw [hzero i j (Or.inr hjH)]; ring
    · intro i _ hiH
      rw [Finset.sum_eq_zero]; intro j _
      rw [hzero i j (Or.inl hiH)]; ring]

private lemma finCoeffL2Sq_restrict_add_tail {n : ℕ} (H : Finset (Fin n)) (c : Fin n → ℝ) :
    finCoeffL2Sq (restrictCoeff H c) + finCoeffL2Sq (tailCoeff H c) = finCoeffL2Sq c := by
  unfold finCoeffL2Sq restrictCoeff tailCoeff
  rw [← Finset.sum_add_distrib]
  congr 1; ext i; split_ifs <;> ring

private lemma finCoeffInner_restrict_add_tail {n : ℕ} (H : Finset (Fin n))
    (a b : Fin n → ℝ) :
    finCoeffInner (restrictCoeff H a) (restrictCoeff H b) +
    finCoeffInner (tailCoeff H a) (tailCoeff H b) = finCoeffInner a b := by
  unfold finCoeffInner restrictCoeff tailCoeff
  rw [← Finset.sum_add_distrib]
  congr 1; ext i; split_ifs <;> ring

private lemma abs_finCoeffInner_le_half_add {n : ℕ} (a b : Fin n → ℝ) :
    |finCoeffInner a b| ≤ (finCoeffL2Sq a + finCoeffL2Sq b) / 2 := by
  unfold finCoeffInner finCoeffL2Sq
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (a i ^ 2 + b i ^ 2) / 2 := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; nlinarith [sq_abs (a i), sq_abs (b i), sq_nonneg (|a i| - |b i|)]
    _ = (∑ i, a i ^ 2 + ∑ i, b i ^ 2) / 2 := by
        rw [← Finset.sum_div, ← Finset.sum_add_distrib]

private lemma finFrobeniusNormSq_finD {n : ℕ} (a b : Fin n → ℝ) :
    finFrobeniusNormSq (finD a b) =
      finCoeffL2Sq a ^ 2 + finCoeffL2Sq b ^ 2 - 2 * finCoeffInner a b ^ 2 := by
  set sa := finCoeffL2Sq a
  set sb := finCoeffL2Sq b
  set sab := finCoeffInner a b
  -- Expand Frobenius norm as double sum, then factor
  suffices h : finFrobeniusNormSq (finD a b) = sa * sa + sb * sb - 2 * (sab * sab) by
    rw [h]; ring
  unfold finFrobeniusNormSq finD
  -- Expand (aᵢaⱼ - bᵢbⱼ)² and factor the double sums
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [show (a i * a j - b i * b j) ^ 2 =
      a i ^ 2 * a j ^ 2 + b i ^ 2 * b j ^ 2 - 2 * (a i * b i * (a j * b j)) from by ring]
  -- Factor inner sums
  conv_lhs =>
    arg 2; ext i
    rw [show ∑ j, (a i ^ 2 * a j ^ 2 + b i ^ 2 * b j ^ 2 - 2 * (a i * b i * (a j * b j))) =
      a i ^ 2 * sa + b i ^ 2 * sb - 2 * (a i * b i) * sab from by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [show ∀ x, 2 * (a i * b i * (a x * b x)) = 2 * (a i * b i) * (a x * b x) from by
        intro; ring]
      rw [← Finset.mul_sum]; simp only [sab, sa, sb, finCoeffInner, finCoeffL2Sq]]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul]
  have h2 : ∑ i : Fin n, 2 * (a i * b i) = 2 * ∑ i, a i * b i := (Finset.mul_sum ..).symm
  rw [h2]
  simp only [sa, sb, sab, finCoeffL2Sq, finCoeffInner]
  ring

private lemma finFrobeniusNorm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    finFrobeniusNorm M ^ 2 = finFrobeniusNormSq M := by
  unfold finFrobeniusNorm
  rw [Real.sq_sqrt (finFrobeniusNormSq_nonneg M)]

private theorem head_frobenius_ge_one {n : ℕ}
    (H : Finset (Fin n)) (a b : Fin n → ℝ)
    (haNorm : finCoeffL2Sq a = 1)
    (hbNorm : finCoeffL2Sq b = 1)
    (hab : finCoeffInner a b = 0)
    (hrho : finCoeffL2Sq (tailCoeff H a) + finCoeffL2Sq (tailCoeff H b) ≤ 1 / 100) :
    1 ≤ finFrobeniusNorm (finDH H a b) := by
  set ρa := finCoeffL2Sq (tailCoeff H a)
  set ρb := finCoeffL2Sq (tailCoeff H b)
  -- Head L2 norms
  have hHeadA : finCoeffL2Sq (restrictCoeff H a) = 1 - ρa := by
    linarith [finCoeffL2Sq_restrict_add_tail H a]
  have hHeadB : finCoeffL2Sq (restrictCoeff H b) = 1 - ρb := by
    linarith [finCoeffL2Sq_restrict_add_tail H b]
  -- Inner product splitting
  have hInnerSplit := finCoeffInner_restrict_add_tail H a b
  have hHeadInner : finCoeffInner (restrictCoeff H a) (restrictCoeff H b) =
    -finCoeffInner (tailCoeff H a) (tailCoeff H b) := by linarith [hab]
  -- Cauchy-Schwarz on tail inner product
  have hTailCS : |finCoeffInner (tailCoeff H a) (tailCoeff H b)| ≤ (ρa + ρb) / 2 :=
    abs_finCoeffInner_le_half_add _ _
  -- Frobenius identity for DH (which is finD on restricted coeffs)
  have hDH_eq : finDH H a b = finD (restrictCoeff H a) (restrictCoeff H b) := by
    unfold finDH; rfl
  have hFrob : finFrobeniusNormSq (finDH H a b) =
    (1 - ρa) ^ 2 + (1 - ρb) ^ 2 - 2 * finCoeffInner (tailCoeff H a) (tailCoeff H b) ^ 2 := by
    rw [hDH_eq, finFrobeniusNormSq_finD, hHeadA, hHeadB, hHeadInner]; ring
  -- Lower bound on Frobenius norm squared
  have hρa_nn : 0 ≤ ρa := finCoeffL2Sq_nonneg _
  have hρb_nn : 0 ≤ ρb := finCoeffL2Sq_nonneg _
  have hzsq : finCoeffInner (tailCoeff H a) (tailCoeff H b) ^ 2 ≤ ((ρa + ρb) / 2) ^ 2 := by
    calc finCoeffInner (tailCoeff H a) (tailCoeff H b) ^ 2
        = |finCoeffInner (tailCoeff H a) (tailCoeff H b)| ^ 2 := (sq_abs _).symm
      _ ≤ ((ρa + ρb) / 2) ^ 2 := by
          apply sq_le_sq'
          · linarith [abs_nonneg (finCoeffInner (tailCoeff H a) (tailCoeff H b))]
          · exact hTailCS
  have hFrobLower : 1 ≤ finFrobeniusNormSq (finDH H a b) := by
    rw [hFrob]; nlinarith [sq_nonneg (ρa - ρb)]
  -- sqrt preserves ≤
  have hNormNonneg : 0 ≤ finFrobeniusNorm (finDH H a b) := by
    unfold finFrobeniusNorm; exact Real.sqrt_nonneg _
  have hNormSq : 1 ≤ finFrobeniusNorm (finDH H a b) ^ 2 := by
    rw [finFrobeniusNorm_sq]; exact hFrobLower
  nlinarith [sq_nonneg (finFrobeniusNorm (finDH H a b) - 1)]

/-! ### Head-dominant lower bounds (Fin-native norms, no redundant hypotheses) -/

theorem head_dominant_lower_bound_fin {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (H : Finset (Fin n)) (a b : Fin n → ℝ)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0)
    (hH_nonzero : ∀ i ∈ H, i.val ≠ 0)
    (hrho : finCoeffL2Sq (tailCoeff H a) + finCoeffL2Sq (tailCoeff H b) ≤ 1 / 100) :
    finEps qd a b ≥ 1 / ((H.card : ℝ) * K A B) := by
  have hKNonneg : 0 ≤ K A B := by unfold K; positivity
  by_cases hKZero : K A B = 0
  · simp only [hKZero, mul_zero, one_div, inv_zero, ge_iff_le]; exact finEps_nonneg qd a b
  have hKPos : 0 < K A B := lt_of_le_of_ne hKNonneg (Ne.symm hKZero)
  -- Frobenius lower bound
  have haNorm' : finCoeffL2Sq a = 1 := haNorm
  have hbNorm' : finCoeffL2Sq b = 1 := hbNorm
  have hab' : finCoeffInner a b = 0 := hab
  have hF : 1 ≤ finFrobeniusNorm (finDH H a b) :=
    head_frobenius_ge_one H a b haNorm' hbNorm' hab' hrho
  -- H is nonempty (otherwise Frobenius norm would be 0)
  have hNonempty : H.Nonempty := by
    by_contra hEmpty
    have hEq : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have : finFrobeniusNorm (finDH H a b) = 0 := by
      unfold finFrobeniusNorm finFrobeniusNormSq finDH finD restrictCoeff
      simp [hEq]
    linarith
  have hCardPos : 0 < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hNonempty
  -- Entry bound: every entry ≤ K * eps
  set M := K A B * finEps qd a b
  have hMNonneg : 0 ≤ M := mul_nonneg hKNonneg (finEps_nonneg qd a b)
  have hEntry : ∀ i ∈ H, ∀ j ∈ H, |finDH H a b i j| ≤ M :=
    fun i hi j hj => head_entry_bound_fin qd hA hB a b H hi hj (Or.inr (hH_nonzero i hi))
  -- Frobenius upper bound: ‖DH‖_F² ≤ (card(H) * M)²
  have hSqLower : 1 ≤ finFrobeniusNormSq (finDH H a b) := by
    rw [← finFrobeniusNorm_sq]; nlinarith [hF]
  have hSqUpper : finFrobeniusNormSq (finDH H a b) ≤ ((H.card : ℝ) * M) ^ 2 := by
    rw [finFrobeniusNormSq_finDH_eq_sum]
    have h1 : ∑ i ∈ H, ∑ j ∈ H, finDH H a b i j ^ 2
        ≤ ∑ i ∈ H, ∑ j ∈ H, M ^ 2 :=
      Finset.sum_le_sum fun i hi =>
        Finset.sum_le_sum fun j hj => by
          have h := hEntry i hi j hj
          have : |finDH H a b i j| ^ 2 ≤ M ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (finDH H a b i j)])
              (by linarith [abs_nonneg (finDH H a b i j)])
          rwa [sq_abs] at this
    have h2 : ∑ i ∈ H, ∑ _j ∈ H, M ^ 2 = (H.card : ℝ) ^ 2 * M ^ 2 := by
      simp [Finset.sum_const]; ring
    linarith [show (H.card : ℝ) ^ 2 * M ^ 2 = ((H.card : ℝ) * M) ^ 2 from by ring]
  -- Combine: 1 ≤ (card * M)² so 1 ≤ card * M
  have hMain : 1 ≤ (H.card : ℝ) * M := by
    nlinarith [sq_nonneg ((H.card : ℝ) * M), mul_nonneg hCardPos.le hMNonneg]
  -- Rearrange: eps ≥ 1 / (card * K)
  rw [ge_iff_le, div_le_iff₀ (mul_pos hCardPos hKPos)]
  nlinarith [show M = K A B * finEps qd a b from rfl]

theorem threshold_head_lower_bound_fin {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (a b : Fin n → ℝ)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0)
    (hHead_nonzero : ∀ i ∈ headSetFin A a b, i.val ≠ 0)
    (hrho : finCoeffL2Sq (aTailFin A a b) +
            finCoeffL2Sq (bTailFin A a b) ≤ 1 / 100) :
    finEps qd a b ≥ 1 / (dStar A * K A B) := by
  -- aTailFin = tailCoeff (headSetFin A a b) a, similarly bTailFin
  have hTail : finCoeffL2Sq (tailCoeff (headSetFin A a b) a) +
      finCoeffL2Sq (tailCoeff (headSetFin A a b) b) ≤ 1 / 100 := by
    simpa [aTailFin, bTailFin] using hrho
  have hHead := head_dominant_lower_bound_fin qd hA hB
    (headSetFin A a b) a b haNorm hbNorm hab hHead_nonzero hTail
  -- headSetFin card ≤ dStar A
  have hCard := headSetFin_card_le_dStar A hA a b haNorm hbNorm
  have hKNonneg : 0 ≤ K A B := by unfold K; positivity
  by_cases hKZero : K A B = 0
  · simp only [hKZero, mul_zero, one_div, inv_zero, ge_iff_le]; exact finEps_nonneg qd a b
  have hKPos : 0 < K A B := lt_of_le_of_ne hKNonneg (Ne.symm hKZero)
  -- If headSetFin is empty, dStar ≥ 2 > 0 so 1/(dStar*K) ≤ 0 ≤ eps
  by_cases hEmpty : (headSetFin A a b).Nonempty
  · have hCardPos : 0 < ((headSetFin A a b).card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hEmpty
    -- 1/(dStar * K) ≤ 1/(card * K) ≤ eps
    calc 1 / (dStar A * K A B) ≤
          1 / ((headSetFin A a b).card * K A B) := by
          apply div_le_div_of_nonneg_left one_pos.le (mul_pos hCardPos hKPos)
            (mul_le_mul_of_nonneg_right hCard hKPos.le)
      _ ≤ finEps qd a b := hHead
  · -- headSetFin is empty ⟹ tailCoeff = id ⟹ L2 norms are 1+1 > 1/100, contradiction
    have hEq : headSetFin A a b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hTailA : tailCoeff (headSetFin A a b) a = a := by
      ext i; simp [tailCoeff, hEq]
    have hTailB : tailCoeff (headSetFin A a b) b = b := by
      ext i; simp [tailCoeff, hEq]
    rw [hTailA, hTailB] at hTail
    linarith [show finCoeffL2Sq a = 1 from haNorm, show finCoeffL2Sq b = 1 from hbNorm]

end QuantitativePR
