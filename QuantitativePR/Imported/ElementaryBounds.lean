import QuantitativePR.Imported.L2Theory
import QuantitativePR.Imported.Symmetrization
import QuantitativePR.Imported.Rademacher.SymmetricSums
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-! ### Helper lemmas for probe constructions -/

-- to_mathlib: Mathlib.Data.Real.Sign
/-- `x * Real.sign x = |x|` for all `x : ℝ`. -/
private lemma mul_real_sign (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, mul_neg_one, abs_of_neg hx]
  · simp
  · rw [Real.sign_of_pos hx, mul_one, abs_of_pos hx]

-- to_mathlib: Mathlib.Data.Real.Sign
/-- `|Real.sign x| ≤ 1` for all `x : ℝ`. -/
private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; norm_num
  · simp
  · rw [Real.sign_of_pos hx]; norm_num

-- to_mathlib: Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
/-- `Real.sign ∘ f` is `AEStronglyMeasurable` whenever `f` is. -/
private lemma aestronglyMeasurable_sign_comp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω => Real.sign (f ω)) μ := by
  obtain ⟨g, hg_sm, hg_ae⟩ := hf
  refine ⟨fun ω => Real.sign (g ω), ?_, ?_⟩
  · have : (fun ω => Real.sign (g ω)) =
        fun ω => if g ω < 0 then (-1 : ℝ) else if 0 < g ω then (1 : ℝ) else (0 : ℝ) := by
      ext ω; simp [Real.sign]
    rw [this]
    exact StronglyMeasurable.ite
      (hg_sm.measurable (measurableSet_Iio)) stronglyMeasurable_const
      (StronglyMeasurable.ite
        (hg_sm.measurable (measurableSet_Ioi)) stronglyMeasurable_const
        stronglyMeasurable_const)
  · exact hg_ae.mono (fun ω hω => by simp [hω])

-- to_mathlib: Mathlib.Data.Real.Sign
/-- `Real.sign x` equals `↑(SignType.sign x)` as real numbers. -/
private lemma Real.sign_eq_signType_coe (x : ℝ) : Real.sign x = ↑(SignType.sign x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, SignType.sign, hx, lt_asymm hx]
  · simp [Real.sign, SignType.sign]
  · simp [Real.sign_of_pos hx, SignType.sign, hx]

-- to_mathlib: Mathlib.Algebra.Order.AbsoluteValue
/-- `||x| - 1| ≤ |x² - 1|` for all `x : ℝ`. -/
private lemma abs_sq_sub_one_ge_abs_abs_sub_one (x : ℝ) :
    abs (abs x - 1) ≤ |x ^ (2 : ℕ) - 1| := by
  rw [(sq_abs x).symm]
  have hfact : |x| ^ (2 : ℕ) - 1 = (|x| - 1) * (|x| + 1) := by ring
  rw [hfact, abs_mul]
  calc abs (|x| - 1) = abs (|x| - 1) * 1 := (mul_one _).symm
    _ ≤ abs (|x| - 1) * abs (|x| + 1) :=
        mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg x]) (abs_nonneg _)

theorem exists_linear_probe
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hξ_meas : AEStronglyMeasurable ξ μ)
    (hξ_int : Integrable ξ μ)
    (hmean : ∫ ω, ξ ω ∂μ = 0)
    (hl1 : A ≤ ∫ ω, |ξ ω| ∂μ) :
    ∃ S : Ω → ℝ,
      AEStronglyMeasurable S μ ∧
      (∫ ω, S ω ∂μ = 0) ∧
      (∫ ω, ξ ω * S ω ∂μ = 1) ∧
      (∀ᵐ ω ∂μ, |S ω| ≤ 2 / A) := by
  -- S₀(ω) = sign(ξ(ω)), denom = ∫ |ξ|, c = ∫ S₀, S(ω) = (S₀(ω) - c) / denom
  set S₀ : Ω → ℝ := fun ω => Real.sign (ξ ω)
  set denom : ℝ := ∫ ω, |ξ ω| ∂μ
  set c : ℝ := ∫ ω, S₀ ω ∂μ
  have hdenom_pos : 0 < denom := lt_of_lt_of_le hA hl1
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  have hS₀_le : ∀ ω, |S₀ ω| ≤ 1 := fun ω => abs_real_sign_le_one (ξ ω)
  have hS₀_aesm : AEStronglyMeasurable S₀ μ := aestronglyMeasurable_sign_comp hξ_meas
  have hc_le : |c| ≤ 1 := calc
    |c| ≤ ∫ ω, |S₀ ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const 1)
        (Filter.Eventually.of_forall fun ω => hS₀_le ω)
    _ = 1 := by
        rw [integral_const, smul_eq_mul, mul_one]
        simp only [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  have hS₀_int : Integrable S₀ μ :=
    (integrable_const (1 : ℝ)).mono' hS₀_aesm
      (Filter.Eventually.of_forall fun ω => by simp [Real.norm_eq_abs, hS₀_le ω])
  have hξS₀_int : Integrable (fun ω => ξ ω * S₀ ω) μ := by
    have heq : (fun ω => ξ ω * S₀ ω) = fun ω => |ξ ω| := by
      ext ω; exact mul_real_sign (ξ ω)
    rw [heq]; exact hξ_int.abs
  refine ⟨fun ω => (S₀ ω - c) / denom, ?_, ?_, ?_, ?_⟩
  · exact ((hS₀_int.sub (integrable_const c)).div_const denom).aestronglyMeasurable
  · rw [integral_div, integral_sub hS₀_int (integrable_const c),
        integral_const, Measure.real, IsProbabilityMeasure.measure_univ,
        ENNReal.toReal_one, one_smul, sub_self, zero_div]
  · have hrewrite : (fun ω => ξ ω * ((S₀ ω - c) / denom)) =
        fun ω => (ξ ω * S₀ ω - ξ ω * c) / denom := by ext ω; ring
    rw [hrewrite, integral_div, integral_sub hξS₀_int (hξ_int.mul_const c),
        integral_mul_const]
    have hint_ξS₀ : ∫ ω, ξ ω * S₀ ω ∂μ = denom := by
      change ∫ ω, ξ ω * Real.sign (ξ ω) ∂μ = ∫ ω, |ξ ω| ∂μ
      congr 1; ext ω; exact mul_real_sign (ξ ω)
    rw [hint_ξS₀, hmean, zero_mul, sub_zero, div_self hdenom_ne]
  · exact Filter.Eventually.of_forall fun ω => by
      simp only [abs_div, abs_of_pos hdenom_pos]
      have h_triangle : |S₀ ω - c| ≤ |S₀ ω| + |c| := by
        calc |S₀ ω - c| = |S₀ ω + (-c)| := by rw [sub_eq_add_neg]
          _ ≤ |S₀ ω| + |-c| := abs_add_le _ _
          _ = |S₀ ω| + |c| := by rw [abs_neg]
      calc |S₀ ω - c| / denom
          ≤ (|S₀ ω| + |c|) / denom :=
            div_le_div_of_nonneg_right h_triangle hdenom_pos.le
        _ ≤ (1 + 1) / denom :=
            div_le_div_of_nonneg_right (add_le_add (hS₀_le ω) hc_le) hdenom_pos.le
        _ = 2 / denom := by norm_num
        _ ≤ 2 / A :=
            div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hA hl1

theorem exists_quadratic_probe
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
    ∃ T : Ω → ℝ,
      AEStronglyMeasurable T μ ∧
      (∫ ω, T ω ∂μ = 0) ∧
      (∫ ω, (ξ ω ^ (2 : ℕ) - 1) * T ω ∂μ = 1) ∧
      (∀ᵐ ω ∂μ, |T ω| ≤ 2 / (1 - B)) := by
  -- Define η = ξ² - 1
  set η : Ω → ℝ := fun ω => ξ ω ^ (2 : ℕ) - 1 with hη_def
  set T₀ : Ω → ℝ := fun ω => Real.sign (η ω)
  set denom : ℝ := ∫ ω, |η ω| ∂μ
  set c : ℝ := ∫ ω, T₀ ω ∂μ
  have hη_int : Integrable η μ := hξ2_int.sub (integrable_const 1)
  have h1mB_pos : 0 < 1 - B := by linarith
  -- denom ≥ 1 - B
  have hdenom_lower : 1 - B ≤ denom := by
    have habs_sub_int : Integrable (fun ω => |ξ ω| - 1) μ :=
      hξ_int.abs.sub (integrable_const 1)
    have h1 : |∫ ω, (|ξ ω| - 1) ∂μ| ≤ denom := by
      calc |∫ ω, (|ξ ω| - 1) ∂μ|
          ≤ ∫ ω, |(|ξ ω| - 1)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, |η ω| ∂μ := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
            · exact hη_int.abs
            · exact Filter.Eventually.of_forall fun ω => abs_sq_sub_one_ge_abs_abs_sub_one (ξ ω)
    have h2 : ∫ ω, (|ξ ω| - 1) ∂μ = ∫ ω, |ξ ω| ∂μ - 1 := by
      rw [integral_sub hξ_int.abs (integrable_const 1), integral_const, smul_eq_mul]
      simp only [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_mul]
    have h3 : 1 - B ≤ |∫ ω, (|ξ ω| - 1) ∂μ| := by
      rw [h2, abs_sub_comm]
      calc 1 - B ≤ 1 - ∫ ω, |ξ ω| ∂μ := by linarith
        _ ≤ |1 - ∫ ω, |ξ ω| ∂μ| := le_abs_self _
    linarith
  have hdenom_pos : 0 < denom := lt_of_lt_of_le h1mB_pos hdenom_lower
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  have hT₀_le : ∀ ω, |T₀ ω| ≤ 1 := fun ω => abs_real_sign_le_one (η ω)
  -- AEStronglyMeasurable for T₀
  have hη_aesm : AEStronglyMeasurable η μ :=
    (hξ_meas.pow 2).sub aestronglyMeasurable_const
  have hT₀_aesm : AEStronglyMeasurable T₀ μ := aestronglyMeasurable_sign_comp hη_aesm
  have hc_le : |c| ≤ 1 := calc
    |c| ≤ ∫ ω, |T₀ ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const 1)
        (Filter.Eventually.of_forall fun ω => hT₀_le ω)
    _ = 1 := by
        rw [integral_const, smul_eq_mul, mul_one]
        simp only [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  have hT₀_int : Integrable T₀ μ :=
    (integrable_const (1 : ℝ)).mono' hT₀_aesm
      (Filter.Eventually.of_forall fun ω => by simp [Real.norm_eq_abs, hT₀_le ω])
  have hηT₀_int : Integrable (fun ω => η ω * T₀ ω) μ := by
    have heq : (fun ω => η ω * T₀ ω) = fun ω => |η ω| := by
      ext ω; exact mul_real_sign (η ω)
    rw [heq]; exact hη_int.abs
  refine ⟨fun ω => (T₀ ω - c) / denom, ?_, ?_, ?_, ?_⟩
  · exact ((hT₀_int.sub (integrable_const c)).div_const denom).aestronglyMeasurable
  · rw [integral_div, integral_sub hT₀_int (integrable_const c),
        integral_const, Measure.real, IsProbabilityMeasure.measure_univ,
        ENNReal.toReal_one, one_smul, sub_self, zero_div]
  · -- ∫ η * T = 1
    change ∫ ω, η ω * ((T₀ ω - c) / denom) ∂μ = 1
    have hrewrite : (fun ω => η ω * ((T₀ ω - c) / denom)) =
        fun ω => (η ω * T₀ ω - η ω * c) / denom := by ext ω; ring
    rw [hrewrite, integral_div, integral_sub hηT₀_int (hη_int.mul_const c),
        integral_mul_const]
    have hint_ηT₀ : ∫ ω, η ω * T₀ ω ∂μ = denom := by
      change ∫ ω, η ω * Real.sign (η ω) ∂μ = ∫ ω, |η ω| ∂μ
      congr 1; ext ω; exact mul_real_sign (η ω)
    have hmean_η : ∫ ω, η ω ∂μ = 0 := by
      change ∫ ω, (ξ ω ^ (2 : ℕ) - 1) ∂μ = 0
      rw [integral_sub hξ2_int (integrable_const 1), integral_const, smul_eq_mul]
      simp only [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
          one_mul, hl2, sub_self]
    rw [hint_ηT₀, hmean_η, zero_mul, sub_zero, div_self hdenom_ne]
  · exact Filter.Eventually.of_forall fun ω => by
      simp only [abs_div, abs_of_pos hdenom_pos]
      have h_triangle : |T₀ ω - c| ≤ |T₀ ω| + |c| := by
        calc |T₀ ω - c| = |T₀ ω + (-c)| := by rw [sub_eq_add_neg]
          _ ≤ |T₀ ω| + |-c| := abs_add_le _ _
          _ = |T₀ ω| + |c| := by rw [abs_neg]
      calc |T₀ ω - c| / denom
          ≤ (|T₀ ω| + |c|) / denom :=
            div_le_div_of_nonneg_right h_triangle hdenom_pos.le
        _ ≤ (1 + 1) / denom :=
            div_le_div_of_nonneg_right (add_le_add (hT₀_le ω) hc_le) hdenom_pos.le
        _ = 2 / denom := by norm_num
        _ ≤ 2 / (1 - B) :=
            div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) h1mB_pos hdenom_lower

theorem probe_entry_bound_constant (A B : ℝ) :
    max ((2 / A) ^ (2 : ℕ)) (2 / (1 - B)) ≤ K A B := by
  unfold K
  refine max_le_iff.mpr ?_
  constructor
  · have hsq : (2 / A) ^ (2 : ℕ) = 4 / A ^ (2 : ℕ) := by
      ring
    exact hsq ▸ le_max_left (4 / A ^ (2 : ℕ)) (2 / (1 - B))
  · exact le_max_right (4 / A ^ (2 : ℕ)) (2 / (1 - B))

theorem finite_indep_sum_l1_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (ζ : Fin n → Ω → ℝ) (c : Fin n → ℝ)
    (A : ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) ζ μ)
    (h_meas : ∀ i, Measurable (ζ i))
    (h_mean : ∀ i, ∫ ω, ζ i ω ∂μ = 0)
    (h_l2 : ∀ i, ∫ ω, (ζ i ω) ^ (2 : ℕ) ∂μ = 1)
    (h_l1 : ∀ i, A ≤ ∫ ω, |ζ i ω| ∂μ) :
    (A / 4) * Real.sqrt (∑ i, c i ^ (2 : ℕ))
      ≤ randL1Norm μ (fun ω => ∑ i, c i * ζ i ω) := by
  -- Integrability
  have hζ_int : ∀ i, Integrable (ζ i) μ := by
    intro i
    have hξ_sq_int : Integrable (fun ω => (ζ i ω) ^ (2 : ℕ)) μ := by
      by_contra h; have := h_l2 i; rw [integral_undef h] at this; linarith
    exact (hξ_sq_int.add (integrable_const 1)).mono'
      (h_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_abs (ζ i ω), sq_nonneg (|ζ i ω| - 1)])
  set S := fun ω => ∑ i, c i * ζ i ω
  have hS_int : Integrable S μ :=
    integrable_finset_sum _ fun i _ => (hζ_int i).const_mul _
  -- Step 1: desymmetrization
  have h_desymm := desymmetrization_l1_bound μ S hS_int
  -- Step 2: apply symmetric_khintchine_l1_l2 to D on product space
  set D : Fin n → Ω × Ω → ℝ := fun i p => ζ i p.1 - ζ i p.2
  -- Product space bound
  have h_prod_bound : (A / 2) * Real.sqrt (∑ i, c i ^ (2 : ℕ)) ≤
      randL1Norm (μ.prod μ) (fun p => ∑ i, c i * D i p) := by
    -- Use Z = D/√2 with coefficients c' = c·√2
    set Z : Fin n → Ω × Ω → ℝ := fun i p => D i p / Real.sqrt 2
    set c' : Fin n → ℝ := fun i => c i * Real.sqrt 2
    -- ∑ cᵢDᵢ = ∑ c'ᵢZᵢ
    have hDZ : (fun p => ∑ i, c i * D i p) = fun p => ∑ i, c' i * Z i p := by
      ext p; congr 1; ext i; simp only [c', Z, D]
      have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp
    rw [hDZ]
    -- Prerequisites for symmetric_khintchine_l1_l2
    have hZ_indep : iIndepFun (m := fun _ => inferInstance) Z (μ.prod μ) := by
      have hD_indep := iIndepFun_differences μ ζ h_indep h_meas
      have hZ_eq : Z = fun i => (· / Real.sqrt 2) ∘ D i := by ext i p; simp [Z]
      rw [hZ_eq]
      exact hD_indep.comp (fun _ => (· / Real.sqrt 2)) (fun _ => measurable_id.div_const _)
    have hZ_symm : ∀ i, (μ.prod μ).map (Z i) = (μ.prod μ).map (fun p => -(Z i p)) := by
      intro i
      have h_neg_eq_swap : (fun p : Ω × Ω => -(Z i p)) = Z i ∘ Prod.swap := by
        ext ⟨ω₁, ω₂⟩; simp [Z, D]; ring
      have hZi_meas : Measurable (Z i) :=
        (((h_meas i).comp measurable_fst).sub ((h_meas i).comp measurable_snd)).div_const _
      rw [h_neg_eq_swap, ← Measure.map_map hZi_meas measurable_swap,
        Measure.prod_swap]
    have hZ_asm : ∀ i, AEStronglyMeasurable (Z i) (μ.prod μ) := by
      intro i; exact (((h_meas i).comp measurable_fst).sub
        ((h_meas i).comp measurable_snd)).div_const _ |>.aestronglyMeasurable
    have hZ_l2 : ∀ i, ∫ p, (Z i p) ^ (2 : ℕ) ∂(μ.prod μ) = 1 := by
      intro i
      have hrw : (fun p : Ω × Ω => (Z i p) ^ (2 : ℕ)) =
          fun p => ((ζ i p.1) ^ 2 + (ζ i p.2) ^ 2 - 2 * (ζ i p.1 * ζ i p.2)) / 2 := by
        ext p; simp only [Z, D]; rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
      rw [hrw, integral_div]
      have h1 := integral_fun_fst (μ := μ) (ν := μ) (fun ω => (ζ i ω) ^ (2 : ℕ))
      have h2 := integral_fun_snd (μ := μ) (ν := μ) (fun ω => (ζ i ω) ^ (2 : ℕ))
      have h3 := integral_prod_mul (μ := μ) (ν := μ) (fun ω => ζ i ω) (fun ω => ζ i ω)
      simp only [Measure.real, IsProbabilityMeasure.measure_univ,
        ENNReal.toReal_one, one_smul] at h1 h2 h3
      have hξ_sq_int : Integrable (fun ω => (ζ i ω) ^ (2 : ℕ)) μ := by
        by_contra h; have := h_l2 i; rw [integral_undef h] at this; linarith
      have hζsq_fst : Integrable (fun p : Ω × Ω => (ζ i p.1) ^ (2 : ℕ)) (μ.prod μ) :=
        hξ_sq_int.comp_fst μ
      have hζsq_snd : Integrable (fun p : Ω × Ω => (ζ i p.2) ^ (2 : ℕ)) (μ.prod μ) :=
        hξ_sq_int.comp_snd μ
      have hζζ : Integrable (fun p : Ω × Ω => 2 * (ζ i p.1 * ζ i p.2)) (μ.prod μ) :=
        ((hζ_int i).mul_prod (hζ_int i)).const_mul 2
      have key : ∫p : Ω×Ω, (ζ i p.1)^2 + (ζ i p.2)^2 - 2 * (ζ i p.1 * ζ i p.2) ∂(μ.prod μ) = 2 := by
        have h4 : ∫ p : Ω × Ω, (ζ i p.1)^2 ∂(μ.prod μ) = 1 := by rw [h1, h_l2 i]
        have h5 : ∫ p : Ω × Ω, (ζ i p.2)^2 ∂(μ.prod μ) = 1 := by rw [h2, h_l2 i]
        have h6 : ∫ p : Ω × Ω, ζ i p.1 * ζ i p.2 ∂(μ.prod μ) = 0 := by
          rw [h3, h_mean i, zero_mul]
        calc ∫ p, (ζ i p.1)^2 + (ζ i p.2)^2 - 2 * (ζ i p.1 * ζ i p.2) ∂(μ.prod μ)
            = ∫ p, (ζ i p.1)^2 ∂(μ.prod μ) + ∫ p, (ζ i p.2)^2 ∂(μ.prod μ) -
              2 * ∫ p, ζ i p.1 * ζ i p.2 ∂(μ.prod μ) := by
              have h_split := integral_sub (hζsq_fst.add hζsq_snd) hζζ (μ := μ.prod μ)
              simp only [Pi.add_apply] at h_split
              rw [h_split, integral_add hζsq_fst hζsq_snd, integral_const_mul]
          _ = 1 + 1 - 2 * 0 := by rw [h4, h5, h6]
          _ = 2 := by ring
      linarith
    have hZ_l1 : ∀ i, A / Real.sqrt 2 ≤ ∫ p, |Z i p| ∂(μ.prod μ) := by
      intro i
      have hrw : (fun p : Ω × Ω => |Z i p|) = fun p => |D i p| / Real.sqrt 2 := by
        ext p; simp [Z, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
      rw [hrw, integral_div]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hD_int : Integrable (D i) (μ.prod μ) :=
        ((hζ_int i).comp_fst μ).sub ((hζ_int i).comp_snd μ)
      rw [show (fun p : Ω × Ω => |D i p|) = (fun p => ‖D i p‖) from by
        ext; simp [Real.norm_eq_abs]]
      rw [integral_prod_symm _ hD_int.norm]
      calc A ≤ ∫ ω₂, |ζ i ω₂| ∂μ := h_l1 i
        _ ≤ ∫ ω₂, ∫ ω₁, ‖D i (ω₁, ω₂)‖ ∂μ ∂μ := by
            apply integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hD_int.norm.integral_prod_right)
              (Filter.Eventually.of_forall fun ω₂ => by
                simp only [D, Real.norm_eq_abs]
                calc |ζ i ω₂| = |0 - ζ i ω₂| := by simp
                  _ = |∫ ω₁, (ζ i ω₁ - ζ i ω₂) ∂μ| := by
                      congr 1
                      rw [integral_sub (hζ_int i) (integrable_const _), integral_const,
                          smul_eq_mul]
                      simp only [Measure.real, IsProbabilityMeasure.measure_univ,
                          ENNReal.toReal_one, one_mul, h_mean i, zero_sub]
                  _ ≤ ∫ ω₁, |ζ i ω₁ - ζ i ω₂| ∂μ := by
                      have := norm_integral_le_integral_norm (μ := μ)
                        (fun ω₁ => ζ i ω₁ - ζ i ω₂)
                      simp only [Real.norm_eq_abs] at this; exact this)
    have key := symmetric_khintchine_l1_l2 (μ.prod μ) Z c' (A / Real.sqrt 2)
      hZ_indep hZ_symm hZ_asm hZ_l2 hZ_l1
    have hc'sq : ∑ i, c' i ^ (2 : ℕ) = 2 * ∑ i, c i ^ (2 : ℕ) := by
      simp only [c']; simp_rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [show ∑ x : Fin n, c x ^ 2 * 2 = ∑ x : Fin n, 2 * c x ^ 2 from
        Finset.sum_congr rfl (fun x _ => by ring)]
      rw [← Finset.mul_sum]
    calc (A / 2) * Real.sqrt (∑ i, c i ^ (2 : ℕ))
        = (A / Real.sqrt 2 / 2) * Real.sqrt (∑ i, c' i ^ (2 : ℕ)) := by
          rw [hc'sq, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
      _ ≤ randL1Norm (μ.prod μ) (fun p => ∑ i, c' i * Z i p) := key
  -- Step 3: combine desymmetrization and product bound
  have hSD : (fun p : Ω × Ω => ∑ i, c i * D i p) =
      fun p => S p.1 - S p.2 := by
    ext p; simp only [S, D, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
  rw [hSD] at h_prod_bound
  have hR_nn : 0 ≤ randL1Norm μ S := by
    unfold randL1Norm; exact integral_nonneg fun ω => abs_nonneg _
  linarith

-- to_mathlib: Mathlib.MeasureTheory.Integral.Bochner.Basic
/-- From `∫ U = 0` and `mσ ≤ ∫|U|`, deduce `∫ max(U,0) ≥ mσ/2`. -/
private lemma pos_part_integral_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → ℝ} (m σ : ℝ)
    (hU_int : Integrable U μ) (hmean : ∫ ω, U ω ∂μ = 0)
    (hl1 : m * σ ≤ randL1Norm μ U) :
    m * σ / 2 ≤ ∫ ω, max (U ω) 0 ∂μ := by
  have hmax_eq : (fun ω => max (U ω) 0) = fun ω => (U ω + |U ω|) / 2 := by
    ext ω; by_cases h : 0 ≤ U ω
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · push_neg at h; rw [max_eq_right (le_of_lt h), abs_of_neg h]; ring
  rw [hmax_eq, integral_div, integral_add hU_int hU_int.abs, hmean, zero_add]
  simp only [randL1Norm] at hl1; linarith

-- to_mathlib: Mathlib.MeasureTheory.Integral.Bochner.Basic
/-- Cauchy-Schwarz on a tail set: `∫_{U ≥ t} U ≤ ‖U‖₂ · √P(U ≥ t)`. -/
private lemma cauchy_schwarz_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → ℝ} (σ : ℝ) (t : ℝ)
    (hU_meas : Measurable U) (hU_int : Integrable U μ)
    (hU_sq_int : Integrable (fun ω => U ω ^ (2 : ℕ)) μ)
    (hl2 : randL2Norm μ U = σ) :
    ∫ ω in {ω | t ≤ U ω}, U ω ∂μ ≤ σ * Real.sqrt (μ {ω | t ≤ U ω}).toReal := by
  set S := {ω | t ≤ U ω}
  set P := (μ S).toReal
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hU_meas
  have hσ_nn : 0 ≤ σ := by rw [← hl2]; exact Real.sqrt_nonneg _
  by_cases hint_neg : ∫ ω in S, U ω ∂μ ≤ 0
  · exact le_trans hint_neg (mul_nonneg hσ_nn (Real.sqrt_nonneg _))
  · push_neg at hint_neg
    have hP_nn : 0 ≤ P := ENNReal.toReal_nonneg
    suffices hsq : (∫ ω in S, U ω ∂μ) ^ 2 ≤ σ ^ 2 * P by
      have h_lhs_nn : 0 ≤ ∫ ω in S, U ω ∂μ := le_of_lt hint_neg
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq h_lhs_nn, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_nn] at this
    -- (∫_S U)² ≤ (∫_S U²) · P ≤ σ² · P
    have hU_sq_int_S : IntegrableOn (fun ω => U ω ^ (2 : ℕ)) S μ := hU_sq_int.integrableOn
    have hU_int_S : IntegrableOn U S μ := hU_int.integrableOn
    have h_sq_le : ∫ ω in S, U ω ^ (2 : ℕ) ∂μ ≤ σ ^ 2 := by
      have h_sq_mono := setIntegral_le_integral (s := S) hU_sq_int
        (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      have hσ_sq : σ ^ 2 = ∫ ω, U ω ^ (2 : ℕ) ∂μ := by
        have : σ = Real.sqrt (∫ ω, |U ω| ^ (2 : ℕ) ∂μ) := by rw [← hl2]; rfl
        rw [this, Real.sq_sqrt (integral_nonneg (fun ω => by positivity))]
        congr 1; ext ω; rw [sq_abs]
      linarith
    have h_meas_S : ∫ ω in S, (1 : ℝ) ∂μ = P := by simp [Measure.real, P]
    have h_a_nn : 0 ≤ ∫ ω in S, U ω ^ (2 : ℕ) ∂μ :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    -- Discriminant Cauchy-Schwarz: (∫_S U)² ≤ (∫_S U²) * μ(S)
    have h_cs_inner : (∫ ω in S, U ω ∂μ) ^ 2 ≤ (∫ ω in S, U ω ^ (2 : ℕ) ∂μ) * P := by
      have h_discr : ∀ s : ℝ, 0 ≤ (∫ ω in S, U ω ^ (2 : ℕ) ∂μ) * s ^ 2 -
          2 * (∫ ω in S, U ω ∂μ) * s + P := by
        intro s
        have h_expand : ∫ ω in S, (s * U ω - 1) ^ (2 : ℕ) ∂μ =
            s ^ 2 * (∫ ω in S, U ω ^ (2 : ℕ) ∂μ) -
            2 * s * (∫ ω in S, U ω ∂μ) + P := by
          calc ∫ ω in S, (s * U ω - 1) ^ (2 : ℕ) ∂μ
              = ∫ ω in S, (s ^ 2 * U ω ^ (2 : ℕ) + -(2 * s) * U ω + 1) ∂μ := by
                congr 1; ext ω; ring
            _ = (∫ ω in S, (s ^ 2 * U ω ^ (2 : ℕ) + -(2 * s) * U ω) ∂μ) +
                ∫ ω in S, (1 : ℝ) ∂μ :=
                integral_add ((hU_sq_int_S.const_mul _).add (hU_int_S.const_mul _))
                  (integrableOn_const (measure_ne_top μ S))
            _ = ((∫ ω in S, s ^ 2 * U ω ^ (2 : ℕ) ∂μ) +
                 ∫ ω in S, -(2 * s) * U ω ∂μ) + P := by
                rw [integral_add (hU_sq_int_S.const_mul _) (hU_int_S.const_mul _), h_meas_S]
            _ = s ^ 2 * (∫ ω in S, U ω ^ (2 : ℕ) ∂μ) -
                2 * s * (∫ ω in S, U ω ∂μ) + P := by
                rw [integral_const_mul, integral_const_mul]; ring
        linarith [integral_nonneg_of_ae (μ := μ.restrict S)
          (Filter.Eventually.of_forall fun ω => sq_nonneg (s * U ω - 1))]
      by_cases ha0 : ∫ ω in S, U ω ^ (2 : ℕ) ∂μ = 0
      · have : ∫ ω in S, U ω ∂μ = 0 := by
          have hU_ae_zero : ∀ᵐ ω ∂(μ.restrict S), U ω = 0 := by
            have := (integral_eq_zero_iff_of_nonneg_ae
              (Filter.Eventually.of_forall fun ω => sq_nonneg _) hU_sq_int_S).mp ha0
            filter_upwards [this] with ω hω
            exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hω
          exact integral_eq_zero_of_ae (hU_ae_zero.mono fun ω h => h)
        simp [this, ha0]
      · have ha_pos := lt_of_le_of_ne h_a_nn (Ne.symm ha0)
        set a := ∫ ω in S, U ω ^ (2 : ℕ) ∂μ
        set b := ∫ ω in S, U ω ∂μ
        have hspec := h_discr (b / a)
        have : a * (b / a) ^ 2 - 2 * b * (b / a) + P = P - b ^ 2 / a := by field_simp; ring
        rw [this] at hspec
        calc b ^ 2 = a * (b ^ 2 / a) := by field_simp
          _ ≤ a * P := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ha_pos)
    calc (∫ ω in S, U ω ∂μ) ^ 2
        ≤ (∫ ω in S, U ω ^ (2 : ℕ) ∂μ) * P := h_cs_inner
      _ ≤ σ ^ 2 * P := mul_le_mul_of_nonneg_right h_sq_le hP_nn

theorem two_sided_mass_of_mean_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {U : Ω → ℝ} (m σ : ℝ)
    (hU_meas : Measurable U)
    (hU_int : Integrable U μ)
    (hU_sq_int : Integrable (fun ω => U ω ^ (2 : ℕ)) μ)
    (hmean : ∫ ω, U ω ∂μ = 0)
    (hl2 : randL2Norm μ U = σ)
    (hl1 : m * σ ≤ randL1Norm μ U)
    (hm : 0 < m)
    (hσ_pos : 0 < σ) :
    (μ {ω | (m / 4) * σ ≤ U ω}).toReal ≥ m ^ (2 : ℕ) / 16 := by
  set t := (m / 4) * σ with ht_def
  set P := (μ {ω | t ≤ U ω}).toReal with hP_def
  have hS_meas : MeasurableSet {ω | t ≤ U ω} := measurableSet_le measurable_const hU_meas
  have hP_nn : 0 ≤ P := ENNReal.toReal_nonneg
  -- Step 1: ∫ max(U, 0) ≥ mσ/2
  have hpos := pos_part_integral_lower μ m σ hU_int hmean hl1
  set S := {ω | t ≤ U ω}
  -- Step 2: ∫ max(U,0) ≤ t + ∫_{U ≥ t} U
  have h_split : ∫ ω, max (U ω) 0 ∂μ ≤ t + ∫ ω in S, U ω ∂μ := by
    have hpw : ∀ ω, max (U ω) 0 ≤ t + S.indicator U ω := by
      intro ω; simp only [Set.indicator_apply]
      by_cases h : ω ∈ S
      · rw [if_pos h]
        have hUω : 0 ≤ U ω := le_trans (by positivity : 0 ≤ t) (Set.mem_setOf.mp h)
        rw [max_eq_left hUω]; linarith [mul_pos (div_pos hm (by norm_num : (0:ℝ) < 4)) hσ_pos]
      · rw [if_neg h, add_zero]
        simp only [S, Set.mem_setOf_eq, not_le] at h
        exact max_le (le_of_lt h) (by positivity)
    calc ∫ ω, max (U ω) 0 ∂μ
        ≤ ∫ ω, (t + S.indicator U ω) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => le_max_right _ _)
            ((integrable_const t).add (hU_int.indicator hS_meas))
            (Filter.Eventually.of_forall hpw)
      _ = t + ∫ ω in S, U ω ∂μ := by
          rw [integral_add (integrable_const t) (hU_int.indicator hS_meas),
              integral_const, smul_eq_mul, Measure.real, IsProbabilityMeasure.measure_univ,
              ENNReal.toReal_one, one_mul, integral_indicator hS_meas]
  -- Step 3: Cauchy-Schwarz on tail
  have h_cs : ∫ ω in S, U ω ∂μ ≤ σ * Real.sqrt P :=
    cauchy_schwarz_tail μ σ t hU_meas hU_int hU_sq_int hl2
  -- Step 4: Chain inequalities
  have h_chain : m * σ / 2 ≤ t + σ * Real.sqrt P := by
    calc m * σ / 2
      _ ≤ ∫ ω, max (U ω) 0 ∂μ := hpos
      _ ≤ t + ∫ ω in S, U ω ∂μ := h_split
      _ ≤ t + σ * Real.sqrt P := by linarith [h_cs]
  have h_quarter : m / 4 * σ ≤ σ * Real.sqrt P := by linarith
  have h_div : m / 4 ≤ Real.sqrt P := by
    have h : σ * (m / 4) ≤ σ * Real.sqrt P := by linarith
    exact le_of_mul_le_mul_left h hσ_pos
  have hm4_pos : (0 : ℝ) < m / 4 := by positivity
  rw [ge_iff_le]
  have h_sq : (m / 4) ^ 2 ≤ P :=
    (Real.le_sqrt hm4_pos.le hP_nn).mp h_div
  calc m ^ (2 : ℕ) / 16 = (m / 4) ^ 2 := by ring
    _ ≤ P := h_sq

theorem finite_projected_sum_two_sided_mass
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (ξ : Fin n → Ω → ℝ) (c : Fin n → ℝ) (A : ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) ξ μ)
    (h_meas : ∀ i, Measurable (ξ i))
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    (h_l2 : ∀ i, ∫ ω, (ξ i ω) ^ (2 : ℕ) ∂μ = 1)
    (h_l1 : ∀ i, A ≤ ∫ ω, |ξ i ω| ∂μ)
    (hA : 0 < A) (hn : 0 < n) :
    (μ {ω | (A / 16) * Real.sqrt (∑ i, c i ^ (2 : ℕ)) ≤
        ∑ i, c i * ξ i ω}).toReal ≥ A ^ (2 : ℕ) / 256 := by
  set S : Ω → ℝ := fun ω => ∑ i, c i * ξ i ω
  set σ := Real.sqrt (∑ i, c i ^ (2 : ℕ))
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun i _ => (h_meas i).const_mul _
  -- Integrability
  have hξ_sq_int : ∀ i, Integrable (fun ω => (ξ i ω) ^ (2 : ℕ)) μ := by
    intro i; by_contra h; have := h_l2 i; rw [integral_undef h] at this; linarith
  have hξ_int : ∀ i, Integrable (ξ i) μ := by
    intro i
    exact ((hξ_sq_int i).add (integrable_const 1)).mono'
      (h_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_abs (ξ i ω), sq_nonneg (|ξ i ω| - 1)])
  have hS_int : Integrable S μ :=
    integrable_finset_sum _ fun i _ => (hξ_int i).const_mul _
  -- S² integrability
  have hS_sq_int : Integrable (fun ω => S ω ^ (2 : ℕ)) μ := by
    have h_bound : Integrable
        (fun ω => (∑ i, c i ^ (2 : ℕ)) * ∑ i, (ξ i ω) ^ (2 : ℕ)) μ :=
      (integrable_finset_sum _ fun i _ => hξ_sq_int i).const_mul _
    exact h_bound.mono' ((hS_meas.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => ξ i ω))
  -- Mean zero
  have hS_mean : ∫ ω, S ω ∂μ = 0 := by
    simp only [S, integral_finset_sum _ (fun i _ => (hξ_int i).const_mul _),
               integral_const_mul, h_mean, mul_zero, Finset.sum_const_zero]
  -- Variance: ∫ S² = ∑ cᵢ²
  have hS_var : ∫ ω, S ω ^ (2 : ℕ) ∂μ = ∑ i, c i ^ (2 : ℕ) := by
    have h_expand : (fun ω => (∑ i, c i * ξ i ω) ^ (2 : ℕ)) =
        fun ω => ∑ i, ∑ j, (c i * ξ i ω) * (c j * ξ j ω) := by
      ext ω; rw [sq, Finset.sum_mul]; congr 1; ext i; rw [Finset.mul_sum]
    -- Integrability of cross terms
    have hcξ_int : ∀ i, Integrable (fun ω => c i * ξ i ω) μ :=
      fun i => (hξ_int i).const_mul _
    have h_term_int : ∀ i j, Integrable (fun ω => (c i * ξ i ω) * (c j * ξ j ω)) μ := by
      intro i j
      apply ((hξ_sq_int i).const_mul (c i ^ 2)).add
        ((hξ_sq_int j).const_mul (c j ^ 2)) |>.mono'
        (((h_meas i).const_mul _).mul ((h_meas j).const_mul _)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          simp only [Real.norm_eq_abs, Pi.add_apply]
          have h1 := sq_nonneg (c i * ξ i ω - c j * ξ j ω)
          have h3 : |((c i * ξ i ω) * (c j * ξ j ω))| ≤
              c i ^ 2 * (ξ i ω) ^ 2 + c j ^ 2 * (ξ j ω) ^ 2 := by
            rw [abs_mul]
            nlinarith [sq_abs (c i * ξ i ω), sq_abs (c j * ξ j ω),
                       sq_nonneg (|c i * ξ i ω| - |c j * ξ j ω|),
                       abs_nonneg (c i * ξ i ω), abs_nonneg (c j * ξ j ω)]
          linarith)
    change ∫ ω, (∑ i, c i * ξ i ω) ^ (2 : ℕ) ∂μ = ∑ i, c i ^ (2 : ℕ)
    rw [h_expand]
    rw [integral_finset_sum _ (fun i _ =>
      integrable_finset_sum _ fun j _ => h_term_int i j)]
    simp_rw [integral_finset_sum _ (fun j _ => h_term_int _ j)]
    congr 1; ext i
    have hdiag : ∫ ω, (c i * ξ i ω) * (c i * ξ i ω) ∂μ = c i ^ (2 : ℕ) := by
      rw [show (fun ω => (c i * ξ i ω) * (c i * ξ i ω)) =
          fun ω => c i ^ (2 : ℕ) * (ξ i ω) ^ (2 : ℕ) from by ext; ring]
      rw [integral_const_mul, h_l2 i, mul_one]
    have hcross : ∀ j, j ≠ i → ∫ ω, (c i * ξ i ω) * (c j * ξ j ω) ∂μ = 0 := by
      intro j hij
      rw [show (fun ω => (c i * ξ i ω) * (c j * ξ j ω)) =
          fun ω => (c i * c j) * (ξ i ω * ξ j ω) from by ext; ring,
        integral_const_mul]
      have h_ij : IndepFun (ξ i) (ξ j) μ := h_indep.indepFun hij.symm
      have h_cross : ∫ a, ξ i a * ξ j a ∂μ = 0 := by
        have := h_ij.integral_mul_eq_mul_integral
          (hξ_int i).aestronglyMeasurable (hξ_int j).aestronglyMeasurable
        simp only [Pi.mul_apply] at this
        rw [this, h_mean i, zero_mul]
      simp only [h_cross, mul_zero]
    rw [Fintype.sum_eq_add_sum_compl i, hdiag,
        Finset.sum_eq_zero (fun j hj => hcross j (by simpa using Finset.mem_compl.mp hj)),
        add_zero]
  -- L2 norm
  have hS_l2 : randL2Norm μ S = σ := by
    unfold randL2Norm randL2Sq
    congr 1
    change ∫ ω, |S ω| ^ (2 : ℕ) ∂μ = ∑ i, c i ^ (2 : ℕ)
    simp_rw [sq_abs]; exact hS_var
  -- L1 lower bound
  have hS_l1 : A / 4 * σ ≤ randL1Norm μ S :=
    finite_indep_sum_l1_lower μ ξ c A h_indep h_meas h_mean h_l2 h_l1
  by_cases hσ : σ = 0
  · -- σ = 0 means all c i = 0, so S = 0
    have hσ_eq : ∑ i, c i ^ (2 : ℕ) = 0 := by
      rwa [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hσ
    have hc_zero : ∀ i, c i = 0 := by
      intro i
      have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i)) |>.mp hσ_eq i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp this
    have hS_zero : ∀ ω, S ω = 0 := by intro ω; simp [S, hc_zero]
    simp only [hσ, mul_zero]
    rw [show {ω | (0 : ℝ) ≤ S ω} = Set.univ from by ext; simp [hS_zero]]
    rw [show (μ Set.univ).toReal = 1 from by
      rw [IsProbabilityMeasure.measure_univ]; simp]
    -- A ≤ 1 from Jensen (E|ξ|)² ≤ E(ξ²) = 1
    have ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hA_le : A ≤ 1 := by
      have h_nn : 0 ≤ ∫ ω, |ξ i ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
      have h_sq_bound : (∫ ω, |ξ i ω| ∂μ) ^ (2 : ℕ) ≤ 1 := by
        have := sq_integral_le_integral_sq (ξ i) (hξ_int i) (hξ_sq_int i)
        linarith [h_l2 i]
      nlinarith [h_l1 i]
    nlinarith [sq_nonneg (1 - A)]
  · have hσ_pos : 0 < σ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ)
    have key := two_sided_mass_of_mean_zero μ (A / 4) σ
      hS_meas hS_int hS_sq_int hS_mean hS_l2 hS_l1 (by linarith) hσ_pos
    have heq : {ω | A / 4 / 4 * σ ≤ S ω} = {ω | A / 16 * σ ≤ S ω} := by
      congr 1; ext ω; constructor <;> intro h <;> linarith
    rw [heq] at key
    linarith [show (A / 4) ^ (2 : ℕ) / 16 = A ^ (2 : ℕ) / 256 from by ring]

end QuantitativePR
