import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace QuantitativePR

set_option maxHeartbeats 400000 in
-- Placeholder stub for a counting argument that will likely need heavier automation.
theorem chebyshev_indicator_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (X : Fin m → Ω → ℝ)
    (hX_01 : ∀ j ω, X j ω = 0 ∨ X j ω = 1)
    (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun (m := fun _ => inferInstance) X μ)
    (hX_mean : ∀ j, 1 / 1024 ≤ ∫ ω, X j ω ∂μ)
    (hm : 1024 ≤ (m : ℝ) / 1024) :
    (μ {ω | (∑ j, X j ω) < 256}).toReal ≤ 1 / 16 := by
  classical
  let K : Ω → ℝ := fun ω => ∑ j: Fin m, X j ω
  have hK_meas : Measurable K :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  have hX_nonneg : ∀ j ω, 0 ≤ X j ω := by
    intro j ω; rcases hX_01 j ω with h | h <;> simp [h]
  have hX_le_one : ∀ j ω, X j ω ≤ 1 := by
    intro j ω; rcases hX_01 j ω with h | h <;> simp [h]
  have hXj_int: ∀ j, Integrable (X j) μ := by
    intro j
    exact (MemLp.of_bound (hX_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rcases hX_01 j ω with h | h <;> simp [h])).integrable one_le_two
  have hEK : 1024 ≤ ∫ ω, K ω ∂μ := by
    calc 1024 ≤ (m : ℝ) * (1 / 1024) := by linarith
      _ ≤ ∑ j : Fin m, (1 / 1024) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j, ∫ ω, X j ω ∂μ := Finset.sum_le_sum fun j _ => hX_mean j
      _ = ∫ ω, K ω ∂μ := (integral_finset_sum Finset.univ fun i _ => hXj_int i).symm
  have hXj_memLp : ∀ j, MemLp (X j) 2 μ := by
    intro j; exact MemLp.of_bound (hX_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rcases hX_01 j ω with h | h <;> simp [h])
  have hK_memLp : MemLp K 2 μ := by
    refine MemLp.of_bound hK_meas.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [K, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hX_nonneg j ω)]
    calc ∑ j ∈ Finset.univ, X j ω
        ≤ ∑ j ∈ Finset.univ, (1 : ℝ) := Finset.sum_le_sum fun j _ => hX_le_one j ω
      _ = ↑m := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hvar_X_ : ∀ j, variance (X j) μ ≤ ∫ ω, X j ω ∂μ := by
    intro j
    have h01 : ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun ω => ⟨hX_nonneg j ω, hX_le_one j ω⟩
    calc variance (X j) μ
        ≤ (1 - ∫ ω, X j ω ∂μ) * (∫ ω, X j ω ∂μ - 0) :=
          variance_le_sub_mul_sub h01 (hX_meas j).aemeasurable
      _ = (∫ ω, X j ω ∂μ) * (1 - ∫ ω, X j ω ∂μ) := by ring
      _ ≤ (∫ ω, X j ω ∂μ) * 1 := by
          apply mul_le_mul_of_nonneg_left (by linarith [hX_mean j]) (by linarith [hX_mean j])
      _ = ∫ ω, X j ω ∂μ := mul_one _
  have hpairwise : Set.Pairwise (↑(Finset.univ : Finset (Fin m)))
      (fun i j => IndepFun (X i) (X j) μ) :=
    fun i _ j _ hij => hX_indep.indepFun hij
  have hvar_sum : variance (∑ j ∈ Finset.univ, X j) μ =
      ∑ j ∈ Finset.univ, variance (X j) μ :=
    IndepFun.variance_sum (fun i _ => hXj_memLp i) hpairwise
  have hvar_K_le_mean : variance K μ ≤ ∫ ω, K ω ∂μ := by
    have hK_var_eq : variance K μ = variance (∑ j ∈ Finset.univ, X j) μ := by
      congr 1; ext ω; simp [K]
    rw [hK_var_eq, hvar_sum]
    calc ∑ j ∈ Finset.univ, variance (X j) μ
        ≤ ∑ j ∈ Finset.univ, ∫ ω, X j ω ∂μ :=
          Finset.sum_le_sum fun j _ => hvar_X_ j
      _ = ∫ ω, K ω ∂μ := by
          rw [← integral_finset_sum Finset.univ fun i _ => hXj_int i]
  set μK := ∫ ω, K ω ∂μ
  have hc_pos : (0 : ℝ) < μK - 256 := by linarith
  have hsubset : {ω | K ω < 256} ⊆ {ω | μK - 256 ≤ |K ω - μK|} := by
    intro ω hω; simp only [Set.mem_setOf_eq] at hω ⊢
    rw [abs_of_nonpos (by linarith)]; linarith
  calc (μ {ω | (∑ j, X j ω) < 256}).toReal
      = (μ {ω | K ω < 256}).toReal := by simp [K]
    _ ≤ (μ {ω | μK - 256 ≤ |K ω - μK|}).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    _ ≤ variance K μ / (μK - 256) ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg K μ) (sq_nonneg _))
          (meas_ge_le_variance_div_sq hK_memLp hc_pos)
    _ ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (pow_pos hc_pos 2) (by positivity : (0:ℝ) < 16)]
        nlinarith [hvar_K_le_mean,
          mul_nonneg (show (0 : ℝ) ≤ μK by linarith) (show (0 : ℝ) ≤ μK - 528 by linarith)]

set_option maxHeartbeats 400000 in
-- Placeholder stub for a counting argument that will likely need heavier automation.
theorem chebyshev_indicator_tail'
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (X : Fin m → Ω → ℝ)
    (hX_01 : ∀ j ω, X j ω = 0 ∨ X j ω = 1)
    (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun (m := fun _ => inferInstance) X μ)
    (hEK : 1024 ≤ ∑ j, ∫ ω, X j ω ∂μ) :
    (μ {ω | (∑ j, X j ω) < 256}).toReal ≤ 1 / 16 := by
  classical
  let K : Ω → ℝ := fun ω => ∑ j : Fin m, X j ω
  have hK_meas : Measurable K :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  have hX_nonneg : ∀ j ω, 0 ≤ X j ω := by
    intro j ω; rcases hX_01 j ω with h | h <;> simp [h]
  have hX_le_one : ∀ j ω, X j ω ≤ 1 := by
    intro j ω; rcases hX_01 j ω with h | h <;> simp [h]
  have hXj_int : ∀ j, Integrable (X j) μ := fun j =>
    (MemLp.of_bound (hX_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rcases hX_01 j ω with h | h <;> simp [h])).integrable one_le_two
  have hEK' : 1024 ≤ ∫ ω, K ω ∂μ := by
    calc 1024 ≤ ∑ j, ∫ ω, X j ω ∂μ := hEK
      _ = ∫ ω, K ω ∂μ := (integral_finset_sum Finset.univ fun i _ => hXj_int i).symm
  have hXj_memLp : ∀ j, MemLp (X j) 2 μ := fun j =>
    MemLp.of_bound (hX_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rcases hX_01 j ω with h | h <;> simp [h])
  have hK_memLp : MemLp K 2 μ := by
    refine MemLp.of_bound hK_meas.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [K, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hX_nonneg j ω)]
    calc ∑ j ∈ Finset.univ, X j ω
        ≤ ∑ j ∈ Finset.univ, (1 : ℝ) := Finset.sum_le_sum fun j _ => hX_le_one j ω
      _ = ↑m := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hvar_K_le_mean : variance K μ ≤ ∫ ω, K ω ∂μ := by
    have hK_var_eq : variance K μ = variance (∑ j ∈ Finset.univ, X j) μ := by
      congr 1; ext ω; simp [K]
    rw [hK_var_eq, IndepFun.variance_sum (fun i _ => hXj_memLp i)
      (fun i _ j _ hij => hX_indep.indepFun hij)]
    calc ∑ j ∈ Finset.univ, variance (X j) μ
        ≤ ∑ j ∈ Finset.univ, ∫ ω, X j ω ∂μ := Finset.sum_le_sum fun j _ => by
          have h01 : ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
            Filter.Eventually.of_forall fun ω => ⟨hX_nonneg j ω, hX_le_one j ω⟩
          have hEj_nonneg : 0 ≤ ∫ ω, X j ω ∂μ := integral_nonneg fun ω => hX_nonneg j ω
          have hEj_le_one : ∫ ω, X j ω ∂μ ≤ 1 := by
            calc ∫ ω, X j ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
                  integral_mono_of_nonneg
                    (Filter.Eventually.of_forall fun ω => hX_nonneg j ω)
                    (integrable_const 1)
                    (Filter.Eventually.of_forall fun ω => hX_le_one j ω)
              _ = 1 := by simp
          calc variance (X j) μ
              ≤ (1 - ∫ ω, X j ω ∂μ) * (∫ ω, X j ω ∂μ - 0) :=
                variance_le_sub_mul_sub h01 (hX_meas j).aemeasurable
            _ = (1 - ∫ ω, X j ω ∂μ) * ∫ ω, X j ω ∂μ := by ring
            _ ≤ 1 * ∫ ω, X j ω ∂μ := by
                apply mul_le_mul_of_nonneg_right _ hEj_nonneg; linarith
            _ = ∫ ω, X j ω ∂μ := one_mul _
      _ = ∫ ω, K ω ∂μ :=
          (integral_finset_sum Finset.univ fun i _ => hXj_int i).symm
  set μK := ∫ ω, K ω ∂μ
  have hc_pos : (0 : ℝ) < μK - 256 := by linarith
  calc (μ {ω | (∑ j, X j ω) < 256}).toReal
      = (μ {ω | K ω < 256}).toReal := by simp [K]
    _ ≤ (μ {ω | μK - 256 ≤ |K ω - μK|}).toReal := by
        exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => by
          simp only [Set.mem_setOf_eq] at hω ⊢; rw [abs_of_nonpos (by linarith)]; linarith)
    _ ≤ variance K μ / (μK - 256) ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg K μ) (sq_nonneg _))
          (meas_ge_le_variance_div_sq hK_memLp hc_pos)
    _ ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (pow_pos hc_pos 2) (by positivity : (0:ℝ) < 16)]
        nlinarith [hvar_K_le_mean,
          mul_nonneg (show (0 : ℝ) ≤ μK by linarith) (show (0 : ℝ) ≤ μK - 528 by linarith)]

set_option maxHeartbeats 400000 in
-- Placeholder stub for a counting argument that will likely need heavier automation.
theorem chebyshev_active_count'
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M_blocks : ℕ} (Y : Fin M_blocks → Ω → ℝ) (a : ℝ)
    (hY_indep : iIndepFun (m := fun _ => inferInstance) Y μ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hEK_sum : 1024 ≤ ∑ j, (μ {ω | a ≤ |Y j ω|}).toReal) :
    (μ {ω | (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card < 256}).toReal ≤ 1 / 16 := by
  let Xind : Fin M_blocks → Ω → ℝ := fun j ω => if a ≤ |Y j ω| then 1 else 0
  have hXind_meas_set : ∀ j, MeasurableSet {ω : Ω | a ≤ |Y j ω|} :=
    fun j => measurableSet_le measurable_const (continuous_abs.measurable.comp (hY_meas j))
  have hXind_meas : ∀ j, Measurable (Xind j) := fun j =>
    Measurable.ite (hXind_meas_set j) measurable_const measurable_const
  have hsubset : {ω | (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card < 256} ⊆
      {ω | ∑ j, Xind j ω < 256} := by
    intro ω hω; simp only [Set.mem_setOf_eq] at *
    have : ((Finset.univ.filter (fun j => a ≤ |Y j ω|)).card : ℝ) = ∑ j, Xind j ω := by
      simp only [Xind]; rw [show (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card =
        ∑ j ∈ Finset.univ, (if a ≤ |Y j ω| then 1 else 0 : ℕ) from by
        rw [Finset.sum_boole]; rfl]; push_cast; norm_cast
    rw [← this]; exact_mod_cast hω
  have hXind_mean_sum : 1024 ≤ ∑ j, ∫ ω, Xind j ω ∂μ := by
    calc 1024 ≤ ∑ j, (μ {ω | a ≤ |Y j ω|}).toReal := hEK_sum
      _ = ∑ j, ∫ ω, Xind j ω ∂μ := by
          congr 1; ext j
          have : (fun ω => Xind j ω) = {ω | a ≤ |Y j ω|}.indicator (fun _ => (1 : ℝ)) :=
            funext fun ω => by simp [Xind, Set.indicator, Set.mem_setOf_eq]
          rw [this, integral_indicator_const _ (hXind_meas_set j)]
          simp [Measure.real, smul_eq_mul]
  have hXind_indep : iIndepFun (m := fun _ => inferInstance) Xind μ := by
    change iIndepFun (fun j => (fun x => if a ≤ |x| then (1 : ℝ) else 0) ∘ Y j) μ
    exact hY_indep.comp _ fun _ =>
      Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        measurable_const measurable_const
  exact le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset))
    (chebyshev_indicator_tail' μ Xind
      (fun j ω => by simp only [Xind]; split_ifs <;> simp)
      hXind_meas hXind_indep hXind_mean_sum)

set_option maxHeartbeats 400000 in
-- Placeholder stub for a counting argument that will likely need heavier automation.
theorem chebyshev_active_count
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M_blocks : ℕ} (Y : Fin M_blocks → Ω → ℝ) (a : ℝ)
    (hY_indep : iIndepFun (m := fun _ => inferInstance) Y μ)
    (hY_meas : ∀ j, Measurable (Y j))
    (h_mass : ∀ j, (μ {ω | a ≤ |Y j ω|}).toReal ≥ 1 / 1024)
    (hEK : 1024 ≤ (M_blocks : ℝ) / 1024) :
    (μ {ω | (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card < 256}).toReal ≤ 1 / 16 := by
  let Xind : Fin M_blocks → Ω → ℝ := fun j ω => if a ≤ |Y j ω| then 1 else 0
  have hXind_meas_set : ∀ j, MeasurableSet {ω : Ω | a ≤ |Y j ω|} :=
    fun j => measurableSet_le measurable_const (continuous_abs.measurable.comp (hY_meas j))
  have hXind_meas : ∀ j, Measurable (Xind j) := fun j =>
    Measurable.ite (hXind_meas_set j) measurable_const measurable_const
  have hK_eq_sum : ∀ ω, ((Finset.univ.filter (fun j => a ≤ |Y j ω|)).card : ℝ) =
      ∑ j, Xind j ω := by
    intro ω; simp only [Xind]
    have : (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card =
        ∑ j ∈ Finset.univ, (if a ≤ |Y j ω| then 1 else 0 : ℕ) := by
      rw [Finset.sum_boole]; rfl
    push_cast [this]; norm_cast
  have hsubset : {ω | (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card < 256} ⊆
      {ω | ∑ j, Xind j ω < 256} := by
    intro ω hω; simp only [Set.mem_setOf_eq] at *; rw [← hK_eq_sum]; exact_mod_cast hω
  have hXind_mean : ∀ j, 1 / 1024 ≤ ∫ ω, Xind j ω ∂μ := by
    intro j
    trans (μ {ω | a ≤ |Y j ω|}).toReal
    · linarith [h_mass j]
    · have : (fun ω => Xind j ω) = {ω | a ≤ |Y j ω|}.indicator (fun _ => (1 : ℝ)) :=
        funext fun ω => by simp [Xind, Set.indicator, Set.mem_setOf_eq]
      rw [this, integral_indicator_const _ (hXind_meas_set j)]
      simp [Measure.real, smul_eq_mul]
  have hXind_indep : iIndepFun (m := fun _ => inferInstance) Xind μ := by
    change iIndepFun (fun j => (fun x => if a ≤ |x| then (1 : ℝ) else 0) ∘ Y j) μ
    exact hY_indep.comp
      (fun _ x => if a ≤ |x| then (1 : ℝ) else 0)
      (fun _ => Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        measurable_const measurable_const)
  exact le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset))
    (chebyshev_indicator_tail μ Xind
      (fun j ω => by simp only [Xind]; split_ifs <;> simp)
      hXind_meas hXind_indep hXind_mean hEK)

end QuantitativePR
