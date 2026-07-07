import QuantitativePR.Core.FiniteModel

/-!
# L² theory for linear combinations of independent random variables (sorry'd stubs)
-/

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace QuantitativePR

-- ============================================================
-- Section 0: concFn_add_indep_le (proven in _WIP, sorry'd here)
-- ============================================================

theorem concFn_add_indep_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (U R : Ω → ℝ) (r : ℝ)
    (hU : Measurable U) (hR : Measurable R)
    (h_indep : IndepFun U R μ) :
    concFn μ (fun ω => U ω + R ω) r ≤ concFn μ U r := by
  unfold concFn
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  have h_le_sup : ∀ s, smallBallMass μ U r s ≤ concFn μ U r := by
    intro s
    unfold concFn
    exact le_csSup ⟨1, by
      rintro _ ⟨s', rfl⟩
      unfold smallBallMass
      calc (μ {ω | |U ω - s'| ≤ r}).toReal
          ≤ (μ Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top μ _)
              (measure_mono (Set.subset_univ _))
        _ = 1 := by rw [measure_univ]; simp⟩ ⟨s, rfl⟩
  set μU := μ.map U
  set μR := μ.map R
  set S : Set (ℝ × ℝ) := {p | |p.1 + p.2 - t| ≤ r}
  have hS_meas : MeasurableSet S := by measurability
  have h_slice : ∀ v : ℝ, (fun u => (u, v)) ⁻¹' S = {u | |u - (t - v)| ≤ r} := by
    intro v; ext u; simp only [S, Set.mem_preimage, Set.mem_setOf_eq]
    show |u + v - t| ≤ r ↔ |u - (t - v)| ≤ r; ring_nf
  have hball_meas : ∀ s, MeasurableSet {u : ℝ | |u - s| ≤ r} := fun s => by measurability
  have h_eq : μ {ω | |U ω + R ω - t| ≤ r} = (μU.prod μR) S := by
    have h_prod : μ.map (fun ω => (U ω, R ω)) = μU.prod μR :=
      (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hR.aemeasurable).mp h_indep
    rw [← h_prod, Measure.map_apply (hU.prodMk hR) hS_meas]; rfl
  have h_fubini : (μU.prod μR) S = ∫⁻ v, μU {u | |u - (t - v)| ≤ r} ∂μR := by
    rw [Measure.prod_apply_symm hS_meas]; congr 1; ext v; rw [h_slice]
  have h_slice_eq : ∀ v, μU {u | |u - (t - v)| ≤ r} = μ {ω | |U ω - (t - v)| ≤ r} := by
    intro v; exact Measure.map_apply hU (hball_meas (t - v))
  have h_concFn_nn : 0 ≤ concFn μ U r :=
    le_trans (by exact ENNReal.toReal_nonneg : 0 ≤ smallBallMass μ U r 0) (h_le_sup 0)
  have h_slice_le : ∀ v, μ {ω | |U ω - (t - v)| ≤ r} ≤ ENNReal.ofReal (concFn μ U r) := by
    intro v
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) h_concFn_nn]
    exact h_le_sup (t - v)
  have hμR_prob : IsProbabilityMeasure μR := Measure.isProbabilityMeasure_map hR.aemeasurable
  unfold smallBallMass
  calc (μ {ω | |U ω + R ω - t| ≤ r}).toReal
      = ((μU.prod μR) S).toReal := by rw [h_eq]
    _ = (∫⁻ v, μU {u | |u - (t - v)| ≤ r} ∂μR).toReal := by rw [h_fubini]
    _ ≤ (∫⁻ v, ENNReal.ofReal (concFn μ U r) ∂μR).toReal := by
        apply ENNReal.toReal_mono
        · exact ne_of_lt (by
            rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
        · exact lintegral_mono fun v => by rw [h_slice_eq]; exact h_slice_le v
    _ = concFn μ U r := by
        rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal h_concFn_nn]

/-- finLinComb is measurable. -/
private lemma finLinComb_measurable {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (c : Fin n → ℝ) : @Measurable qd.Ω ℝ qd.mΩ _ (finLinComb qd c) := by
  letI := qd.mΩ
  exact Finset.measurable_sum _ fun i _ => (qd.measurable_ξ i).const_mul _

-- ============================================================
-- Section 2: Integrability helpers
-- ============================================================

/-- ξ_i^2 is integrable. -/
lemma xi_sq_integrable {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (i : Fin n) :
    letI := qd.mΩ; Integrable (fun ω => qd.ξ i ω ^ (2 : ℕ)) qd.μ := by
  letI := qd.mΩ
  by_contra h; have := integral_undef h; linarith [qd.second_moment i]

/-- ξ_i is integrable (derived from ξ_i^2 integrability). -/
lemma xi_integrable {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (i : Fin n) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure; Integrable (qd.ξ i) qd.μ := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  apply Integrable.mono' ((xi_sq_integrable qd i).add (integrable_const 1))
    (qd.measurable_ξ i).aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro ω
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs (qd.ξ i ω), sq_nonneg (|qd.ξ i ω| - 1)]

/-- ξ_i * ξ_j is integrable. -/
lemma xi_mul_integrable {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (i j : Fin n) :
    letI := qd.mΩ; Integrable (fun ω => qd.ξ i ω * qd.ξ j ω) qd.μ := by
  letI := qd.mΩ
  apply Integrable.mono' ((xi_sq_integrable qd i).add (xi_sq_integrable qd j))
    ((qd.measurable_ξ i).mul (qd.measurable_ξ j)).aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro ω
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs (qd.ξ i ω * qd.ξ j ω), sq_nonneg (qd.ξ i ω - qd.ξ j ω),
             sq_abs (qd.ξ i ω), sq_abs (qd.ξ j ω)]

/-- finLinComb squared is integrable. -/
lemma finLinComb_sq_integrable {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (c : Fin n → ℝ) :
    letI := qd.mΩ; Integrable (fun ω => (finLinComb qd c ω) ^ (2 : ℕ)) qd.μ := by
  letI := qd.mΩ
  unfold finLinComb
  have h_eq : ∀ ω, (∑ i : Fin n, c i * qd.ξ i ω) ^ (2 : ℕ) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * (qd.ξ i ω * qd.ξ j ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]; congr 1; ext i; congr 1; ext j; ring
  simp_rw [h_eq]
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  exact (xi_mul_integrable qd i j).const_mul _

-- ============================================================
-- Section 4: randL2Sq for finite linear combinations
-- ============================================================

private lemma cross_integral_eq_zero {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (i j : Fin n) (hij : i ≠ j) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure;
    ∫ ω, qd.ξ i ω * qd.ξ j ω ∂qd.μ = 0 := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  have h_indep : IndepFun (qd.ξ i) (qd.ξ j) qd.μ := qd.indep.indepFun hij
  rw [IndepFun.integral_fun_mul_eq_mul_integral h_indep
    (qd.measurable_ξ i).aestronglyMeasurable (qd.measurable_ξ j).aestronglyMeasurable]
  simp [qd.mean_zero i, qd.mean_zero j]

private lemma diag_integral_eq_one {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (i : Fin n) :
    letI := qd.mΩ;
    ∫ ω, qd.ξ i ω * qd.ξ i ω ∂qd.μ = 1 := by
  letI := qd.mΩ
  have : (fun ω => qd.ξ i ω * qd.ξ i ω) = (fun ω => qd.ξ i ω ^ (2 : ℕ)) := by
    ext ω; ring
  rw [this, qd.second_moment i]

/-- The second moment of a finite linear combination equals ∑ cᵢ². -/
theorem randL2Sq_finLinComb_eq
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (c : Fin n → ℝ) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure;
    randL2Sq qd.μ (finLinComb qd c) = ∑ i : Fin n, c i ^ (2 : ℕ) := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  unfold randL2Sq finLinComb
  -- |∑ cᵢξᵢ|² = (∑ cᵢξᵢ)²
  have h_abs_sq : ∀ ω, |∑ i, c i * qd.ξ i ω| ^ (2 : ℕ) = (∑ i, c i * qd.ξ i ω) ^ (2 : ℕ) := by
    intro ω; rw [sq_abs]
  simp_rw [h_abs_sq]
  -- Expand (∑ cᵢξᵢ)² = ∑ᵢ ∑ⱼ cᵢcⱼ(ξᵢξⱼ)
  have h_expand : ∀ ω, (∑ i, c i * qd.ξ i ω) ^ (2 : ℕ) =
      ∑ i, ∑ j, c i * c j * (qd.ξ i ω * qd.ξ j ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]; congr 1; ext i; congr 1; ext j; ring
  simp_rw [h_expand]
  -- Interchange integral and sums
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (xi_mul_integrable qd i j).const_mul _))]
  congr 1; ext i
  rw [integral_finset_sum _ (fun j _ => (xi_mul_integrable qd i j).const_mul _)]
  simp_rw [integral_const_mul]
  -- Now evaluate: cross terms vanish, diagonal = 1
  have : ∑ j : Fin n, c i * c j * ∫ ω, qd.ξ i ω * qd.ξ j ω ∂qd.μ = c i ^ (2 : ℕ) := by
    have h_terms : ∀ j : Fin n,
        c i * c j * ∫ ω, qd.ξ i ω * qd.ξ j ω ∂qd.μ =
        if i = j then c i ^ (2 : ℕ) else 0 := by
      intro j
      split
      · next hij => subst hij; rw [diag_integral_eq_one qd i]; ring
      · next hij => rw [cross_integral_eq_zero qd i j hij]; ring
    simp_rw [h_terms]
    rw [Finset.sum_ite_eq Finset.univ i]
    split
    · rfl
    · exact absurd (Finset.mem_univ i) (by assumption)
  exact this

-- Note: this is a thin wrapper around integral_mul_norm_le_Lp_mul_Lq at p=q=2.
-- The hand-rolled discriminant proof should eventually be replaced by that API.
/-- Cauchy-Schwarz for integrals of nonneg functions: (∫ fg)² ≤ (∫ f²)(∫ g²). -/
private lemma integral_mul_sq_le_sq_mul_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Ω → ℝ) (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => f ω ^ (2 : ℕ)) μ)
    (hg2 : Integrable (fun ω => g ω ^ (2 : ℕ)) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ (2 : ℕ) ≤
      (∫ ω, f ω ^ (2 : ℕ) ∂μ) * (∫ ω, g ω ^ (2 : ℕ) ∂μ) := by
  -- For all t : ℝ, 0 ≤ ∫ (f ω - t * g ω)²
  -- = ∫ f² - 2t ∫ fg + t² ∫ g²
  set Eg2 := ∫ ω, g ω ^ (2 : ℕ) ∂μ
  set Efg := ∫ ω, f ω * g ω ∂μ
  set Ef2 := ∫ ω, f ω ^ (2 : ℕ) ∂μ
  have h_disc : ∀ t : ℝ, 0 ≤ Ef2 - 2 * t * Efg + t ^ (2 : ℕ) * Eg2 := by
    intro t
    have h_nn : (0 : ℝ) ≤ ∫ ω, (f ω - t * g ω) ^ (2 : ℕ) ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have h_eq : (fun ω => (f ω - t * g ω) ^ (2 : ℕ)) =
        fun ω => f ω ^ (2 : ℕ) - 2 * t * (f ω * g ω) + t ^ (2 : ℕ) * g ω ^ (2 : ℕ) := by
      ext ω; ring
    rw [h_eq] at h_nn
    have h_int1 : Integrable (fun ω => f ω ^ (2 : ℕ) - (2 * t) * (f ω * g ω)) μ :=
      hf2.sub (hfg.const_mul _)
    have h_int2 : Integrable (fun ω => t ^ (2 : ℕ) * g ω ^ (2 : ℕ)) μ :=
      hg2.const_mul _
    have h_rw : (fun ω => f ω ^ (2 : ℕ) - 2 * t * (f ω * g ω) + t ^ (2 : ℕ) * g ω ^ (2 : ℕ)) =
        fun ω => (f ω ^ (2 : ℕ) - (2 * t) * (f ω * g ω)) + t ^ (2 : ℕ) * g ω ^ (2 : ℕ) := by
      ext ω; ring
    rw [h_rw, integral_add h_int1 h_int2] at h_nn
    have h_rw2 : (fun ω => f ω ^ (2 : ℕ) - (2 * t) * (f ω * g ω)) =
        fun ω => f ω ^ (2 : ℕ) - (2 * t) * (f ω * g ω) := rfl
    rw [integral_sub hf2 (hfg.const_mul _), integral_const_mul, integral_const_mul] at h_nn
    linarith
  -- Discriminant ≤ 0: Efg² ≤ Ef2 * Eg2
  -- From h_disc at t, we get: 0 ≤ Ef2 - 2t·Efg + t²·Eg2
  -- This is a quadratic in t with nonneg discriminant requirement:
  -- (2·Efg)² ≤ 4·Ef2·Eg2, i.e., Efg² ≤ Ef2·Eg2
  -- We prove this by choosing t = Efg and using h_disc(Efg):
  -- 0 ≤ Ef2 - 2·Efg² + Efg²·Eg2 = Ef2 - Efg²(2 - Eg2)
  -- That's not direct either. Let's use:
  -- 0 ≤ Ef2·Eg2 - Efg²  (multiply h_disc(Efg/Eg2) by Eg2 when Eg2 > 0)
  -- When Eg2 = 0: use h_disc(1) and h_disc(-1) to show Efg = 0
  -- Use the quadratic: for all t, 0 ≤ Eg2*t² - 2*Efg*t + Ef2
  -- Multiply h_disc by Eg2: 0 ≤ Ef2*Eg2 - 2*Efg*t*Eg2 + t²*Eg2²
  -- This is nonneg, so discriminant ≤ 0: (2*Efg)² - 4*Ef2*Eg2 ≤ 0
  -- Direct approach: use h_disc(0) and h_disc(1) and h_disc(-1) and arithmetic
  have hEf2_nn : 0 ≤ Ef2 := integral_nonneg fun ω => sq_nonneg _
  have hEg2_nn : 0 ≤ Eg2 := integral_nonneg fun ω => sq_nonneg _
  have hEfg_nn : 0 ≤ Efg := integral_nonneg fun ω => mul_nonneg (hf_nn ω) (hg_nn ω)
  -- From h_disc: for all t, Eg2*t² - 2*Efg*t + Ef2 ≥ 0
  -- Specializing: h_disc(Efg): 0 ≤ Ef2 - 2*Efg²  + Efg²*Eg2
  -- So Efg²(2 - Eg2) ≤ Ef2
  -- We want Efg² ≤ Ef2*Eg2
  -- Case Eg2 = 0: h_disc(1) gives Ef2 ≥ 2*Efg, and Efg ≥ 0, and rhs = 0
  --   so need Efg² ≤ 0, hence Efg = 0
  -- Case Eg2 > 0: h_disc(Efg/Eg2) and multiply by Eg2 gives result
  suffices h : Efg ^ (2 : ℕ) ≤ Ef2 * Eg2 by exact h
  by_cases hEg2 : Eg2 = 0
  · -- Eg2 = 0: from h_disc(t) with Eg2=0: Ef2 ≥ 2*t*Efg for all t
    -- This forces Efg = 0
    have h_simp : ∀ t, 0 ≤ Ef2 - 2 * t * Efg := by
      intro t; have := h_disc t; nlinarith [hEg2, sq_nonneg t]
    have : Efg = 0 := by
      by_contra hEfg_ne
      have hEfg_pos' : 0 < Efg := lt_of_le_of_ne hEfg_nn (Ne.symm hEfg_ne)
      have := h_simp ((Ef2 + 1) / (2 * Efg))
      have h2pos := mul_pos (show (0:ℝ) < 2 by norm_num) hEfg_pos'
      nlinarith [div_mul_cancel₀ (Ef2 + 1) (ne_of_gt h2pos)]
    simp [this, hEg2]
  · have hEg2_pos : 0 < Eg2 := lt_of_le_of_ne hEg2_nn (Ne.symm hEg2)
    have hEg2_ne : Eg2 ≠ 0 := ne_of_gt hEg2_pos
    have h_opt := h_disc (Efg / Eg2)
    -- Multiply h_opt by Eg2 and simplify: Efg² ≤ Ef2 * Eg2
    have := mul_nonneg h_opt (le_of_lt hEg2_pos)
    have h1 : (Ef2 - 2 * (Efg / Eg2) * Efg + (Efg / Eg2) ^ (2 : ℕ) * Eg2) * Eg2 =
        Ef2 * Eg2 - Efg ^ (2 : ℕ) := by field_simp; ring
    linarith [h1]

/-- Cauchy-Schwarz: ∫ fg ≤ √(∫ f²) · √(∫ g²) for nonneg f, g. -/
private lemma integral_mul_le_sqrt_mul_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Ω → ℝ) (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => f ω ^ (2 : ℕ)) μ)
    (hg2 : Integrable (fun ω => g ω ^ (2 : ℕ)) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤
      Real.sqrt (∫ ω, f ω ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ ω, g ω ^ (2 : ℕ) ∂μ) := by
  have hEfg_nn : 0 ≤ ∫ ω, f ω * g ω ∂μ :=
    integral_nonneg fun ω => mul_nonneg (hf_nn ω) (hg_nn ω)
  rw [← Real.sqrt_sq hEfg_nn, ← Real.sqrt_mul (integral_nonneg fun ω => sq_nonneg _)]
  exact Real.sqrt_le_sqrt (integral_mul_sq_le_sq_mul_sq f g hf_nn hg_nn hf2 hg2 hfg)

theorem finEps_le_two_mul_finModulusGap
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (a b : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ (2 : ℕ) = 1) (hb : ∑ i : Fin n, b i ^ (2 : ℕ) = 1) :
    finEps qd a b ≤ 2 * finModulusGap qd a b := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set X := finLinComb qd a
  set Y := finLinComb qd b
  -- finEps = ∫ |X² - Y²|
  unfold finEps randL1Norm
  -- finModulusGap = √(∫ (|X|-|Y|)²)
  unfold finModulusGap randL2Norm randL2Sq
  -- Step 1: |X²-Y²| = (|X|+|Y|)·||X|-|Y||
  have h_factor : ∀ ω, |X ω ^ (2 : ℕ) - Y ω ^ (2 : ℕ)| =
      (|X ω| + |Y ω|) * abs (|X ω| - |Y ω|) := by
    intro ω
    rw [show X ω ^ (2 : ℕ) - Y ω ^ (2 : ℕ) = (|X ω| + |Y ω|) * (|X ω| - |Y ω|) by
      rw [← sq_abs (X ω), ← sq_abs (Y ω)]; ring]
    rw [abs_mul, abs_of_nonneg (by positivity)]
  -- Rewrite the LHS integral
  have h_lhs : ∫ ω, |(fun ω => X ω ^ (2 : ℕ) - Y ω ^ (2 : ℕ)) ω| ∂qd.μ =
      ∫ ω, (|X ω| + |Y ω|) * abs (|X ω| - |Y ω|) ∂qd.μ := by
    congr 1; ext ω; exact h_factor ω
  simp only at h_lhs
  rw [h_lhs]
  -- Step 2: Apply Cauchy-Schwarz for nonneg functions
  set F := fun ω => |X ω| + |Y ω|
  set G := fun ω => abs (|X ω| - |Y ω|)
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω => by positivity
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω => abs_nonneg _
  -- Need measurability
  have hX_meas : Measurable X := finLinComb_measurable qd a
  have hY_meas : Measurable Y := finLinComb_measurable qd b
  -- Integrability of F²
  have hF2_int : Integrable (fun ω => F ω ^ (2 : ℕ)) qd.μ := by
    have : ∀ ω, F ω ^ (2 : ℕ) = (|X ω| + |Y ω|) ^ (2 : ℕ) := fun ω => rfl
    simp_rw [this]
    have : ∀ ω, (|X ω| + |Y ω|) ^ (2 : ℕ) ≤ 2 * (X ω ^ (2 : ℕ) + Y ω ^ (2 : ℕ)) := by
      intro ω; nlinarith [sq_abs (X ω), sq_abs (Y ω), sq_nonneg (|X ω| - |Y ω|)]
    exact (((finLinComb_sq_integrable qd a).add (finLinComb_sq_integrable qd b)).const_mul 2).mono'
      (by measurability)
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        rw [abs_of_nonneg (by positivity)]
        exact this ω)
  -- Integrability of G²
  have hG2_int : Integrable (fun ω => G ω ^ (2 : ℕ)) qd.μ := by
    have h_eq : ∀ ω, G ω ^ (2 : ℕ) = (|X ω| - |Y ω|) ^ (2 : ℕ) := by
      intro ω; rw [sq_abs]
    simp_rw [h_eq]
    have : ∀ ω, (|X ω| - |Y ω|) ^ (2 : ℕ) ≤ 2 * (X ω ^ (2 : ℕ) + Y ω ^ (2 : ℕ)) := by
      intro ω; nlinarith [sq_abs (X ω), sq_abs (Y ω), sq_nonneg (|X ω| + |Y ω|)]
    exact (((finLinComb_sq_integrable qd a).add (finLinComb_sq_integrable qd b)).const_mul 2).mono'
      (by measurability)
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        exact this ω)
  -- Integrability of F*G
  have hFG_int : Integrable (fun ω => F ω * G ω) qd.μ := by
    apply Integrable.mono' (hF2_int.add hG2_int)
      (by measurability)
    apply Filter.Eventually.of_forall; intro ω
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (mul_nonneg (hF_nn ω) (hG_nn ω))]
    nlinarith [sq_nonneg (F ω - G ω), sq_nonneg (F ω), sq_nonneg (G ω)]
  -- Apply Cauchy-Schwarz
  calc ∫ ω, F ω * G ω ∂qd.μ
      ≤ Real.sqrt (∫ ω, F ω ^ (2 : ℕ) ∂qd.μ) * Real.sqrt (∫ ω, G ω ^ (2 : ℕ) ∂qd.μ) :=
        integral_mul_le_sqrt_mul_sqrt F G hF_nn hG_nn hF2_int hG2_int hFG_int
    _ ≤ 2 * Real.sqrt (∫ ω, abs (|X ω| - |Y ω|) ^ (2 : ℕ) ∂qd.μ) := by
        -- Need: √(∫ F²) ≤ 2
        -- ∫ F² = ∫ (|X|+|Y|)² ≤ 2(∫ X² + ∫ Y²) = 2(1+1) = 4
        -- So √(∫ F²) ≤ √4 = 2
        have hXsq : ∫ ω, X ω ^ (2 : ℕ) ∂qd.μ = 1 := by
          have := randL2Sq_finLinComb_eq qd a
          unfold randL2Sq at this; simp_rw [sq_abs] at this; rw [this, ha]
        have hYsq : ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ = 1 := by
          have := randL2Sq_finLinComb_eq qd b
          unfold randL2Sq at this; simp_rw [sq_abs] at this; rw [this, hb]
        have hF2_bound : ∫ ω, F ω ^ (2 : ℕ) ∂qd.μ ≤ 4 := by
          have h_pw : ∀ ω, F ω ^ (2 : ℕ) ≤ 2 * (X ω ^ (2 : ℕ) + Y ω ^ (2 : ℕ)) := by
            intro ω; nlinarith [sq_abs (X ω), sq_abs (Y ω), sq_nonneg (|X ω| - |Y ω|)]
          calc ∫ ω, F ω ^ (2 : ℕ) ∂qd.μ
              ≤ ∫ ω, 2 * (X ω ^ (2 : ℕ) + Y ω ^ (2 : ℕ)) ∂qd.μ := by
                have hint := ((finLinComb_sq_integrable qd a).add
                  (finLinComb_sq_integrable qd b)).const_mul 2
                apply integral_mono hF2_int hint
                intro ω; exact h_pw ω
            _ = 2 * (∫ ω, X ω ^ (2 : ℕ) ∂qd.μ + ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ) := by
                rw [integral_const_mul, integral_add (finLinComb_sq_integrable qd a)
                  (finLinComb_sq_integrable qd b)]
            _ = 4 := by rw [hXsq, hYsq]; ring
        have hF_sqrt : Real.sqrt (∫ ω, F ω ^ (2 : ℕ) ∂qd.μ) ≤ 2 := by
          calc Real.sqrt (∫ ω, F ω ^ (2 : ℕ) ∂qd.μ)
              ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hF2_bound
            _ = 2 := by
                rw [show (4:ℝ) = 2^2 from by norm_num]
                exact Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
        have hG_sqrt_nn : 0 ≤ Real.sqrt (∫ ω, G ω ^ (2 : ℕ) ∂qd.μ) := Real.sqrt_nonneg _
        calc Real.sqrt (∫ ω, F ω ^ (2 : ℕ) ∂qd.μ) * Real.sqrt (∫ ω, G ω ^ (2 : ℕ) ∂qd.μ)
            ≤ 2 * Real.sqrt (∫ ω, G ω ^ (2 : ℕ) ∂qd.μ) :=
              mul_le_mul_of_nonneg_right hF_sqrt hG_sqrt_nn
          _ = 2 * Real.sqrt (∫ ω, abs (|X ω| - |Y ω|) ^ (2 : ℕ) ∂qd.μ) := rfl

-- Note: follows from variance_nonneg + variance_eq_sub in ~5 lines.
-- The discriminant proof here is self-contained but should be simplified.
/-- Jensen's inequality: (E[|f|])² ≤ E[f²] on a probability space. -/
theorem sq_integral_le_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ (2 : ℕ)) μ) :
    (∫ ω, |f ω| ∂μ) ^ (2 : ℕ) ≤ ∫ ω, f ω ^ (2 : ℕ) ∂μ := by
  set m := ∫ ω, |f ω| ∂μ
  -- Key: 0 ≤ ∫ (|f ω| - m)², expanding gives E[f²] - m² ≥ 0
  have habs_int : Integrable (fun ω => |f ω|) μ := hf.abs
  have hf2' : ∫ ω, f ω ^ (2 : ℕ) ∂μ = ∫ ω, |f ω| ^ (2 : ℕ) ∂μ := by
    congr 1; ext ω; rw [sq_abs]
  rw [hf2']
  have h_sq_int : Integrable (fun ω => |f ω| ^ (2 : ℕ)) μ := by
    have : (fun ω => |f ω| ^ (2 : ℕ)) = (fun ω => f ω ^ (2 : ℕ)) := by
      ext ω; rw [sq_abs]
    rw [this]; exact hf2
  have h_expand : ∀ ω : Ω, (|f ω| - m) ^ (2 : ℕ) =
      |f ω| ^ (2 : ℕ) - 2 * m * |f ω| + m ^ (2 : ℕ) := by
    intro ω; ring
  have h_nn : (0 : ℝ) ≤ ∫ ω, (|f ω| - m) ^ (2 : ℕ) ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  have h_int_expand : ∫ ω, (|f ω| - m) ^ (2 : ℕ) ∂μ =
      ∫ ω, |f ω| ^ (2 : ℕ) ∂μ - 2 * m * m + m ^ (2 : ℕ) := by
    have h_eq : (fun ω => (|f ω| - m) ^ (2 : ℕ)) =
        fun ω => |f ω| ^ (2 : ℕ) - 2 * m * |f ω| + m ^ (2 : ℕ) := by
      ext ω; ring
    rw [h_eq]
    have h1 : Integrable (fun ω => |f ω| ^ (2 : ℕ) - 2 * m * |f ω|) μ :=
      h_sq_int.sub (habs_int.const_mul _)
    rw [show (fun ω => |f ω| ^ (2 : ℕ) - 2 * m * |f ω| + m ^ (2 : ℕ)) =
        (fun ω => (|f ω| ^ (2 : ℕ) - 2 * m * |f ω|) + m ^ (2 : ℕ)) from by ext; ring]
    rw [integral_add h1 (integrable_const _)]
    rw [show (fun ω => |f ω| ^ (2 : ℕ) - 2 * m * |f ω|) =
        (fun ω => |f ω| ^ (2 : ℕ) - (2 * m) * |f ω|) from by ext; ring]
    rw [integral_sub h_sq_int (habs_int.const_mul _)]
    rw [integral_const_mul]
    simp [integral_const, measure_univ, Measure.real, m]
  have h_simp : ∫ ω, |f ω| ^ (2 : ℕ) ∂μ - 2 * m * m + m ^ (2 : ℕ) =
      ∫ ω, |f ω| ^ (2 : ℕ) ∂μ - m ^ (2 : ℕ) := by ring
  linarith [h_nn, h_int_expand, h_simp]

/-- For nonneg integrable f: (E[f])² ≤ E[f²]. -/
theorem sq_integral_le_integral_sq_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hf2 : Integrable (fun ω => f ω ^ (2 : ℕ)) μ) :
    (∫ ω, f ω ∂μ) ^ (2 : ℕ) ≤ ∫ ω, f ω ^ (2 : ℕ) ∂μ := by
  have h1 : ∫ ω, f ω ∂μ = ∫ ω, |f ω| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf_nn] with ω hω
    exact (abs_of_nonneg hω).symm
  rw [h1]
  exact sq_integral_le_integral_sq f hf hf2

-- ============================================================
-- Section 6: Independence of finLinComb over disjoint supports
-- ============================================================

/-- If S and T are disjoint, finLinComb over S-supported c and
    T-supported d are independent. -/
theorem indepFun_finLinComb_disjoint
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (S T : Finset (Fin n)) (c d : Fin n → ℝ)
    (hST : Disjoint S T)
    (hc : ∀ i, i ∉ S → c i = 0) (hd : ∀ i, i ∉ T → d i = 0) :
    letI := qd.mΩ; IndepFun (finLinComb qd c) (finLinComb qd d) qd.μ := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  -- finLinComb qd c = ∑ i ∈ S, c i * ξ i (since c i = 0 outside S)
  have hc_eq : finLinComb qd c = fun ω => ∑ i ∈ S, c i * qd.ξ i ω := by
    ext ω; simp only [finLinComb]
    symm; apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi; rw [hc i hi, zero_mul]
  have hd_eq : finLinComb qd d = fun ω => ∑ i ∈ T, d i * qd.ξ i ω := by
    ext ω; simp only [finLinComb]
    symm; apply Finset.sum_subset (Finset.subset_univ T)
    intro i _ hi; rw [hd i hi, zero_mul]
  rw [hc_eq, hd_eq]
  -- Get independence of tuples (ξ i)_{i ∈ S} and (ξ i)_{i ∈ T}
  have htuples := qd.indep.indepFun_finset S T hST (fun i => qd.measurable_ξ i)
  -- Compose with weighted summation maps
  let φ : (↥S → ℝ) → ℝ := fun v => ∑ i : S, c ↑i * v i
  let ψ : (↥T → ℝ) → ℝ := fun v => ∑ i : T, d ↑i * v i
  have hφ : Measurable φ := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)
  have hψ : Measurable ψ := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)
  have hcomp := htuples.comp hφ hψ
  -- Show the compositions equal our target functions
  convert hcomp using 1 <;> ext ω <;> simp only [φ, ψ, Function.comp] <;>
    exact (Finset.sum_attach _ _).symm

end QuantitativePR
