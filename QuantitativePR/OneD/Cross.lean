import QuantitativePR.Core.FiniteModel
import QuantitativePR.OneD.Transfer

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

private lemma smallBallMass_zero_eq {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (r : ℝ) :
    smallBallMass μ X r 0 =
      (μ {ω | |X ω| ≤ r}).toReal := by
  unfold smallBallMass
  simp only [sub_zero]

/-- The complement of {r < min |C| |D|} is contained
in {|C| ≤ r} ∪ {|D| ≤ r}. -/
private lemma compl_lt_min_abs_subset {Ω : Type*}
    (C D : Ω → ℝ) (r : ℝ) :
    {ω | r < min (|C ω|) (|D ω|)}ᶜ ⊆
    {ω | |C ω| ≤ r} ∪ {ω | |D ω| ≤ r} := by
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq,
    not_lt] at hω
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_contra h
  push_neg at h
  exact absurd (lt_min h.1 h.2) (not_lt.mpr hω)

theorem cross_anticoncentration_fin
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (s : ℝ) (c d : Fin n → ℝ)
    (hs_pos : 0 < s)
    (hsc : s ≤ ∑ i, c i ^ (2 : ℕ))
    (hsd : s ≤ ∑ i, d i ^ (2 : ℕ))
    (hmaxc : ∀ i, |c i| ≤ lambda0 A s)
    (hmaxd : ∀ i, |d i| ≤ lambda0 A s) :
    letI := qd.mΩ
    (1 : ℝ) / 4 ≤ (qd.μ {ω |
      r0 A s <
        min (|finLinComb qd c ω|)
          (|finLinComb qd d ω|)}).toReal := by
  letI := qd.mΩ
  haveI := qd.isProbabilityMeasure
  have hconc_c :=
    concentration_finitary qd hA hB s c hs_pos hsc hmaxc
  have hconc_d :=
    concentration_finitary qd hA hB s d hs_pos hsd hmaxd
  have hc0 := hconc_c 0
  have hd0 := hconc_d 0
  rw [smallBallMass_zero_eq] at hc0 hd0
  set Sc := {ω | |finLinComb qd c ω| ≤ r0 A s}
  set Sd := {ω | |finLinComb qd d ω| ≤ r0 A s}
  set Sgood := {ω | r0 A s <
    min (|finLinComb qd c ω|) (|finLinComb qd d ω|)}
  have hcompl : Sgoodᶜ ⊆ Sc ∪ Sd :=
    compl_lt_min_abs_subset
      (finLinComb qd c) (finLinComb qd d) (r0 A s)
  have hfin_c : qd.μ Sc ≠ ⊤ := measure_ne_top qd.μ Sc
  have hfin_d : qd.μ Sd ≠ ⊤ := measure_ne_top qd.μ Sd
  have hfin_sum : qd.μ Sc + qd.μ Sd ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin_c, hfin_d⟩
  have hcompl_le : qd.μ Sgoodᶜ ≤ qd.μ Sc + qd.μ Sd :=
    le_trans (measure_mono hcompl)
      (measure_union_le Sc Sd)
  have hcompl_toReal :
      (qd.μ Sgoodᶜ).toReal ≤
        (qd.μ Sc).toReal + (qd.μ Sd).toReal := by
    calc (qd.μ Sgoodᶜ).toReal
        ≤ (qd.μ Sc + qd.μ Sd).toReal :=
          ENNReal.toReal_le_toReal
            (measure_ne_top qd.μ _) hfin_sum
            |>.mpr hcompl_le
        _ = (qd.μ Sc).toReal + (qd.μ Sd).toReal :=
          ENNReal.toReal_add hfin_c hfin_d
  have hfin_good : qd.μ Sgood ≠ ⊤ :=
    measure_ne_top _ _
  have hfin_compl : qd.μ Sgoodᶜ ≠ ⊤ :=
    measure_ne_top _ _
  have hge : (1 : ENNReal) ≤
      qd.μ Sgood + qd.μ Sgoodᶜ := by
    calc (1 : ENNReal) = qd.μ Set.univ :=
          measure_univ.symm
      _ = qd.μ (Sgood ∪ Sgoodᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ qd.μ Sgood + qd.μ Sgoodᶜ :=
          measure_union_le _ _
  have hge_real :
      1 ≤ (qd.μ Sgood).toReal +
        (qd.μ Sgoodᶜ).toReal := by
    rw [← ENNReal.toReal_add hfin_good hfin_compl]
    exact ENNReal.toReal_le_toReal
        (by norm_num)
        (ENNReal.add_ne_top.mpr
          ⟨hfin_good, hfin_compl⟩)
      |>.mpr hge
  linarith

/-- `r₀(A,s)² = A⁴·s / 2³²`. -/
private lemma r0_sq (A s : ℝ) (hs : 0 ≤ s) :
    r0 A s ^ (2 : ℕ) =
      A ^ (4 : ℕ) * s / (2 : ℝ) ^ (32 : ℕ) := by
  unfold r0
  rw [div_pow, mul_pow, Real.sq_sqrt hs]
  ring

/-- `8 · s₀(A) = A⁴ / 2¹⁷`. -/
private lemma eight_s0_eq (A : ℝ) :
    8 * s0 A =
      A ^ (4 : ℕ) / (2 : ℝ) ^ (17 : ℕ) := by
  rw [s0_eq]; ring

private lemma eight_s0_pos (A : ℝ) (hA : 0 < A) :
    0 < 8 * s0 A := by
  rw [eight_s0_eq]; positivity

private lemma eight_s0_nonneg (A : ℝ) :
    0 ≤ 8 * s0 A := by
  rw [eight_s0_eq]; positivity

/-- `lambda0(A, 8·s₀(A))² = A²·(8·s₀(A)) / 2²²`. -/
private lemma lambda0_eight_s0_sq (A : ℝ) :
    lambda0 A (8 * s0 A) ^ (2 : ℕ) =
      A ^ (2 : ℕ) * (8 * s0 A) /
        (2 : ℝ) ^ (22 : ℕ) := by
  unfold lambda0
  rw [div_pow, mul_pow,
    Real.sq_sqrt (eight_s0_nonneg A)]
  ring

/-- `2·(r₀(A, 8·s₀(A))/4)² ≥ cCross(A)`. -/
private lemma cross_constant_bound (A : ℝ) :
    2 * (r0 A (8 * s0 A) / 4) ^ (2 : ℕ) ≥
      cCross A := by
  have h1 :
      2 * (r0 A (8 * s0 A) / 4) ^ (2 : ℕ) =
        r0 A (8 * s0 A) ^ (2 : ℕ) / 8 := by ring
  rw [h1,
    r0_sq A (8 * s0 A) (eight_s0_nonneg A),
    eight_s0_eq]
  unfold cCross
  have h2 :
      A ^ (4 : ℕ) *
        (A ^ (4 : ℕ) / (2 : ℝ) ^ (17 : ℕ)) /
        (2 : ℝ) ^ (32 : ℕ) / 8 =
      A ^ (8 : ℕ) / (2 : ℝ) ^ (52 : ℕ) := by ring
  rw [h2]
  have h3 :
      A ^ (8 : ℕ) / (2 : ℝ) ^ (52 : ℕ) -
        A ^ (8 : ℕ) / (2 : ℝ) ^ (57 : ℕ) =
      31 * A ^ (8 : ℕ) / (2 : ℝ) ^ (57 : ℕ) := by
    ring
  linarith [sq_nonneg (A ^ (4 : ℕ))]

/-- |c * d| ≥ min(|c|, |d|)² -/
private lemma abs_mul_ge_min_sq (c d : ℝ) :
    |c * d| ≥ min (|c|) (|d|) ^ (2 : ℕ) := by
  rw [abs_mul, sq]
  exact mul_le_mul (min_le_left _ _)
    (min_le_right _ _)
    (le_min (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)

/-- E[nonneg X] ≥ r * P(X ≥ r) for nonneg r.v. -/
private lemma integral_ge_mul_measure_ge
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f)
    (_hf_meas : AEStronglyMeasurable f μ)
    (r : ℝ) (_hr : 0 ≤ r) :
    r * (μ {ω | r ≤ f ω}).toReal ≤
      ∫ ω, f ω ∂μ := by
  have h := mul_meas_ge_le_integral_of_nonneg
    hf_nn hf r
  rwa [Measure.real] at h

/-- Shifted cross anticoncentration: for tail
coefficients c, d satisfying `∑c² ≥ 8·s₀`,
`∑d² ≥ 8·s₀`, and pointwise sq ≤ lambda0², the
minimum of shifted sums has good second moment. -/
private lemma cross_shifted_min_sq_lower
    {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n)
    (_hA : 0 < A) (_hB : B < 1)
    (c d : Fin n → ℝ)
    (hcVar : 8 * s0 A ≤ ∑ i, c i ^ (2 : ℕ))
    (hdVar : 8 * s0 A ≤ ∑ i, d i ^ (2 : ℕ))
    (_hcMax : ∀ i,
      c i ^ (2 : ℕ) ≤
        lambda0 A (8 * s0 A) ^ (2 : ℕ))
    (_hdMax : ∀ i,
      d i ^ (2 : ℕ) ≤
        lambda0 A (8 * s0 A) ^ (2 : ℕ))
    (u v : ℝ) :
    letI := qd.mΩ
    (r0 A (8 * s0 A) / 4) ^ (2 : ℕ) ≤
      ∫ ω, min (|∑ i, c i * qd.ξ i ω + u|)
              (|∑ i, d i * qd.ξ i ω + v|)
            ^ (2 : ℕ) ∂qd.μ := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set s := 8 * s0 A
  set r := r0 A s
  set C := fun ω => ∑ i, c i * qd.ξ i ω + u
  set D := fun ω => ∑ i, d i * qd.ξ i ω + v
  set f := fun ω => min (|C ω|) (|D ω|)
  have hs_pos : 0 < s := eight_s0_pos A _hA
  -- Derive |·| ≤ lambda0 from squared bounds
  have hcAbs : ∀ i, |c i| ≤ lambda0 A s := by
    intro i
    have h2 : 0 ≤ lambda0 A s := by
      unfold lambda0; positivity
    nlinarith [_hcMax i, sq_abs (c i),
      sq_nonneg (|c i| - lambda0 A s)]
  have hdAbs : ∀ i, |d i| ≤ lambda0 A s := by
    intro i
    have h2 : 0 ≤ lambda0 A s := by
      unfold lambda0; positivity
    nlinarith [_hdMax i, sq_abs (d i),
      sq_nonneg (|d i| - lambda0 A s)]
  have hCconc :=
    concentration_finitary qd _hA _hB s c
      hs_pos hcVar hcAbs
  have hDconc :=
    concentration_finitary qd _hA _hB s d
      hs_pos hdVar hdAbs
  have hCshift :
      smallBallMass qd.μ (finLinComb qd c) r (-u) ≤
        3 / 8 := hCconc (-u)
  have hDshift :
      smallBallMass qd.μ (finLinComb qd d) r (-v) ≤
        3 / 8 := hDconc (-v)
  simp only [smallBallMass, finLinComb,
    sub_neg_eq_add] at hCshift hDshift
  have hCm : Measurable
      (fun ω => ∑ i, c i * qd.ξ i ω) :=
    Finset.measurable_sum _ fun i _ =>
      (qd.measurable_ξ i).const_mul _
  have hDm : Measurable
      (fun ω => ∑ i, d i * qd.ξ i ω) :=
    Finset.measurable_sum _ fun i _ =>
      (qd.measurable_ξ i).const_mul _
  have hCmeas : Measurable C :=
    hCm.add measurable_const
  have hDmeas : Measurable D :=
    hDm.add measurable_const
  have hMC : MeasurableSet {ω | abs (C ω) ≤ r} :=
    measurableSet_le
      (continuous_abs.measurable.comp hCmeas)
      measurable_const
  have hMD : MeasurableSet {ω | abs (D ω) ≤ r} :=
    measurableSet_le
      (continuous_abs.measurable.comp hDmeas)
      measurable_const
  -- P(min(|C|, |D|) > r) ≥ 1/4 via union bound
  have hSub :
      {ω | abs (C ω) ≤ r}ᶜ ∩
        {ω | abs (D ω) ≤ r}ᶜ ⊆
      {ω | r < min (abs (C ω)) (abs (D ω))} := by
    intro ω ⟨h1, h2⟩
    simp only [Set.mem_compl_iff,
      Set.mem_setOf_eq, not_le] at h1 h2
    exact lt_min h1 h2
  have hGoodProb : (1 : ℝ) / 4 ≤
      (qd.μ {ω | r <
        min (abs (C ω)) (abs (D ω))}).toReal := by
    have hCompl : 1 / 4 ≤
        (qd.μ ({ω | abs (C ω) ≤ r}ᶜ ∩
          {ω | abs (D ω) ≤ r}ᶜ)).toReal := by
      rw [← Set.compl_union,
        measure_compl (hMC.union hMD)
          (measure_ne_top _ _)]
      rw [ENNReal.toReal_sub_of_le
          (measure_mono (Set.subset_univ _))
          (ne_of_lt (measure_lt_top _ _)),
        show (qd.μ Set.univ).toReal = 1 from by
          rw [measure_univ]
          exact ENNReal.toReal_one]
      have hU := measure_union_le (μ := qd.μ)
        {ω | abs (C ω) ≤ r} {ω | abs (D ω) ≤ r}
      have hUR :
          (qd.μ ({ω | abs (C ω) ≤ r} ∪
            {ω | abs (D ω) ≤ r})).toReal ≤
              3 / 4 := by
        calc (qd.μ ({ω | abs (C ω) ≤ r} ∪
              {ω | abs (D ω) ≤ r})).toReal
            ≤ (qd.μ {ω | abs (C ω) ≤ r} +
                qd.μ {ω | abs (D ω) ≤ r}
              ).toReal :=
              ENNReal.toReal_mono
                (ne_top_of_le_ne_top
                  (by simp [measure_ne_top])
                  le_rfl) hU
          _ = (qd.μ {ω | abs (C ω) ≤ r}).toReal +
              (qd.μ {ω | abs (D ω) ≤ r}
              ).toReal :=
              ENNReal.toReal_add
                (measure_ne_top _ _)
                (measure_ne_top _ _)
          _ ≤ 3 / 4 := by linarith
      linarith
    exact le_trans hCompl
      (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono hSub))
  have hSum_int :
      Integrable
        (fun ω => ∑ i, c i * qd.ξ i ω) qd.μ :=
    integrable_finset_sum _ fun i _ =>
      (xi_integrable qd i).const_mul _
  have hSumD_int :
      Integrable
        (fun ω => ∑ i, d i * qd.ξ i ω) qd.μ :=
    integrable_finset_sum _ fun i _ =>
      (xi_integrable qd i).const_mul _
  have hC_int : Integrable C qd.μ :=
    hSum_int.add (integrable_const u)
  have hD_int : Integrable D qd.μ :=
    hSumD_int.add (integrable_const v)
  have hf_meas : Measurable f :=
    (continuous_abs.measurable.comp hCmeas).min
      (continuous_abs.measurable.comp hDmeas)
  have hf_nn : ∀ ω, 0 ≤ f ω :=
    fun ω => le_min (abs_nonneg _) (abs_nonneg _)
  have hf_le_absC : ∀ ω, f ω ≤ |C ω| :=
    fun ω => min_le_left _ _
  have hf_int : Integrable f qd.μ :=
    hC_int.abs.mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs,
          abs_of_nonneg (hf_nn ω)]
        exact hf_le_absC ω)
  have hC_sq_int :
      Integrable
        (fun ω => C ω ^ (2 : ℕ)) qd.μ := by
    have h1 : Integrable
        (fun ω =>
          (∑ i : Fin n,
            c i * qd.ξ i ω) ^ (2 : ℕ))
        qd.μ := finLinComb_sq_integrable qd c
    have h2 : Integrable
        (fun ω =>
          2 * (∑ i : Fin n,
            c i * qd.ξ i ω) ^ (2 : ℕ) +
          2 * u ^ (2 : ℕ)) qd.μ :=
      (h1.const_mul 2).add (integrable_const _)
    exact h2.mono'
      (hCmeas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, C]
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg
          (∑ i : Fin n,
            c i * qd.ξ i ω - u)])
  have hf_sq_int :
      Integrable
        (fun ω => f ω ^ (2 : ℕ)) qd.μ := by
    apply hC_sq_int.mono'
      (hf_meas.pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall; intro ω
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (f ω))]
    have hfc := hf_le_absC ω
    have hfn := hf_nn ω
    nlinarith [sq_abs (C ω),
      sq_nonneg (|C ω| - f ω)]
  have hr_nn : 0 ≤ r := by
    change 0 ≤ r0 A s; unfold r0; positivity
  have hf_ge_r_prob : (1 : ℝ) / 4 ≤
      (qd.μ {ω | r ≤ f ω}).toReal := by
    apply le_trans hGoodProb
    apply ENNReal.toReal_mono
      (measure_ne_top _ _) (measure_mono _)
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact le_of_lt hω
  have hMarkov :
      r * (qd.μ {ω | r ≤ f ω}).toReal ≤
        ∫ ω, f ω ∂qd.μ :=
    integral_ge_mul_measure_ge f hf_int
      (Filter.Eventually.of_forall hf_nn)
      hf_meas.aestronglyMeasurable r hr_nn
  have hEf_lower : r / 4 ≤ ∫ ω, f ω ∂qd.μ := by
    have h1 :
        r * (1 / 4) ≤
          r * (qd.μ {ω | r ≤ f ω}).toReal :=
      mul_le_mul_of_nonneg_left
        hf_ge_r_prob hr_nn
    linarith
  -- Jensen: E[f²] ≥ (E[f])² ≥ (r/4)²
  have hJensen :
      (∫ ω, f ω ∂qd.μ) ^ (2 : ℕ) ≤
        ∫ ω, f ω ^ (2 : ℕ) ∂qd.μ :=
    sq_integral_le_integral_sq_of_nonneg f
      (Filter.Eventually.of_forall hf_nn)
      hf_int hf_sq_int
  calc (r / 4) ^ (2 : ℕ)
      ≤ (∫ ω, f ω ∂qd.μ) ^ (2 : ℕ) := by
        nlinarith [
          sq_nonneg (∫ ω, f ω ∂qd.μ - r / 4),
          sq_nonneg (r / 4)]
    _ ≤ ∫ ω, f ω ^ (2 : ℕ) ∂qd.μ := hJensen

/-- Integrability of
|(finLinComb a)² - (finLinComb b)²|. -/
private lemma integrable_abs_sq_diff_finLinComb
    {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ) :
    letI := qd.mΩ
    Integrable (fun ω =>
      |(finLinComb qd a ω) ^ (2 : ℕ) -
        (finLinComb qd b ω) ^ (2 : ℕ)|)
      qd.μ := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  exact (finLinComb_sq_integrable qd a |>.sub
    (finLinComb_sq_integrable qd b)).abs

/-- Head-tail factorization: finEps ≥ 2·r when for
all fixed shifts u, v, the cross anticoncentration
integral is ≥ r. -/
private lemma finEps_ge_two_cross_min_sq
    {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n)
    (H_fin : Finset (Fin n)) (a b : Fin n → ℝ)
    (c d : Fin n → ℝ)
    (hc_def : ∀ i, c i =
      if i ∈ H_fin then 0
      else (a i - b i) / Real.sqrt 2)
    (hd_def : ∀ i, d i =
      if i ∈ H_fin then 0
      else (a i + b i) / Real.sqrt 2)
    (_ : ∑ i, a i ^ (2 : ℕ) = 1)
    (_ : ∑ i, b i ^ (2 : ℕ) = 1)
    (_ : ∑ i, a i * b i = 0)
    (r : ℝ) (hr : 0 ≤ r)
    (hr_bound : ∀ u v : ℝ,
      r ≤ ∫ ω, min
            (|∑ i, c i * qd.ξ i ω + u|)
            (|∑ i, d i * qd.ξ i ω + v|)
          ^ (2 : ℕ) ∂qd.μ) :
    letI := qd.mΩ
    finEps qd a b ≥ 2 * r := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set cP := fun i => a i + b i with cP_def
  set cM := fun i => a i - b i with cM_def
  have hFactor : ∀ ω,
      (finLinComb qd a ω) ^ (2 : ℕ) -
        (finLinComb qd b ω) ^ (2 : ℕ) =
      finLinComb qd cP ω *
        finLinComb qd cM ω := by
    intro ω; simp only [finLinComb]
    have hcP :
        ∑ i, cP i * qd.ξ i ω =
          ∑ i, a i * qd.ξ i ω +
            ∑ i, b i * qd.ξ i ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        show cP i * _ = _; ring
    have hcM :
        ∑ i, cM i * qd.ξ i ω =
          ∑ i, a i * qd.ξ i ω -
            ∑ i, b i * qd.ξ i ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        show cM i * _ = _; ring
    rw [hcP, hcM]; ring
  have hSplit : ∀ (f : Fin n → ℝ) (ω : qd.Ω),
      (∑ i, f i * qd.ξ i ω) =
        ∑ i ∈ H_fin, f i * qd.ξ i ω +
          ∑ i ∈ H_finᶜ, f i * qd.ξ i ω := by
    intro f ω
    linarith [Finset.sum_compl_add_sum H_fin
      (fun i => f i * qd.ξ i ω)]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_pos_of_pos (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 :=
    ne_of_gt hsqrt2_pos
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  -- c, d vanish on H_fin, so full sum = tail sum
  have hc_sum : ∀ ω,
      ∑ i, c i * qd.ξ i ω =
        ∑ i ∈ H_finᶜ, c i * qd.ξ i ω := by
    intro ω
    have hsplit :=
      Finset.sum_compl_add_sum H_fin
        (fun i => c i * qd.ξ i ω)
    have hzero :
        ∑ i ∈ H_fin, c i * qd.ξ i ω = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hc_def i, if_pos hi, zero_mul]
    linarith
  have hd_sum : ∀ ω,
      ∑ i, d i * qd.ξ i ω =
        ∑ i ∈ H_finᶜ, d i * qd.ξ i ω := by
    intro ω
    have hsplit :=
      Finset.sum_compl_add_sum H_fin
        (fun i => d i * qd.ξ i ω)
    have hzero :
        ∑ i ∈ H_fin, d i * qd.ξ i ω = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hd_def i, if_pos hi, zero_mul]
    linarith
  -- On H_finᶜ: cM = √2·c, cP = √2·d
  have hTailCM : ∀ ω,
      ∑ i ∈ H_finᶜ, cM i * qd.ξ i ω =
        Real.sqrt 2 * ∑ i, c i * qd.ξ i ω := by
    intro ω
    rw [hc_sum ω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      have : c i =
          (a i - b i) / Real.sqrt 2 := by
        rw [hc_def i,
          if_neg (Finset.mem_compl.mp hi)]
      rw [this]; field_simp; ring
  have hTailCP : ∀ ω,
      ∑ i ∈ H_finᶜ, cP i * qd.ξ i ω =
        Real.sqrt 2 * ∑ i, d i * qd.ξ i ω := by
    intro ω
    rw [hd_sum ω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      have : d i =
          (a i + b i) / Real.sqrt 2 := by
        rw [hd_def i,
          if_neg (Finset.mem_compl.mp hi)]
      rw [this]; field_simp; ring
  have hpw : ∀ ω,
      |(finLinComb qd a ω) ^ (2 : ℕ) -
        (finLinComb qd b ω) ^ (2 : ℕ)| ≥
      2 * min
        (|∑ i, c i * qd.ξ i ω +
          (∑ i ∈ H_fin,
            cM i * qd.ξ i ω) /
            Real.sqrt 2|)
        (|∑ i, d i * qd.ξ i ω +
          (∑ i ∈ H_fin,
            cP i * qd.ξ i ω) /
            Real.sqrt 2|)
        ^ (2 : ℕ) := by
    intro ω
    set headM :=
      ∑ i ∈ H_fin, cM i * qd.ξ i ω
      with headM_def
    set headP :=
      ∑ i ∈ H_fin, cP i * qd.ξ i ω
      with headP_def
    set Cv := ∑ i, c i * qd.ξ i ω
    set Dv := ∑ i, d i * qd.ξ i ω
    have hcP_eq :
        finLinComb qd cP ω =
          headP + Real.sqrt 2 * Dv := by
      simp only [finLinComb]
      rw [hSplit cP ω, hTailCP ω]
    have hcM_eq :
        finLinComb qd cM ω =
          headM + Real.sqrt 2 * Cv := by
      simp only [finLinComb]
      rw [hSplit cM ω, hTailCM ω]
    -- Factor via √2·√2 = 2
    have hProd2 :
        (headP + Real.sqrt 2 * Dv) *
          (headM + Real.sqrt 2 * Cv) =
        2 * (Dv + headP / Real.sqrt 2) *
          (Cv + headM / Real.sqrt 2) := by
      have :
          (headP + Real.sqrt 2 * Dv) *
            (headM + Real.sqrt 2 * Cv) =
          (Real.sqrt 2 * Real.sqrt 2) *
            (Dv + headP / Real.sqrt 2) *
            (Cv + headM / Real.sqrt 2) := by
        field_simp; ring
      rw [this, hsq2]
    rw [hFactor, hcP_eq, hcM_eq, hProd2]
    rw [show (2 : ℝ) *
        (Dv + headP / Real.sqrt 2) *
        (Cv + headM / Real.sqrt 2) =
      2 * ((Dv + headP / Real.sqrt 2) *
        (Cv + headM / Real.sqrt 2))
      from by ring]
    rw [abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hmin := abs_mul_ge_min_sq
      (Dv + headP / Real.sqrt 2)
      (Cv + headM / Real.sqrt 2)
    rw [min_comm
      (|Cv + headM / Real.sqrt 2|)
      (|Dv + headP / Real.sqrt 2|)]
    linarith
  set g : qd.Ω → ℝ := fun ω =>
    min (|∑ i, c i * qd.ξ i ω +
        (∑ i ∈ H_fin,
          cM i * qd.ξ i ω) /
          Real.sqrt 2|)
      (|∑ i, d i * qd.ξ i ω +
        (∑ i ∈ H_fin,
          cP i * qd.ξ i ω) /
          Real.sqrt 2|)
      ^ (2 : ℕ) with g_def
  have hB2 : r ≤ ∫ ω, g ω ∂qd.μ := by
    set T₁ : qd.Ω → ℝ :=
      fun ω => ∑ i, c i * qd.ξ i ω
    set T₂ : qd.Ω → ℝ :=
      fun ω => ∑ i, d i * qd.ξ i ω
    set H₁ : qd.Ω → ℝ := fun ω =>
      (∑ i ∈ H_fin,
        cM i * qd.ξ i ω) / Real.sqrt 2
    set H₂ : qd.Ω → ℝ := fun ω =>
      (∑ i ∈ H_fin,
        cP i * qd.ξ i ω) / Real.sqrt 2
    set T : qd.Ω → ℝ × ℝ :=
      fun ω => (T₁ ω, T₂ ω)
    set Hf : qd.Ω → ℝ × ℝ :=
      fun ω => (H₁ ω, H₂ ω)
    have hT₁_meas : Measurable T₁ :=
      Finset.measurable_sum _ fun i _ =>
        (qd.measurable_ξ i).const_mul _
    have hT₂_meas : Measurable T₂ :=
      Finset.measurable_sum _ fun i _ =>
        (qd.measurable_ξ i).const_mul _
    have hH₁_meas : Measurable H₁ :=
      (Finset.measurable_sum _ fun i _ =>
        (qd.measurable_ξ i).const_mul _
      ).div_const _
    have hH₂_meas : Measurable H₂ :=
      (Finset.measurable_sum _ fun i _ =>
        (qd.measurable_ξ i).const_mul _
      ).div_const _
    have hT_meas : Measurable T :=
      Measurable.prodMk hT₁_meas hT₂_meas
    have hHf_meas : Measurable Hf :=
      Measurable.prodMk hH₁_meas hH₂_meas
    have hg_eq : ∀ ω,
        g ω = (min (|T₁ ω + H₁ ω|)
          (|T₂ ω + H₂ ω|)) ^ (2 : ℕ) :=
      fun ω => rfl
    open ProbabilityTheory in
    have hTHf_indep : IndepFun T Hf qd.μ := by
      set M := fun (i : Fin n) =>
        MeasurableSpace.comap (qd.ξ i)
          (inferInstance : MeasurableSpace ℝ)
      have hM_le : ∀ i, M i ≤ qd.mΩ :=
        fun i => (qd.measurable_ξ i).comap_le
      have hT₁_eq : T₁ =
          fun ω => ∑ i ∈ H_finᶜ,
            c i * qd.ξ i ω := by
        ext ω; exact hc_sum ω
      have hT₂_eq : T₂ =
          fun ω => ∑ i ∈ H_finᶜ,
            d i * qd.ξ i ω := by
        ext ω; exact hd_sum ω
      have h_pair :=
        indep_iSup_of_disjoint hM_le
          qd.indep.iIndep
          (disjoint_compl_right :
            Disjoint (H_fin : Set _)
              (H_finᶜ : Set _))
      have h_pair' := h_pair.symm
      have hT_le :
          MeasurableSpace.comap T
            inferInstance ≤
            ⨆ i ∈ ((↑H_fin :
              Set (Fin n)))ᶜ, M i := by
        rw [← measurable_iff_comap_le]
        exact Measurable.prodMk
          (by rw [hT₁_eq]
              exact Finset.measurable_sum _
                fun i hi =>
                (measurable_iff_comap_le.mpr
                  (le_iSup₂
                    (f := fun (j : Fin n)
                      (_ : j ∈ ((↑H_fin :
                        Set _))ᶜ) => M j) i
                    (by rwa [
                          Set.mem_compl_iff,
                          Finset.mem_coe,
                          ← Finset.mem_compl] :
                      i ∈ ((↑H_fin :
                        Set _))ᶜ))
                ).const_mul _)
          (by rw [hT₂_eq]
              exact Finset.measurable_sum _
                fun i hi =>
                (measurable_iff_comap_le.mpr
                  (le_iSup₂
                    (f := fun (j : Fin n)
                      (_ : j ∈ ((↑H_fin :
                        Set _))ᶜ) => M j) i
                    (by rwa [
                          Set.mem_compl_iff,
                          Finset.mem_coe,
                          ← Finset.mem_compl] :
                      i ∈ ((↑H_fin :
                        Set _))ᶜ))
                ).const_mul _)
      have hHf_le :
          MeasurableSpace.comap Hf
            inferInstance ≤
            ⨆ i ∈ (H_fin :
              Set (Fin n)), M i := by
        rw [← measurable_iff_comap_le]
        exact Measurable.prodMk
          ((Finset.measurable_sum _
            fun i hi =>
            (measurable_iff_comap_le.mpr
              (le_iSup₂
                (f := fun (j : Fin n)
                  (_ : j ∈
                    (H_fin : Set _)) =>
                  M j) i
                (Finset.mem_coe.mpr hi))
            ).const_mul _).div_const _)
          ((Finset.measurable_sum _
            fun i hi =>
            (measurable_iff_comap_le.mpr
              (le_iSup₂
                (f := fun (j : Fin n)
                  (_ : j ∈
                    (H_fin : Set _)) =>
                  M j) i
                (Finset.mem_coe.mpr hi))
            ).const_mul _).div_const _)
      exact indep_of_indep_of_le_left
        (indep_of_indep_of_le_right
          h_pair' hHf_le)
        hT_le
    open ProbabilityTheory in
    have h_prod_meas :
        Measure.map (fun ω => (T ω, Hf ω))
          qd.μ =
        (Measure.map T qd.μ).prod
          (Measure.map Hf qd.μ) :=
      (indepFun_iff_map_prod_eq_prod_map_map
        hT_meas.aemeasurable
        hHf_meas.aemeasurable).mp hTHf_indep
    set φ : ℝ × ℝ → ℝ × ℝ → ℝ := fun t h =>
      (min (|t.1 + h.1|)
        (|t.2 + h.2|)) ^ (2 : ℕ)
    have hg_phi : ∀ ω,
        g ω = φ (T ω) (Hf ω) :=
      fun ω => hg_eq ω
    have hφ_uncurried_meas :
        Measurable
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            φ p.1 p.2) :=
      (Measurable.min
        (continuous_abs.measurable.comp
          ((measurable_fst.comp
            measurable_fst).add
            (measurable_fst.comp
              measurable_snd)))
        (continuous_abs.measurable.comp
          ((measurable_snd.comp
            measurable_fst).add
            (measurable_snd.comp
              measurable_snd)))).pow
        measurable_const
    set μT := Measure.map T qd.μ
    set μH := Measure.map Hf qd.μ
    have hμH_prob : IsProbabilityMeasure μH :=
      Measure.isProbabilityMeasure_map
        hHf_meas.aemeasurable
    have hμT_prob : IsProbabilityMeasure μT :=
      Measure.isProbabilityMeasure_map
        hT_meas.aemeasurable
    have h_inner : ∀ h : ℝ × ℝ,
        r ≤ ∫ t : ℝ × ℝ, φ t h ∂μT := by
      intro ⟨u₀, v₀⟩
      change r ≤ ∫ t : ℝ × ℝ,
        (min (|t.1 + u₀|)
          (|t.2 + v₀|)) ^ (2 : ℕ) ∂μT
      have hφ_meas : Measurable
          (fun t : ℝ × ℝ =>
            (min (|t.1 + u₀|)
              (|t.2 + v₀|)) ^ (2 : ℕ)) :=
        (Measurable.min
          (continuous_abs.measurable.comp
            (measurable_fst.add_const u₀))
          (continuous_abs.measurable.comp
            (measurable_snd.add_const v₀))
        ).pow measurable_const
      rw [show μT = qd.μ.map T from rfl,
          integral_map
            hT_meas.aemeasurable
            hφ_meas.aestronglyMeasurable]
      exact hr_bound u₀ v₀
    have hφ_int :
        Integrable
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            φ p.1 p.2) (μT.prod μH) := by
      have hT1_sq :
          Integrable
            (fun ω => (T₁ ω) ^ (2:ℕ)) qd.μ :=
        finLinComb_sq_integrable qd c
      have hT2_sq :
          Integrable
            (fun ω => (T₂ ω) ^ (2:ℕ)) qd.μ :=
        finLinComb_sq_integrable qd d
      set eM : Fin n → ℝ := fun i =>
        if i ∈ H_fin
        then cM i / Real.sqrt 2 else 0
      set eP : Fin n → ℝ := fun i =>
        if i ∈ H_fin
        then cP i / Real.sqrt 2 else 0
      have hH1_eq : ∀ ω,
          H₁ ω = finLinComb qd eM ω := by
        intro ω
        simp only [H₁, finLinComb, eM]
        conv_lhs =>
          rw [show
            (∑ i ∈ H_fin,
              cM i * qd.ξ i ω) /
                Real.sqrt 2 =
            ∑ i ∈ H_fin,
              cM i / Real.sqrt 2 *
                qd.ξ i ω from by
              rw [Finset.sum_div]
              congr 1; ext i; ring]
        rw [← Finset.sum_filter_add_sum_filter_not
          Finset.univ (· ∈ H_fin)]
        simp only [
          Finset.filter_mem_eq_inter,
          Finset.univ_inter, ite_mul,
          zero_mul, Finset.sum_ite_mem,
          Finset.inter_self, left_eq_add]
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_inter,
          Finset.mem_filter,
          Finset.mem_univ, true_and,
          not_and_self] at hi
      have hH2_eq : ∀ ω,
          H₂ ω = finLinComb qd eP ω := by
        intro ω
        simp only [H₂, finLinComb, eP]
        conv_lhs =>
          rw [show
            (∑ i ∈ H_fin,
              cP i * qd.ξ i ω) /
                Real.sqrt 2 =
            ∑ i ∈ H_fin,
              cP i / Real.sqrt 2 *
                qd.ξ i ω from by
              rw [Finset.sum_div]
              congr 1; ext i; ring]
        rw [← Finset.sum_filter_add_sum_filter_not
          Finset.univ (· ∈ H_fin)]
        simp only [
          Finset.filter_univ_mem,
          ite_mul, zero_mul,
          Finset.sum_ite_mem,
          Finset.inter_self, left_eq_add]
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_inter,
          Finset.mem_filter,
          Finset.mem_univ, true_and,
          not_and_self] at hi
      have hH1_sq :
          Integrable
            (fun ω => (H₁ ω) ^ (2:ℕ))
            qd.μ := by
        simp_rw [hH1_eq]
        exact finLinComb_sq_integrable qd eM
      have hH2_sq :
          Integrable
            (fun ω => (H₂ ω) ^ (2:ℕ))
            qd.μ := by
        simp_rw [hH2_eq]
        exact finLinComb_sq_integrable qd eP
      have hG_int : Integrable (fun ω =>
          2 * (T₁ ω)^(2:ℕ) +
            2 * (H₁ ω)^(2:ℕ) +
          (2 * (T₂ ω)^(2:ℕ) +
            2 * (H₂ ω)^(2:ℕ))) qd.μ :=
        ((hT1_sq.const_mul 2).add
          (hH1_sq.const_mul 2)).add
          ((hT2_sq.const_mul 2).add
            (hH2_sq.const_mul 2))
      have hg_int : Integrable g qd.μ :=
        hG_int.mono' (by
          change AEStronglyMeasurable g qd.μ
          exact (hφ_uncurried_meas.comp
            (hT_meas.prodMk hHf_meas)
          ).aestronglyMeasurable)
          (Filter.Eventually.of_forall
            fun ω => by
            simp only [Real.norm_eq_abs,
              abs_of_nonneg
                (by positivity : 0 ≤ g ω)]
            have h1 :
                min (|T₁ ω + H₁ ω|)
                  (|T₂ ω + H₂ ω|) ≤
                  |T₁ ω + H₁ ω| :=
              min_le_left _ _
            have hmin_sq :
                min (|T₁ ω + H₁ ω|)
                  (|T₂ ω + H₂ ω|)
                  ^ (2:ℕ) ≤
                (T₁ ω + H₁ ω) ^ (2:ℕ) := by
              have hmin_nn :=
                le_min
                  (abs_nonneg (T₁ ω + H₁ ω))
                  (abs_nonneg (T₂ ω + H₂ ω))
              nlinarith [
                sq_abs (T₁ ω + H₁ ω),
                sq_nonneg (|T₁ ω + H₁ ω| -
                  min (|T₁ ω + H₁ ω|)
                    (|T₂ ω + H₂ ω|))]
            nlinarith [
              sq_nonneg (T₁ ω - H₁ ω),
              sq_nonneg (T₂ ω),
              sq_nonneg (H₂ ω)])
      rwa [show μT.prod μH =
          (qd.μ.map
            (fun ω => (T ω, Hf ω))) from
            h_prod_meas.symm,
        integrable_map_measure
          hφ_uncurried_meas.aestronglyMeasurable
          (hT_meas.prodMk hHf_meas).aemeasurable]
    have hg_eq_prod :
        ∫ ω, g ω ∂qd.μ =
          ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
            φ p.1 p.2 ∂μT.prod μH := by
      have hcomp : ∀ ω,
          g ω =
            (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              φ p.1 p.2) ((T ω, Hf ω)) :=
        fun ω => hg_phi ω
      simp_rw [hcomp]
      rw [← h_prod_meas,
        ← integral_map
          (hT_meas.prodMk hHf_meas).aemeasurable
          hφ_uncurried_meas.aestronglyMeasurable]
    rw [hg_eq_prod]
    set F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun p => φ p.1 p.2
    have hF_int := hφ_int
    rw [show
        (∫ p, φ p.1 p.2 ∂μT.prod μH) =
          ∫ p, F p ∂μT.prod μH from rfl,
      ← integral_prod_swap F
        (μ := μT) (ν := μH)]
    have hFs := hF_int.swap
    have hFubini :
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
          F p.swap ∂μH.prod μT =
        ∫ h, (∫ t, φ t h ∂μT) ∂μH :=
      integral_prod _ hFs
    rw [hFubini]
    calc r = ∫ _ : ℝ × ℝ, r ∂μH := by
            rw [integral_const]
            simp [Measure.real,
              hμH_prob.measure_univ]
      _ ≤ ∫ h, (∫ t, φ t h ∂μT) ∂μH := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall
              (fun _ => hr)
          · exact hFs.integral_prod_left
          · exact Filter.Eventually.of_forall
              (fun h => h_inner h)
  have hpw_g : ∀ ω,
      2 * g ω ≤
        |(finLinComb qd a ω) ^ (2 : ℕ) -
          (finLinComb qd b ω) ^ (2 : ℕ)| :=
    fun ω => le_of_le_of_eq (hpw ω).le rfl
  change finEps qd a b ≥ 2 * r
  unfold finEps randL1Norm
  calc 2 * r
      ≤ 2 * ∫ ω, g ω ∂qd.μ := by linarith
    _ = ∫ ω, 2 * g ω ∂qd.μ :=
        (integral_const_mul 2 g).symm
    _ ≤ ∫ ω,
          |(finLinComb qd a ω) ^ (2 : ℕ) -
            (finLinComb qd b ω) ^ (2 : ℕ)|
        ∂qd.μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall
            fun ω => by positivity
        · exact
            integrable_abs_sq_diff_finLinComb
              qd a b
        · exact Filter.Eventually.of_forall
            fun ω => hpw_g ω

/-- Helper for the cMax/dMax proofs in
`eps_ge_two_r0_sq_div_eight`: given the tail
coefficient bound, a rotated coefficient
`(a i ± b i) / √2` satisfies the lambda0 bound
when `i ∉ H`. -/
private lemma rotated_coeff_sq_le_lambda0_aux
    {A : ℝ} (a_i b_i : ℝ)
    (ha_le : |a_i| ≤ lambda A)
    (hb_le : |b_i| ≤ lambda A)
    (hlambda_bound :
      2 * lambda A ^ (2 : ℕ) ≤
        lambda0 A (8 * s0 A) ^ (2 : ℕ))
    (sum_term diff_term : ℝ)
    (hsum : sum_term = a_i + b_i)
    (hdiff : diff_term = a_i - b_i) :
    diff_term ^ (2 : ℕ) / 2 ≤
      lambda0 A (8 * s0 A) ^ (2 : ℕ) ∧
    sum_term ^ (2 : ℕ) / 2 ≤
      lambda0 A (8 * s0 A) ^ (2 : ℕ) := by
  have h1 : (a_i) ^ (2 : ℕ) ≤
      lambda A ^ (2 : ℕ) := by
    exact_mod_cast sq_le_sq'
      (neg_le_of_abs_le ha_le)
      (abs_le.mp ha_le).2
  have h2 : (b_i) ^ (2 : ℕ) ≤
      lambda A ^ (2 : ℕ) := by
    exact_mod_cast sq_le_sq'
      (neg_le_of_abs_le hb_le)
      (abs_le.mp hb_le).2
  subst hsum; subst hdiff
  constructor <;> nlinarith [
    sq_nonneg (a_i + b_i),
    sq_nonneg (a_i - b_i)]

/-- The core measure-theoretic step: using cross
anticoncentration and head-tail conditioning to
bound `finEps` from below. -/
private lemma eps_ge_two_r0_sq_div_eight
    {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (H : Finset (Fin n)) (a b : Fin n → ℝ)
    (hMinus : 16 * s0 A ≤
      ∑ i, (tailCoeff H a i -
        tailCoeff H b i) ^ (2 : ℕ))
    (hPlus : 16 * s0 A ≤
      ∑ i, (tailCoeff H a i +
        tailCoeff H b i) ^ (2 : ℕ))
    (hMax : ∀ i,
      max (|tailCoeff H a i|)
        (|tailCoeff H b i|) ≤ lambda A)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) :
    finEps qd a b ≥
      2 * (r0 A (8 * s0 A) / 4) ^ (2 : ℕ) := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set cFin : Fin n → ℝ := fun i =>
    if i ∈ H then 0
    else (a i - b i) / Real.sqrt 2
  set dFin : Fin n → ℝ := fun i =>
    if i ∈ H then 0
    else (a i + b i) / Real.sqrt 2
  have hcFin_eq : ∀ i,
      cFin i = (tailCoeff H a i -
        tailCoeff H b i) / Real.sqrt 2 := by
    intro i; simp only [cFin, tailCoeff]
    by_cases hi : i ∈ H
    · rw [if_pos hi, if_pos hi, if_pos hi,
        sub_self, zero_div]
    · rw [if_neg hi, if_neg hi, if_neg hi]
  have hdFin_eq : ∀ i,
      dFin i = (tailCoeff H a i +
        tailCoeff H b i) / Real.sqrt 2 := by
    intro i; simp only [dFin, tailCoeff]
    by_cases hi : i ∈ H
    · rw [if_pos hi, if_pos hi, if_pos hi,
        zero_add, zero_div]
    · rw [if_neg hi, if_neg hi, if_neg hi]
  have hsqrt2_sq :
      Real.sqrt 2 ^ (2 : ℕ) = 2 := by
    rw [sq, Real.mul_self_sqrt (by norm_num)]
  have hcVar :
      8 * s0 A ≤ ∑ i, cFin i ^ (2 : ℕ) := by
    have : ∑ i, cFin i ^ (2 : ℕ) =
        (∑ i, (tailCoeff H a i -
          tailCoeff H b i) ^ (2 : ℕ)) / 2 := by
      simp_rw [hcFin_eq, div_pow, hsqrt2_sq]
      rw [Finset.sum_div]
    rw [this]; linarith
  have hdVar :
      8 * s0 A ≤ ∑ i, dFin i ^ (2 : ℕ) := by
    have : ∑ i, dFin i ^ (2 : ℕ) =
        (∑ i, (tailCoeff H a i +
          tailCoeff H b i) ^ (2 : ℕ)) / 2 := by
      simp_rw [hdFin_eq, div_pow, hsqrt2_sq]
      rw [Finset.sum_div]
    rw [this]; linarith
  have hlambda_bound :
      2 * lambda A ^ (2 : ℕ) ≤
        lambda0 A (8 * s0 A) ^ (2 : ℕ) := by
    rw [lambda0_eight_s0_sq]
    unfold lambda s0 theta; ring_nf
    nlinarith [sq_nonneg A]
  have hcMax : ∀ i,
      cFin i ^ (2 : ℕ) ≤
        lambda0 A (8 * s0 A) ^ (2 : ℕ) := by
    intro i
    by_cases hi : i ∈ H
    · simp only [
        show cFin i = 0 from if_pos hi,
        ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · have hMax_i := hMax i
      rw [show tailCoeff H a i = a i from
          if_neg hi,
        show tailCoeff H b i = b i from
          if_neg hi] at hMax_i
      change (if i ∈ H then 0
        else (a i - b i) / Real.sqrt 2)
          ^ (2 : ℕ) ≤ _
      rw [if_neg hi, div_pow,
        Real.sq_sqrt
          (by positivity : (0 : ℝ) ≤ 2)]
      exact (rotated_coeff_sq_le_lambda0_aux
        (a i) (b i)
        (max_le_iff.mp hMax_i).1
        (max_le_iff.mp hMax_i).2
        hlambda_bound _ _ rfl rfl).1
  have hdMax : ∀ i,
      dFin i ^ (2 : ℕ) ≤
        lambda0 A (8 * s0 A) ^ (2 : ℕ) := by
    intro i
    by_cases hi : i ∈ H
    · simp only [
        show dFin i = 0 from if_pos hi,
        ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · have hMax_i := hMax i
      rw [show tailCoeff H a i = a i from
          if_neg hi,
        show tailCoeff H b i = b i from
          if_neg hi] at hMax_i
      change (if i ∈ H then 0
        else (a i + b i) / Real.sqrt 2)
          ^ (2 : ℕ) ≤ _
      rw [if_neg hi, div_pow,
        Real.sq_sqrt
          (by positivity : (0 : ℝ) ≤ 2)]
      exact (rotated_coeff_sq_le_lambda0_aux
        (a i) (b i)
        (max_le_iff.mp hMax_i).1
        (max_le_iff.mp hMax_i).2
        hlambda_bound _ _ rfl rfl).2
  exact finEps_ge_two_cross_min_sq qd H a b
    cFin dFin (fun i => rfl) (fun i => rfl)
    haNorm hbNorm hab _ (sq_nonneg _)
    (fun u v =>
      cross_shifted_min_sq_lower qd hA hB
        cFin dFin hcVar hdVar hcMax hdMax u v)

theorem diffuse_cross_branch_fin
    {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (H : Finset (Fin n)) (a b : Fin n → ℝ)
    (hMinus : 16 * s0 A ≤
      ∑ i, (tailCoeff H a i -
        tailCoeff H b i) ^ (2 : ℕ))
    (hPlus : 16 * s0 A ≤
      ∑ i, (tailCoeff H a i +
        tailCoeff H b i) ^ (2 : ℕ))
    (hMax : ∀ i,
      max (|tailCoeff H a i|)
        (|tailCoeff H b i|) ≤ lambda A)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) :
    finEps qd a b ≥ cCross A := by
  linarith [
    eps_ge_two_r0_sq_div_eight qd hA hB
      H a b hMinus hPlus hMax
      haNorm hbNorm hab,
    cross_constant_bound A]

end QuantitativePR
