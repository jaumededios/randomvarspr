import QuantitativePR.Core.FiniteModel
import QuantitativePR.Imported.ElementaryBounds
import QuantitativePR.Imported.L2Theory

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

def alpha {n : ℕ} (H : Finset (Fin n)) (τ : ℝ) (a b : Fin n → ℝ) : ℝ :=
  finCoeffL2Norm (fun i => restrictCoeff H a i - τ * restrictCoeff H b i)

def beta {n : ℕ} (H : Finset (Fin n)) (τ : ℝ) (a b : Fin n → ℝ) : ℝ :=
  finCoeffL2Norm (fun i => tailCoeff H a i + τ * tailCoeff H b i)

def kappa (A : ℝ) : ℝ := A / (2 * Real.sqrt 2)

-- Helper: finLinComb distributes over addition
private lemma finLinComb_add' {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (c d : Fin n → ℝ) (ω : qd.Ω) :
    finLinComb qd (fun i => c i + d i) ω = finLinComb qd c ω + finLinComb qd d ω := by
  simp only [finLinComb, add_mul, Finset.sum_add_distrib]

-- Helper: restrictCoeff H + restrictCoeff Hᶜ = identity
private lemma restrictCoeff_add_compl' {n : ℕ} (H : Finset (Fin n)) (c : Fin n → ℝ) :
    (fun i => restrictCoeff H c i + restrictCoeff Hᶜ c i) = c := by
  ext i; simp only [restrictCoeff]; by_cases hi : i ∈ H <;> simp [hi, Finset.mem_compl]

-- to_mathlib: Mathlib.Algebra.Order.Group.Abs
-- Reverse triangle inequality for four terms
private lemma abs_ge_sub_three' (a b c d : ℝ) :
    |a + b + c + d| ≥ |a| - |b| - |c| - |d| := by
  have h1 : |a| ≤ |a + b + c + d| + |b + c + d| := by
    have key : a + b + c + d + -(b + c + d) = a := by ring
    have h := abs_add_le (a + b + c + d) (-(b + c + d))
    rw [key, abs_neg] at h; exact h
  have h2 : |b + c + d| ≤ |b| + |c + d| := by
    have key : b + (c + d) = b + c + d := by ring
    have h := abs_add_le b (c + d); rwa [key] at h
  linarith [abs_add_le c d]

-- Helper: finLinComb measurability
private lemma finLinComb_meas' {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (c : Fin n → ℝ) : @Measurable qd.Ω ℝ qd.mΩ _ (finLinComb qd c) :=
  Finset.measurable_sum _ fun i _ => (qd.measurable_ξ i).const_mul _

-- Helper: restricted coeff L2 = finset sum
private lemma restrict_sq' {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i, (restrictCoeff S f i) ^ (2 : ℕ) = ∑ i ∈ S, f i ^ (2 : ℕ) := by
  have : ∀ i : Fin n, (restrictCoeff S f i) ^ 2 = if i ∈ S then f i ^ 2 else 0 := by
    intro i; simp only [restrictCoeff]; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem Finset.univ S (fun i => f i ^ (2 : ℕ)), Finset.univ_inter]

-- Helper: main term lower bound via independence
private lemma indep_main_term_lower'
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (hA : 0 ≤ A)
    (H : Finset (Fin n)) (cP cM : Fin n → ℝ) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure;
    (A / 4) ^ (2 : ℕ) *
      Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) *
      Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ))
    ≤ ∫ ω, |finLinComb qd (restrictCoeff H cP) ω| *
        |finLinComb qd (restrictCoeff Hᶜ cM) ω| ∂qd.μ := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  -- Independence
  have hXY_indep : IndepFun (finLinComb qd (restrictCoeff H cP))
      (finLinComb qd (restrictCoeff Hᶜ cM)) qd.μ :=
    indepFun_finLinComb_disjoint qd H Hᶜ _ _ disjoint_compl_right
      (fun i hi => by simp [restrictCoeff, hi])
      (fun i hi => by simp [restrictCoeff, hi])
  -- L1 lower bounds
  have hX_l1 : (A / 4) * Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) ≤
      ∫ ω, |finLinComb qd (restrictCoeff H cP) ω| ∂qd.μ := by
    have h := finite_indep_sum_l1_lower qd.μ qd.ξ (restrictCoeff H cP) A qd.indep
      (fun i => qd.measurable_ξ i) qd.mean_zero qd.second_moment qd.l1_lower
    rw [restrict_sq'] at h; exact h
  have hY_l1 : (A / 4) * Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) ≤
      ∫ ω, |finLinComb qd (restrictCoeff Hᶜ cM) ω| ∂qd.μ := by
    have h := finite_indep_sum_l1_lower qd.μ qd.ξ (restrictCoeff Hᶜ cM) A qd.indep
      (fun i => qd.measurable_ξ i) qd.mean_zero qd.second_moment qd.l1_lower
    rw [restrict_sq'] at h; exact h
  -- Product factorization
  have h_prod : ∫ ω, |finLinComb qd (restrictCoeff H cP) ω| *
      |finLinComb qd (restrictCoeff Hᶜ cM) ω| ∂qd.μ =
      (∫ ω, |finLinComb qd (restrictCoeff H cP) ω| ∂qd.μ) *
      (∫ ω, |finLinComb qd (restrictCoeff Hᶜ cM) ω| ∂qd.μ) := by
    have hindep := hXY_indep.comp continuous_abs.measurable continuous_abs.measurable
    have hm1 := Measurable.aestronglyMeasurable
      (continuous_abs.measurable.comp
        (finLinComb_meas' qd (restrictCoeff H cP)))
      (μ := qd.μ)
    have hm2 := Measurable.aestronglyMeasurable
      (continuous_abs.measurable.comp
        (finLinComb_meas' qd (restrictCoeff Hᶜ cM)))
      (μ := qd.μ)
    have h := hindep.integral_mul_eq_mul_integral hm1 hm2
    simp only [Function.comp, Pi.mul_apply] at h; exact h
  set s1 := Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ))
  set s2 := Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ))
  rw [h_prod, show (A / 4) ^ (2 : ℕ) * s1 * s2 = (A / 4 * s1) * (A / 4 * s2) from by ring]
  exact mul_le_mul hX_l1 hY_l1
    (mul_nonneg (div_nonneg hA (by norm_num)) (Real.sqrt_nonneg _))
    (integral_nonneg fun _ => abs_nonneg _)

set_option maxHeartbeats 800000 in
-- Discriminant Cauchy-Schwarz with integral splitting
private lemma cauchy_schwarz_error'
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (S : Finset (Fin n)) (c d : Fin n → ℝ) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure;
    ∫ ω, |finLinComb qd (restrictCoeff S c) ω *
      finLinComb qd (restrictCoeff S d) ω| ∂qd.μ
    ≤ Real.sqrt (∑ i ∈ S, c i ^ (2 : ℕ)) *
      Real.sqrt (∑ i ∈ S, d i ^ (2 : ℕ)) := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set c' := restrictCoeff S c; set d' := restrictCoeff S d
  set X := finLinComb qd c'; set Y := finLinComb qd d'
  have hcSq : ∑ i ∈ S, c i ^ (2 : ℕ) = ∑ i, c' i ^ (2 : ℕ) := (restrict_sq' S c).symm
  have hdSq : ∑ i ∈ S, d i ^ (2 : ℕ) = ∑ i, d' i ^ (2 : ℕ) := (restrict_sq' S d).symm
  rw [hcSq, hdSq]
  set σc := ∑ i, c' i ^ (2 : ℕ); set σd := ∑ i, d' i ^ (2 : ℕ)
  have hEX2 : ∫ ω, X ω ^ (2 : ℕ) ∂qd.μ = σc := by
    have := randL2Sq_finLinComb_eq qd c'
    unfold randL2Sq at this; simp_rw [sq_abs] at this
    exact this
  have hEY2 : ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ = σd := by
    have := randL2Sq_finLinComb_eq qd d'
    unfold randL2Sq at this; simp_rw [sq_abs] at this
    exact this
  have hσc_nn : 0 ≤ σc := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hσd_nn : 0 ≤ σd := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hX_sq_int := finLinComb_sq_integrable qd c'
  have hY_sq_int := finLinComb_sq_integrable qd d'
  have hXY_int : Integrable (fun ω => |X ω * Y ω|) qd.μ :=
    (hX_sq_int.add hY_sq_int).mono'
      ((finLinComb_meas' qd c').mul (finLinComb_meas' qd d')).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω), abs_mul (X ω) (Y ω)])
  set Ifg := ∫ ω, |X ω * Y ω| ∂qd.μ
  have hIfg_nn : 0 ≤ Ifg := integral_nonneg fun _ => abs_nonneg _
  -- Discriminant Cauchy-Schwarz: (∫|fg|)² ≤ σc * σd
  have h_discr : Ifg ^ (2 : ℕ) ≤ σc * σd := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ (2 : ℕ) * σc - 2 * t * Ifg + σd := by
      intro t
      have hnn : 0 ≤ ∫ ω, (t * |X ω| - |Y ω|) ^ (2 : ℕ) ∂qd.μ :=
        integral_nonneg fun _ => sq_nonneg _
      have h_expand : ∀ ω, (t * |X ω| - |Y ω|) ^ (2 : ℕ) =
          t ^ (2 : ℕ) * (X ω ^ (2 : ℕ)) + (-(2 * t)) * |X ω * Y ω| + Y ω ^ (2 : ℕ) := by
        intro ω; rw [abs_mul, ← sq_abs (X ω), ← sq_abs (Y ω)]; ring
      have h_int1 : Integrable
          (fun ω => t ^ (2 : ℕ) * (X ω ^ (2 : ℕ))) qd.μ :=
        hX_sq_int.const_mul _
      have h_int2 : Integrable (fun ω => (-(2 * t)) * |X ω * Y ω|) qd.μ := hXY_int.const_mul _
      simp_rw [h_expand] at hnn
      -- Upper-bound approach: ∫(t|X|-|Y|)² = t²σc - 2tIfg + σd
      -- Use integral_mono to bound from below
      have hY_sq_int' : Integrable (fun ω => Y ω ^ (2 : ℕ)) qd.μ := hY_sq_int
      have hkey : ∫ ω, t ^ (2 : ℕ) * X ω ^ (2 : ℕ) ∂qd.μ +
          ∫ ω, -(2 * t) * |X ω * Y ω| ∂qd.μ + ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ =
          t ^ (2 : ℕ) * σc - 2 * t * Ifg + σd := by
        rw [integral_const_mul, integral_const_mul, hEX2, hEY2]; ring
      -- Need: the original integral equals the sum of three integrals
      suffices h : ∫ ω,
          (t ^ (2 : ℕ) * X ω ^ (2 : ℕ) +
            -(2 * t) * |X ω * Y ω| +
            Y ω ^ (2 : ℕ)) ∂qd.μ =
          ∫ ω, t ^ (2 : ℕ) * X ω ^ (2 : ℕ) ∂qd.μ +
          ∫ ω, -(2 * t) * |X ω * Y ω| ∂qd.μ +
          ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ from by
        linarith [hnn.trans_eq h]
      calc ∫ ω, (t ^ (2 : ℕ) * X ω ^ (2 : ℕ) + -(2 * t) * |X ω * Y ω| + Y ω ^ (2 : ℕ)) ∂qd.μ
          = ∫ ω, (t ^ (2 : ℕ) * X ω ^ (2 : ℕ) + -(2 * t) * |X ω * Y ω|) + Y ω ^ (2 : ℕ) ∂qd.μ := by
            rfl
        _ = ∫ ω, (t ^ (2 : ℕ) * X ω ^ (2 : ℕ) + -(2 * t) * |X ω * Y ω|) ∂qd.μ +
            ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ := by
            exact integral_add (h_int1.add h_int2) hY_sq_int'
        _ = (∫ ω, t ^ (2 : ℕ) * X ω ^ (2 : ℕ) ∂qd.μ + ∫ ω, -(2 * t) * |X ω * Y ω| ∂qd.μ) +
            ∫ ω, Y ω ^ (2 : ℕ) ∂qd.μ := by
            congr 1; exact integral_add h_int1 h_int2
    by_cases hσc_zero : σc = 0
    · have hc_zero : ∀ i, c' i = 0 := fun i =>
        pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c' j)) |>.mp
            hσc_zero i (Finset.mem_univ i))
      have hX_zero : ∀ ω, X ω = 0 := fun ω => by
        simp only [X, finLinComb]; exact Finset.sum_eq_zero fun i _ => by simp [hc_zero i]
      have hIfg_zero : Ifg = 0 := by
        have : ∀ ω, |X ω * Y ω| = (0 : ℝ) := fun ω => by simp [hX_zero ω]
        simp only [Ifg, this, integral_zero]
      simp [hIfg_zero, hσc_zero]
    · have hσc_pos : 0 < σc := lt_of_le_of_ne hσc_nn (Ne.symm hσc_zero)
      have hspec := hquad (Ifg / σc)
      have : (Ifg / σc) ^ (2 : ℕ) * σc - 2 * (Ifg / σc) * Ifg + σd =
          σd - Ifg ^ (2 : ℕ) / σc := by field_simp; ring
      rw [this] at hspec
      calc Ifg ^ (2 : ℕ) = σc * (Ifg ^ (2 : ℕ) / σc) := by field_simp
        _ ≤ σc * σd := by apply mul_le_mul_of_nonneg_left (by linarith) hσc_nn
  calc Ifg ≤ Real.sqrt (Ifg ^ (2 : ℕ)) := by rw [Real.sqrt_sq hIfg_nn]
    _ ≤ Real.sqrt (σc * σd) := Real.sqrt_le_sqrt h_discr
    _ = Real.sqrt σc * Real.sqrt σd := Real.sqrt_mul hσc_nn σd

set_option maxHeartbeats 3200000 in
-- 4-term decomposition: independence, L1 bounds, Cauchy-Schwarz
private theorem fin_sign_mismatch_measure_bound
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (hA : 0 ≤ A)
    (H : Finset (Fin n)) (τ : ℝ) (a b : Fin n → ℝ)
    (hTauSq : τ ^ (2 : ℕ) = 1) :
    letI := qd.mΩ; haveI := qd.isProbabilityMeasure;
    let cP := fun i => a i + τ * b i
    let cM := fun i => a i - τ * b i
    finEps qd a b ≥
      (A / 4) ^ (2 : ℕ) *
        Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) *
        Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) -
      Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) *
        Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ)) -
      Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ)) *
        Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) -
      Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ)) *
        Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ)) := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set cP := fun i => a i + τ * b i with cP_def
  set cM := fun i => a i - τ * b i with cM_def
  set P := finLinComb qd (restrictCoeff H cP)
  set X := finLinComb qd (restrictCoeff Hᶜ cP)
  set W := finLinComb qd (restrictCoeff H cM)
  set V := finLinComb qd (restrictCoeff Hᶜ cM)
  -- Factoring
  have hFactor : ∀ ω, |(finLinComb qd a ω) ^ (2 : ℕ) - (finLinComb qd b ω) ^ (2 : ℕ)| =
      |finLinComb qd cP ω * finLinComb qd cM ω| := by
    intro ω; congr 1
    have hcP : finLinComb qd cP ω = finLinComb qd a ω + τ * finLinComb qd b ω := by
      simp only [finLinComb, cP_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcM : finLinComb qd cM ω = finLinComb qd a ω - τ * finLinComb qd b ω := by
      simp only [finLinComb, cM_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hcP, hcM]; nlinarith [hTauSq, sq_nonneg (finLinComb qd b ω)]
  -- Splitting
  have hSplitP : ∀ ω, finLinComb qd cP ω = P ω + X ω := fun ω => by
    change _ = finLinComb qd (restrictCoeff H cP) ω + finLinComb qd (restrictCoeff Hᶜ cP) ω
    rw [← finLinComb_add' qd _ _ ω, restrictCoeff_add_compl']
  have hSplitM : ∀ ω, finLinComb qd cM ω = W ω + V ω := fun ω => by
    change _ = finLinComb qd (restrictCoeff H cM) ω + finLinComb qd (restrictCoeff Hᶜ cM) ω
    rw [← finLinComb_add' qd _ _ ω, restrictCoeff_add_compl']
  -- 4-term bound
  have h4term : ∀ ω, |finLinComb qd cP ω * finLinComb qd cM ω| ≥
      |P ω * V ω| - |P ω * W ω| - |X ω * V ω| - |X ω * W ω| := by
    intro ω; rw [hSplitP, hSplitM]
    calc |(P ω + X ω) * (W ω + V ω)|
        = |P ω * V ω + (P ω * W ω) + (X ω * V ω) + (X ω * W ω)| := by congr 1; ring
      _ ≥ _ := abs_ge_sub_three' _ _ _ _
  -- finEps = ∫ |factor|
  have hEps : finEps qd a b = ∫ ω, |finLinComb qd cP ω * finLinComb qd cM ω| ∂qd.μ := by
    unfold finEps randL1Norm; congr 1; ext ω; exact hFactor ω
  -- Integrability
  have hint : ∀ (c d : Fin n → ℝ), Integrable
      (fun ω => |finLinComb qd c ω * finLinComb qd d ω|) qd.μ := fun c d =>
    ((finLinComb_sq_integrable qd c).add (finLinComb_sq_integrable qd d)).mono'
      ((finLinComb_meas' qd c).mul (finLinComb_meas' qd d)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|finLinComb qd c ω| - |finLinComb qd d ω|),
          sq_abs (finLinComb qd c ω), sq_abs (finLinComb qd d ω),
          abs_mul (finLinComb qd c ω) (finLinComb qd d ω)])
  have iPV := hint (restrictCoeff H cP) (restrictCoeff Hᶜ cM)
  have iPW := hint (restrictCoeff H cP) (restrictCoeff H cM)
  have iXV := hint (restrictCoeff Hᶜ cP) (restrictCoeff Hᶜ cM)
  have iXW := hint (restrictCoeff Hᶜ cP) (restrictCoeff H cM)
  have iFG := hint cP cM
  -- ∫|PV| ≤ ∫|FG| + ∫|PW| + ∫|XV| + ∫|XW|
  have hPV_ub : ∫ ω, |P ω * V ω| ∂qd.μ ≤
      ∫ ω, |finLinComb qd cP ω * finLinComb qd cM ω| ∂qd.μ +
      ∫ ω, |P ω * W ω| ∂qd.μ + ∫ ω, |X ω * V ω| ∂qd.μ +
      ∫ ω, |X ω * W ω| ∂qd.μ := by
    have h_pw : ∀ ω, |P ω * V ω| ≤ |finLinComb qd cP ω * finLinComb qd cM ω| +
        |P ω * W ω| + |X ω * V ω| + |X ω * W ω| := fun ω => by linarith [h4term ω]
    have h_mono := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => abs_nonneg _)
      (((iFG.add iPW).add iXV).add iXW)
      (Filter.Eventually.of_forall fun ω => by
        change |P ω * V ω| ≤
          (|finLinComb qd cP ω * finLinComb qd cM ω| +
            |P ω * W ω| + |X ω * V ω|) + |X ω * W ω|
        linarith [h_pw ω])
    calc ∫ ω, |P ω * V ω| ∂qd.μ
        ≤ ∫ ω, (|finLinComb qd cP ω * finLinComb qd cM ω| + |P ω * W ω| + |X ω * V ω|) +
            |X ω * W ω| ∂qd.μ := h_mono
      _ = ∫ ω, (|finLinComb qd cP ω * finLinComb qd cM ω| + |P ω * W ω| + |X ω * V ω|) ∂qd.μ +
            ∫ ω, |X ω * W ω| ∂qd.μ := integral_add ((iFG.add iPW).add iXV) iXW
      _ = (∫ ω, (|finLinComb qd cP ω * finLinComb qd cM ω| + |P ω * W ω|) ∂qd.μ +
            ∫ ω, |X ω * V ω| ∂qd.μ) + ∫ ω, |X ω * W ω| ∂qd.μ := by
          congr 1; exact integral_add (iFG.add iPW) iXV
      _ = ((∫ ω, |finLinComb qd cP ω * finLinComb qd cM ω| ∂qd.μ + ∫ ω, |P ω * W ω| ∂qd.μ) +
            ∫ ω, |X ω * V ω| ∂qd.μ) + ∫ ω, |X ω * W ω| ∂qd.μ := by
          congr 2; exact integral_add iFG iPW
      _ = _ := by ring
  simp only [abs_mul] at hPV_ub
  -- Main term
  have hMain := indep_main_term_lower' qd hA H cP cM
  -- Error bounds
  have hErr1' := cauchy_schwarz_error' qd H cP cM; simp only [abs_mul] at hErr1'
  have hErr2' := cauchy_schwarz_error' qd Hᶜ cP cM; simp only [abs_mul] at hErr2'
  -- Cross error
  have hErr3' : ∫ ω, |X ω| * |W ω| ∂qd.μ ≤
      Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ)) * Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ)) := by
    have h := cauchy_schwarz_error' qd Finset.univ (restrictCoeff Hᶜ cP) (restrictCoeff H cM)
    simp only [abs_mul] at h
    have hru1 : restrictCoeff Finset.univ (restrictCoeff Hᶜ cP) = restrictCoeff Hᶜ cP := by
      ext i; simp [restrictCoeff]
    have hru2 : restrictCoeff Finset.univ (restrictCoeff H cM) = restrictCoeff H cM := by
      ext i; simp [restrictCoeff]
    simp only [hru1, hru2] at h
    rw [restrict_sq' Hᶜ cP, restrict_sq' H cM] at h; exact h
  -- Combine
  simp only [abs_mul] at hEps hPV_ub
  rw [hEps]; linarith [hMain, hErr1', hErr2', hErr3', hPV_ub]
  /-
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set cP := fun i => a i + τ * b i with cP_def
  set cM := fun i => a i - τ * b i with cM_def
  set cHP := restrictCoeff H cP; set cHcP := restrictCoeff Hᶜ cP
  set cHM := restrictCoeff H cM; set cHcM := restrictCoeff Hᶜ cM
  set P := finLinComb qd cHP; set X := finLinComb qd cHcP
  set W := finLinComb qd cHM; set V := finLinComb qd cHcM
  -- Measurability helper
  have flm (c : Fin n → ℝ) : @Measurable qd.Ω ℝ qd.mΩ _ (finLinComb qd c) :=
    Finset.measurable_sum _ fun i _ => (qd.measurable_ξ i).const_mul _
  -- ∑ (restrictCoeff S f)² = ∑_{i ∈ S} f i²
  have restrict_sq (S : Finset (Fin n)) (f : Fin n → ℝ) :
      ∑ i, (restrictCoeff S f i) ^ (2 : ℕ) = ∑ i ∈ S, f i ^ (2 : ℕ) := by
    have : ∀ i : Fin n, (restrictCoeff S f i) ^ 2 = if i ∈ S then f i ^ 2 else 0 := by
      intro i; simp only [restrictCoeff]; split_ifs <;> simp
    simp_rw [this]; exact (Finset.sum_ite_mem Finset.univ S (fun i => f i ^ (2 : ℕ)) : _)
  -- Introduce the let bindings from the goal
  show finEps qd a b ≥ _
  -- Factoring: (∑ a_i ξ_i)² - (∑ b_i ξ_i)² = (∑ cP_i ξ_i)(∑ cM_i ξ_i)
  have hFactor : ∀ ω, |(finLinComb qd a ω) ^ (2 : ℕ) - (finLinComb qd b ω) ^ (2 : ℕ)| =
      |finLinComb qd cP ω * finLinComb qd cM ω| := by
    intro ω; congr 1
    simp only [finLinComb, cP_def, cM_def]
    set sa := ∑ i, a i * qd.ξ i ω; set sb := ∑ i, b i * qd.ξ i ω
    have hcPω : ∑ i, (a i + τ * b i) * qd.ξ i ω = sa + τ * sb := by
      simp only [sa, sb]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcMω : ∑ i, (a i - τ * b i) * qd.ξ i ω = sa - τ * sb := by
      simp only [sa, sb]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hcPω, hcMω]; nlinarith [hTauSq, sq_nonneg sb]
  -- Splitting: finLinComb cP = P + X
  have hSplitP : ∀ ω, finLinComb qd cP ω = P ω + X ω := by
    intro ω; simp only [P, X, finLinComb, ← Finset.sum_add_distrib, ← add_mul]
    exact Finset.sum_congr rfl fun i _ => by
      show cP i * _ = (cHP i + cHcP i) * _
      congr 1; simp only [cHP, cHcP, restrictCoeff]
      by_cases hi : i ∈ H <;> simp [hi, Finset.mem_compl]
  have hSplitM : ∀ ω, finLinComb qd cM ω = W ω + V ω := by
    intro ω; simp only [W, V, finLinComb, ← Finset.sum_add_distrib, ← add_mul]
    exact Finset.sum_congr rfl fun i _ => by
      show cM i * _ = (cHM i + cHcM i) * _
      congr 1; simp only [cHM, cHcM, restrictCoeff]
      by_cases hi : i ∈ H <;> simp [hi, Finset.mem_compl]
  -- finEps = ∫ |f_cP * f_cM|
  have hEps : finEps qd a b = ∫ ω, |finLinComb qd cP ω * finLinComb qd cM ω| ∂qd.μ := by
    unfold finEps randL1Norm; congr 1; ext ω; exact hFactor ω
  -- 4-term bound: |PV| ≤ |FG| + |PW| + |XV| + |XW|
  have h4term : ∀ ω, |P ω * V ω| ≤
      |finLinComb qd cP ω * finLinComb qd cM ω| +
      |P ω * W ω| + |X ω * V ω| + |X ω * W ω| := by
    intro ω; rw [hSplitP, hSplitM]
    have hexp : (P ω + X ω) * (W ω + V ω) = P ω * V ω + P ω * W ω + X ω * V ω + X ω * W ω := by
      ring
    rw [hexp]
    have h1 := abs_add_le (P ω * V ω) (P ω * W ω + X ω * V ω + X ω * W ω)
    have h2 := abs_add_le (P ω * W ω) (X ω * V ω + X ω * W ω)
    have h3 := abs_add_le (X ω * V ω) (X ω * W ω)
    have h4 : P ω * V ω + P ω * W ω + X ω * V ω + X ω * W ω =
        P ω * V ω + (P ω * W ω + X ω * V ω + X ω * W ω) := by ring
    rw [h4]; linarith
  -- Independence of P and V
  have hPV_indep : IndepFun P V qd.μ :=
    indepFun_finLinComb_disjoint qd H Hᶜ cHP cHcM disjoint_compl_right
      (fun i hi => by simp only [cHP, restrictCoeff]; simp [hi])
      (fun i hi => by simp only [cHcM, restrictCoeff]; simp [Finset.mem_compl.1 hi])
  -- L1 lower bounds
  have hP_l1 : (A / 4) * Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) ≤ ∫ ω, |P ω| ∂qd.μ := by
    have h := finite_indep_sum_l1_lower qd.μ qd.ξ cHP A qd.indep
      (fun i => qd.measurable_ξ i) qd.mean_zero qd.second_moment qd.l1_lower
    rw [restrict_sq] at h; convert h using 2; simp [randL1Norm]
  have hV_l1 : (A / 4) * Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) ≤ ∫ ω, |V ω| ∂qd.μ := by
    have h := finite_indep_sum_l1_lower qd.μ qd.ξ cHcM A qd.indep
      (fun i => qd.measurable_ξ i) qd.mean_zero qd.second_moment qd.l1_lower
    rw [restrict_sq] at h; convert h using 2; simp [randL1Norm]
  -- Product integral: ∫|P|*|V| = (∫|P|)(∫|V|) via independence
  have hPV_prod : ∫ ω, |P ω| * |V ω| ∂qd.μ = (∫ ω, |P ω| ∂qd.μ) * (∫ ω, |V ω| ∂qd.μ) := by
    have hindep := hPV_indep.comp continuous_abs.measurable continuous_abs.measurable
    have hm1 := (continuous_abs.measurable.comp (flm cHP)).aestronglyMeasurable (μ := qd.μ)
    have hm2 := (continuous_abs.measurable.comp (flm cHcM)).aestronglyMeasurable (μ := qd.μ)
    convert hindep.integral_mul_eq_mul_integral hm1 hm2 using 1 <;> simp [Pi.mul_apply]
  -- Main term: (A/4)² √(Σ_H cP²) √(Σ_Hᶜ cM²) ≤ ∫|P|*|V|
  have hMain : (A / 4) ^ (2 : ℕ) * Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) *
      Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) ≤ ∫ ω, |P ω| * |V ω| ∂qd.μ := by
    rw [hPV_prod, show (A / 4) ^ (2 : ℕ) * Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) *
        Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) =
      ((A / 4) * Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ))) *
      ((A / 4) * Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ))) from by ring]
    exact mul_le_mul hP_l1 hV_l1
      (mul_nonneg (div_nonneg hA (by norm_num)) (Real.sqrt_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _)
  -- Cauchy-Schwarz: ∫|f||g| ≤ √(∫f²)√(∫g²) for same-support products
  have hCS (c d : Fin n → ℝ) :
      ∫ ω, |finLinComb qd c ω| * |finLinComb qd d ω| ∂qd.μ
      ≤ Real.sqrt (∑ i, c i ^ (2 : ℕ)) * Real.sqrt (∑ i, d i ^ (2 : ℕ)) := by
    -- Variance formulas
    have hVc := randL2Sq_finLinComb_eq qd c
    have hVd := randL2Sq_finLinComb_eq qd d
    have hEfc : ∫ ω, (finLinComb qd c ω) ^ (2 : ℕ) ∂qd.μ = ∑ i, c i ^ (2 : ℕ) := by
      unfold randL2Sq at hVc; simp_rw [sq_abs] at hVc; exact hVc
    have hEfd : ∫ ω, (finLinComb qd d ω) ^ (2 : ℕ) ∂qd.μ = ∑ i, d i ^ (2 : ℕ) := by
      unfold randL2Sq at hVd; simp_rw [sq_abs] at hVd; exact hVd
    -- Cauchy-Schwarz via discriminant: for all t, 0 ≤ ∫(t|f| - |g|)²
    set Ifg := ∫ ω, |finLinComb qd c ω| * |finLinComb qd d ω| ∂qd.μ
    set σc := ∑ i, c i ^ (2 : ℕ); set σd := ∑ i, d i ^ (2 : ℕ)
    have hσc_nn : 0 ≤ σc := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hσd_nn : 0 ≤ σd := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hIfg_nn : 0 ≤ Ifg := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    -- Key: (∫|f||g|)² ≤ (∫f²)(∫g²) = σc*σd  via discriminant
    have hfc_int : Integrable (finLinComb qd c) qd.μ :=
      (finLinComb_sq_integrable qd c).of_sq_integrable (flm c).aemeasurable
    have hfd_int : Integrable (finLinComb qd d) qd.μ :=
      (finLinComb_sq_integrable qd d).of_sq_integrable (flm d).aemeasurable
    have h_discr : Ifg ^ (2 : ℕ) ≤ σc * σd := by
      -- ∫|f|² = σc, ∫|g|² = σd, and for all t: 0 ≤ ∫(t|f|-|g|)²
      -- expanding: t²σc - 2tIfg + σd ≥ 0, so discriminant 4Ifg² - 4σcσd ≤ 0
      have hquad : ∀ t : ℝ, 0 ≤ t ^ (2 : ℕ) * σc - 2 * t * Ifg + σd := by
        intro t
        have hnn : 0 ≤ ∫ ω, (t * |finLinComb qd c ω| - |finLinComb qd d ω|) ^ (2 : ℕ) ∂qd.μ :=
          integral_nonneg fun _ => sq_nonneg _
        have h_expand : ∀ ω, (t * |finLinComb qd c ω| - |finLinComb qd d ω|) ^ (2 : ℕ) =
            t ^ 2 * (finLinComb qd c ω) ^ 2 + (-(2 * t)) * (|finLinComb qd c ω| *
            |finLinComb qd d ω|) + (finLinComb qd d ω) ^ 2 := by
          intro ω; rw [sub_sq, sq_abs, sq_abs, abs_mul]; ring
        simp_rw [h_expand] at hnn
        have := integral_add ((finLinComb_sq_integrable qd c).const_mul (t ^ 2))
          ((((finLinComb_sq_integrable qd c).add
            (finLinComb_sq_integrable qd d)).mono'
            ((flm c).mul (flm d)).norm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => by
              simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, abs_mul]
              nlinarith [sq_nonneg (|finLinComb qd c ω| - |finLinComb qd d ω|),
                sq_abs (finLinComb qd c ω), sq_abs (finLinComb qd d ω)])).const_mul _)
        rw [integral_add (((finLinComb_sq_integrable qd c).const_mul (t ^ 2)).add
          ((((finLinComb_sq_integrable qd c).add
            (finLinComb_sq_integrable qd d)).mono'
            ((flm c).mul (flm d)).norm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => by
              simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, abs_mul]
              nlinarith [sq_nonneg (|finLinComb qd c ω| - |finLinComb qd d ω|),
                sq_abs (finLinComb qd c ω), sq_abs (finLinComb qd d ω)])).const_mul _))
          (finLinComb_sq_integrable qd d)] at hnn
        rw [integral_const_mul, integral_const_mul, hEfc, hEfd] at hnn
        linarith
      by_cases hσc_zero : σc = 0
      · have hc_zero : ∀ i, c i = 0 := fun i =>
          pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j)) |>.mp
              hσc_zero i (Finset.mem_univ i))
        have : Ifg = 0 := by
          simp only [Ifg]
          apply le_antisymm _
            (integral_nonneg fun _ =>
              mul_nonneg (abs_nonneg _) (abs_nonneg _))
          calc ∫ ω, |finLinComb qd c ω| * |finLinComb qd d ω| ∂qd.μ =
              ∫ _, (0 : ℝ) ∂qd.μ := by
                congr 1; ext ω; simp only [finLinComb, show ∀ i, c i * qd.ξ i ω = 0 from
                  fun i => by rw [hc_zero i, zero_mul], Finset.sum_const_zero, abs_zero, zero_mul]
            _ = 0 := by simp
        simp [this, hσc_zero]
      · have hσc_pos : 0 < σc := lt_of_le_of_ne hσc_nn (Ne.symm hσc_zero)
        have hspec := hquad (Ifg / σc)
        nlinarith [sq_nonneg Ifg, div_mul_cancel₀ (Ifg ^ 2) hσc_zero]
    calc Ifg ≤ Real.sqrt (Ifg ^ (2 : ℕ)) := by rw [Real.sqrt_sq hIfg_nn]
      _ ≤ Real.sqrt (σc * σd) := Real.sqrt_le_sqrt h_discr
      _ = Real.sqrt σc * Real.sqrt σd := Real.sqrt_mul hσc_nn σd
  -- Integrability helper
  have hint : ∀ (c d : Fin n → ℝ), Integrable
      (fun ω => |finLinComb qd c ω * finLinComb qd d ω|) qd.μ :=
    fun c d => ((finLinComb_sq_integrable qd c).add (finLinComb_sq_integrable qd d)).mono'
      ((flm c).mul (flm d)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|finLinComb qd c ω| - |finLinComb qd d ω|),
          sq_abs (finLinComb qd c ω), sq_abs (finLinComb qd d ω),
          abs_mul (finLinComb qd c ω) (finLinComb qd d ω)])
  -- Integral error bounds
  have iPV := hint cHP cHcM; have iPW := hint cHP cHM
  have iXV := hint cHcP cHcM; have iXW := hint cHcP cHM; have iFG := hint cP cM
  -- ∫|PV| ≤ ∫|FG| + ∫|PW| + ∫|XV| + ∫|XW|
  have hPV_ub : ∫ ω, |P ω * V ω| ∂qd.μ ≤
      ∫ ω, |finLinComb qd cP ω * finLinComb qd cM ω| ∂qd.μ +
      ∫ ω, |P ω * W ω| ∂qd.μ + ∫ ω, |X ω * V ω| ∂qd.μ +
      ∫ ω, |X ω * W ω| ∂qd.μ := by
    have h_mono := integral_mono iPV ((iFG.add (iPW.add iXV)).add iXW)
      (Filter.Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, abs_mul]; exact h4term ω)
    linarith [integral_add iFG (iPW.add iXV), integral_add iPW iXV,
              integral_add (iFG.add (iPW.add iXV)) iXW, h_mono]
  -- Convert |f*g| to |f|*|g| everywhere
  simp only [abs_mul] at hPV_ub hEps ⊢
  -- Error 1: ∫|P||W| ≤ √(Σ_H cP²)√(Σ_H cM²)
  have hErr1 : ∫ ω, |P ω| * |W ω| ∂qd.μ ≤
      Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ)) * Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ)) := by
    have h := hCS cHP cHM; rwa [restrict_sq, restrict_sq] at h
  -- Error 2: ∫|X||V| ≤ √(Σ_Hᶜ cP²)√(Σ_Hᶜ cM²)
  have hErr2 : ∫ ω, |X ω| * |V ω| ∂qd.μ ≤
      Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ)) * Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ)) := by
    have h := hCS cHcP cHcM; rwa [restrict_sq, restrict_sq] at h
  -- Error 3: ∫|X||W| ≤ √(Σ_Hᶜ cP²)√(Σ_H cM²)
  have hErr3 : ∫ ω, |X ω| * |W ω| ∂qd.μ ≤
      Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ)) * Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ)) := by
    have h := hCS cHcP cHM; rwa [restrict_sq, restrict_sq] at h
  -- Combine
  rw [hEps]; linarith [hMain, hErr1, hErr2, hErr3, hPV_ub]
  -/

set_option maxHeartbeats 800000 in
-- Placeholder stub for the final gluing argument.
theorem fin_sign_mismatch_gluing
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (H : Finset (Fin n)) (τ : ℝ) (a b : Fin n → ℝ)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1) (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) (hTauSq : τ ^ (2 : ℕ) = 1)
    (hA : 0 < A) (hA1 : A < 1)
    (hAlpha : Real.sqrt (∑ i ∈ H, (a i - τ * b i) ^ (2 : ℕ)) ≤ theta A / 16)
    (hBeta : Real.sqrt (∑ i ∈ Hᶜ, (a i + τ * b i) ^ (2 : ℕ)) ≤ theta A / 32) :
    finEps qd a b ≥ theta A / 2 := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set cP := fun i => a i + τ * b i; set cM := fun i => a i - τ * b i
  set p := Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ))
  set q := Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ))
  set α := Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ))
  set β := Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ))
  set θ := theta A
  -- Non-negativity
  have hαnn : 0 ≤ α := Real.sqrt_nonneg _
  have hβnn : 0 ≤ β := Real.sqrt_nonneg _
  have hpnn : 0 ≤ p := Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hθpos : 0 < θ := by change 0 < theta A; rw [theta_eq]; positivity
  have hθle : θ ≤ 1 / 8 := by change theta A ≤ _; rw [theta_eq]; nlinarith
  have hC : (A / 4) ^ (2 : ℕ) = θ / 2 := by change _ = theta A / 2; rw [theta_eq]; ring
  -- Pythagorean identities
  have fin_sum_sq_eq_two (f : Fin n → ℝ → ℝ → ℝ) (hf : ∀ i, f i (a i) (b i) = a i + τ * b i ∨
      f i (a i) (b i) = a i - τ * b i) :
      True := trivial  -- placeholder
  have hSumMinus : ∑ i, cM i ^ (2 : ℕ) = 2 := by
    trans ∑ i : Fin n, (a i ^ 2 + b i ^ 2 - 2 * τ * (a i * b i))
    · exact Finset.sum_congr rfl fun i _ => by
        change (a i - τ * b i) ^ 2 = _
        nlinarith [hTauSq]
    · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hab, haNorm, hbNorm]; ring
  have hSumPlus : ∑ i, cP i ^ (2 : ℕ) = 2 := by
    trans ∑ i : Fin n, (a i ^ 2 + b i ^ 2 + 2 * τ * (a i * b i))
    · exact Finset.sum_congr rfl fun i _ => by
        change (a i + τ * b i) ^ 2 = _
        nlinarith [hTauSq]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hab, haNorm, hbNorm]; ring
  have hPythα : α ^ (2 : ℕ) + q ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith [Finset.sum_compl_add_sum H (fun i => cM i ^ (2 : ℕ))]
  have hPythβ : p ^ (2 : ℕ) + β ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith [Finset.sum_compl_add_sum H (fun i => cP i ^ (2 : ℕ))]
  -- Numerical estimates
  have hpSq : p ^ (2 : ℕ) = 2 - β ^ (2 : ℕ) := by linarith
  have hqSq : q ^ (2 : ℕ) = 2 - α ^ (2 : ℕ) := by linarith
  have hαle1 : α ≤ 1 := by linarith [hAlpha, hθle]
  have hβle1 : β ≤ 1 := by linarith [hBeta, hθle]
  have hαSq : α ^ (2 : ℕ) ≤ (θ / 16) ^ (2 : ℕ) :=
    sq_le_sq.2 (by rwa [abs_of_nonneg hαnn, abs_of_nonneg (by positivity)])
  have hβSq : β ^ (2 : ℕ) ≤ (θ / 32) ^ (2 : ℕ) :=
    sq_le_sq.2 (by rwa [abs_of_nonneg hβnn, abs_of_nonneg (by positivity)])
  have hθSq : θ ^ (2 : ℕ) ≤ (1 / 8 : ℝ) ^ (2 : ℕ) :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (le_of_lt hθpos), abs_of_nonneg (by positivity)])
  have hpGe : 1 ≤ p := by nlinarith [hpnn, hpSq, hβle1, sq_nonneg (p - 1)]
  have hqGe : 1 ≤ q := by nlinarith [hqnn, hqSq, hαle1, sq_nonneg (q - 1)]
  have hpLe2 : p ≤ 2 := by nlinarith [hpSq, sq_nonneg β, sq_nonneg (p - 2)]
  have hqLe2 : q ≤ 2 := by nlinarith [hqSq, sq_nonneg α, sq_nonneg (q - 2)]
  have hpq74 : 7 / 4 ≤ p * q := by
    have hpqSq : (p * q) ^ (2 : ℕ) = (2 - β ^ (2 : ℕ)) * (2 - α ^ (2 : ℕ)) := by
      have : (p * q) ^ (2 : ℕ) = p ^ (2 : ℕ) * q ^ (2 : ℕ) := by ring
      rw [this, hpSq, hqSq]
    have : (7 / 4 : ℝ) ^ (2 : ℕ) ≤ (p * q) ^ (2 : ℕ) := by rw [hpqSq]; nlinarith
    exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 4) (mul_nonneg hpnn hqnn)).1 this
  have hpα : p * α ≤ θ / 8 := by
    calc p * α ≤ 2 * (θ / 16) := mul_le_mul hpLe2 hAlpha hαnn (by linarith)
      _ = θ / 8 := by ring
  have hβq : β * q ≤ θ / 16 := by
    calc β * q ≤ (θ / 32) * 2 := mul_le_mul hBeta hqLe2 hqnn (by positivity)
      _ = θ / 16 := by ring
  have hαβ : α * β ≤ θ ^ (2 : ℕ) / 512 := by
    nlinarith [mul_le_mul hAlpha hBeta hβnn (by positivity)]
  have hMeasure := fin_sign_mismatch_measure_bound qd hA.le H τ a b hTauSq
  simp only [] at hMeasure
  nlinarith [hθSq]

private lemma sq_div_128_le_div_1024 {θ : ℝ} (hθnn : 0 ≤ θ) (hθle : θ ≤ 1 / 8) :
    θ ^ (2 : ℕ) / 128 ≤ θ / 1024 := by
  nlinarith

private lemma weak_gluing_numeric
    {θ main err₁ err₂ err₃ : ℝ}
    (hMain : θ / 2 * (7 / 4) ≤ main)
    (herr₁ : err₁ ≤ θ / 2)
    (herr₂ : err₂ ≤ θ / 16)
    (herr₃ : err₃ ≤ θ / 1024)
    (hθnn : 0 ≤ θ) :
    θ / 4 ≤ main - err₁ - err₂ - err₃ := by
  nlinarith

theorem fin_sign_mismatch_gluing_weak
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (H : Finset (Fin n)) (τ : ℝ) (a b : Fin n → ℝ)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1) (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) (hTauSq : τ ^ (2 : ℕ) = 1)
    (hA : 0 < A) (hA1 : A < 1)
    (hAlpha : Real.sqrt (∑ i ∈ H, (a i - τ * b i) ^ (2 : ℕ)) ≤ theta A / 4)
    (hBeta : Real.sqrt (∑ i ∈ Hᶜ, (a i + τ * b i) ^ (2 : ℕ)) ≤ theta A / 32) :
    finEps qd a b ≥ theta A / 4 := by
  letI := qd.mΩ; haveI := qd.isProbabilityMeasure
  set cP := fun i => a i + τ * b i
  set cM := fun i => a i - τ * b i
  set p := Real.sqrt (∑ i ∈ H, cP i ^ (2 : ℕ))
  set q := Real.sqrt (∑ i ∈ Hᶜ, cM i ^ (2 : ℕ))
  set α := Real.sqrt (∑ i ∈ H, cM i ^ (2 : ℕ))
  set β := Real.sqrt (∑ i ∈ Hᶜ, cP i ^ (2 : ℕ))
  set θ := theta A
  have hαnn : 0 ≤ α := Real.sqrt_nonneg _
  have hβnn : 0 ≤ β := Real.sqrt_nonneg _
  have hpnn : 0 ≤ p := Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hθpos : 0 < θ := by change 0 < theta A; rw [theta_eq]; positivity
  have hθle : θ ≤ 1 / 8 := by change theta A ≤ _; rw [theta_eq]; nlinarith
  have hC : (A / 4) ^ (2 : ℕ) = θ / 2 := by change _ = theta A / 2; rw [theta_eq]; ring
  have hSumMinus : ∑ i, cM i ^ (2 : ℕ) = 2 := by
    trans ∑ i : Fin n, (a i ^ 2 + b i ^ 2 - 2 * τ * (a i * b i))
    · exact Finset.sum_congr rfl fun i _ => by
        change (a i - τ * b i) ^ 2 = _
        nlinarith [hTauSq]
    · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hab, haNorm, hbNorm]; ring
  have hSumPlus : ∑ i, cP i ^ (2 : ℕ) = 2 := by
    trans ∑ i : Fin n, (a i ^ 2 + b i ^ 2 + 2 * τ * (a i * b i))
    · exact Finset.sum_congr rfl fun i _ => by
        change (a i + τ * b i) ^ 2 = _
        nlinarith [hTauSq]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hab, haNorm, hbNorm]; ring
  have hPythα : α ^ (2 : ℕ) + q ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith [Finset.sum_compl_add_sum H (fun i => cM i ^ (2 : ℕ))]
  have hPythβ : p ^ (2 : ℕ) + β ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith [Finset.sum_compl_add_sum H (fun i => cP i ^ (2 : ℕ))]
  have hpSq : p ^ (2 : ℕ) = 2 - β ^ (2 : ℕ) := by linarith
  have hqSq : q ^ (2 : ℕ) = 2 - α ^ (2 : ℕ) := by linarith
  have hαle1 : α ≤ 1 := by linarith [hAlpha, hθle]
  have hβle1 : β ≤ 1 := by linarith [hBeta, hθle]
  have hαSq : α ^ (2 : ℕ) ≤ (θ / 4) ^ (2 : ℕ) :=
    sq_le_sq.2 (by rwa [abs_of_nonneg hαnn, abs_of_nonneg (by positivity)])
  have hβSq : β ^ (2 : ℕ) ≤ (θ / 32) ^ (2 : ℕ) :=
    sq_le_sq.2 (by rwa [abs_of_nonneg hβnn, abs_of_nonneg (by positivity)])
  have hθSq : θ ^ (2 : ℕ) ≤ (1 / 8 : ℝ) ^ (2 : ℕ) :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (le_of_lt hθpos), abs_of_nonneg (by positivity)])
  have hpLe2 : p ≤ 2 := by nlinarith [hpSq, sq_nonneg β, sq_nonneg (p - 2)]
  have hqLe2 : q ≤ 2 := by nlinarith [hqSq, sq_nonneg α, sq_nonneg (q - 2)]
  have hpq74 : 7 / 4 ≤ p * q := by
    have hpqSq : (p * q) ^ (2 : ℕ) = (2 - β ^ (2 : ℕ)) * (2 - α ^ (2 : ℕ)) := by
      have : (p * q) ^ (2 : ℕ) = p ^ (2 : ℕ) * q ^ (2 : ℕ) := by ring
      rw [this, hpSq, hqSq]
    have : (7 / 4 : ℝ) ^ (2 : ℕ) ≤ (p * q) ^ (2 : ℕ) := by rw [hpqSq]; nlinarith
    exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 4) (mul_nonneg hpnn hqnn)).1 this
  have hpα : p * α ≤ θ / 2 := by
    calc p * α ≤ 2 * (θ / 4) := mul_le_mul hpLe2 hAlpha hαnn (by linarith)
      _ = θ / 2 := by ring
  have hβq : β * q ≤ θ / 16 := by
    calc β * q ≤ (θ / 32) * 2 := mul_le_mul hBeta hqLe2 hqnn (by positivity)
      _ = θ / 16 := by ring
  have hβα : β * α ≤ θ / 1024 := by
    have hβα_sq : β * α ≤ θ ^ (2 : ℕ) / 128 := by
      calc β * α = α * β := by ring
        _ ≤ (θ / 4) * (θ / 32) := mul_le_mul hAlpha hBeta hβnn (by positivity)
        _ = θ ^ (2 : ℕ) / 128 := by ring
    calc β * α ≤ θ ^ (2 : ℕ) / 128 := hβα_sq
      _ ≤ θ / 1024 := sq_div_128_le_div_1024 (le_of_lt hθpos) hθle
  have hMeasure := fin_sign_mismatch_measure_bound qd hA.le H τ a b hTauSq
  simp only [] at hMeasure
  have hMainLower : θ / 2 * (7 / 4) ≤ (A / 4) ^ (2 : ℕ) * p * q := by
    calc θ / 2 * (7 / 4) ≤ θ / 2 * (p * q) :=
          mul_le_mul_of_nonneg_left hpq74 (div_nonneg (le_of_lt hθpos) (by norm_num))
      _ = (A / 4) ^ (2 : ℕ) * p * q := by rw [hC]; ring
  have hExpr :
      θ / 4 ≤ (A / 4) ^ (2 : ℕ) * p * q - p * α - β * q - β * α := by
    exact weak_gluing_numeric hMainLower hpα hβq hβα (le_of_lt hθpos)
  exact le_trans hExpr hMeasure

end QuantitativePR
