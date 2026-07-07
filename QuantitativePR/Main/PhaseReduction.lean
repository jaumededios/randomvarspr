import QuantitativePR.Main.UniformAB

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace QuantitativePR

/-- The public stable phase retrieval constant. It is deliberately a little
smaller than the orthogonal constant, absorbing the two-dimensional reduction
loss so public statements have no extra numerical factors. -/
def cStable (A B : ℝ) : ℝ := (1 / 2 : ℝ) * cOrth A B

/-- The real phase distance between finite coefficient vectors. -/
def finPhaseDistance {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  min
    (Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)))
    (Real.sqrt (∑ i, (a i + b i) ^ (2 : ℕ)))

private lemma finPhaseDistance_nonneg {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ finPhaseDistance a b := by
  unfold finPhaseDistance
  exact le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma finPhaseDistance_sq_eq {n : ℕ} (a b : Fin n → ℝ) :
    finPhaseDistance a b ^ (2 : ℕ) =
      min
        (finCoeffL2Sq (fun i => a i - b i))
        (finCoeffL2Sq (fun i => a i + b i)) := by
  unfold finPhaseDistance finCoeffL2Sq
  set x : ℝ := ∑ i : Fin n, (a i - b i) ^ (2 : ℕ)
  set y : ℝ := ∑ i : Fin n, (a i + b i) ^ (2 : ℕ)
  have hx : 0 ≤ x := by
    dsimp [x]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy : 0 ≤ y := by
    dsimp [y]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hxy : x ≤ y
  · have hsqrt : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    rw [min_eq_left hsqrt, min_eq_left hxy, Real.sq_sqrt hx]
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hsqrt : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
    rw [min_eq_right hsqrt, min_eq_right hyx, Real.sq_sqrt hy]

private lemma finLinComb_measurable {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (c : Fin n → ℝ) :
    @Measurable qd.Ω ℝ qd.mΩ _ (finLinComb qd c) := by
  letI := qd.mΩ
  exact Finset.measurable_sum _ fun i _ => (qd.measurable_ξ i).const_mul _

private lemma finLinComb_add {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    finLinComb qd (fun i => a i + b i) =
      fun ω => finLinComb qd a ω + finLinComb qd b ω := by
  ext ω
  simp only [finLinComb, add_mul, Finset.sum_add_distrib]

private lemma finLinComb_sub {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    finLinComb qd (fun i => a i - b i) =
      fun ω => finLinComb qd a ω - finLinComb qd b ω := by
  ext ω
  simp only [finLinComb, sub_mul, Finset.sum_sub_distrib]

private lemma finLinComb_smul {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (r : ℝ) (a : Fin n → ℝ) :
    finLinComb qd (fun i => r * a i) = fun ω => r * finLinComb qd a ω := by
  ext ω
  simp only [finLinComb, mul_assoc, Finset.mul_sum]

private lemma finCoeffL2Sq_smul {n : ℕ} (r : ℝ) (a : Fin n → ℝ) :
    finCoeffL2Sq (fun i => r * a i) = r ^ (2 : ℕ) * finCoeffL2Sq a := by
  unfold finCoeffL2Sq
  simp only [mul_pow]
  rw [Finset.mul_sum]

private lemma finCoeffInner_smul_left {n : ℕ} (r : ℝ) (a b : Fin n → ℝ) :
    finCoeffInner (fun i => r * a i) b = r * finCoeffInner a b := by
  unfold finCoeffInner
  simp only [mul_assoc]
  rw [Finset.mul_sum]

private lemma finCoeffInner_smul_right {n : ℕ} (r : ℝ) (a b : Fin n → ℝ) :
    finCoeffInner a (fun i => r * b i) = r * finCoeffInner a b := by
  unfold finCoeffInner
  trans ∑ i : Fin n, r * (a i * b i)
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]

private lemma finCoeffL2Sq_sub_eq {n : ℕ} (a b : Fin n → ℝ) :
    finCoeffL2Sq (fun i => a i - b i) =
      finCoeffL2Sq a + finCoeffL2Sq b - 2 * finCoeffInner a b := by
  unfold finCoeffL2Sq finCoeffInner
  trans ∑ i : Fin n, (a i ^ (2 : ℕ) + b i ^ (2 : ℕ) - 2 * (a i * b i))
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

private lemma finCoeffL2Sq_add_eq {n : ℕ} (a b : Fin n → ℝ) :
    finCoeffL2Sq (fun i => a i + b i) =
      finCoeffL2Sq a + finCoeffL2Sq b + 2 * finCoeffInner a b := by
  unfold finCoeffL2Sq finCoeffInner
  trans ∑ i : Fin n, (a i ^ (2 : ℕ) + b i ^ (2 : ℕ) + 2 * (a i * b i))
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.sum_add_distrib, Finset.mul_sum]

private lemma finCoeffL2Sq_sub_smul_eq {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) :
    finCoeffL2Sq (fun i => a i - t * b i) =
      finCoeffL2Sq a - 2 * t * finCoeffInner a b + t ^ (2 : ℕ) * finCoeffL2Sq b := by
  unfold finCoeffL2Sq finCoeffInner
  trans ∑ i : Fin n, (a i ^ (2 : ℕ) - 2 * t * (a i * b i) +
      t ^ (2 : ℕ) * b i ^ (2 : ℕ))
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma finCoeffInner_sub_smul_sub_smul_eq {n : ℕ}
    (a b : Fin n → ℝ) (t : ℝ) :
    finCoeffInner (fun i => a i - t * b i) (fun i => b i - t * a i) =
      (1 + t ^ (2 : ℕ)) * finCoeffInner a b -
        t * (finCoeffL2Sq a + finCoeffL2Sq b) := by
  unfold finCoeffInner finCoeffL2Sq
  trans ∑ i : Fin n,
      ((1 + t ^ (2 : ℕ)) * (a i * b i) - t * (a i ^ (2 : ℕ) + b i ^ (2 : ℕ)))
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp_rw [mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.mul_sum]

private lemma finCoeffInner_abs_le {n : ℕ} (a b : Fin n → ℝ) :
    |finCoeffInner a b| ≤
      Real.sqrt (finCoeffL2Sq a) * Real.sqrt (finCoeffL2Sq b) := by
  unfold finCoeffInner finCoeffL2Sq
  have hAbs : |∑ i : Fin n, a i * b i| ≤ ∑ i : Fin n, |a i| * |b i| := by
    calc |∑ i : Fin n, a i * b i| ≤ ∑ i : Fin n, |a i * b i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |a i| * |b i| := by
          exact Finset.sum_congr rfl fun i _ => abs_mul (a i) (b i)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => |b i|)
  have hCS' :
      (∑ i : Fin n, |a i| * |b i|) ^ (2 : ℕ) ≤
        (∑ i : Fin n, a i ^ (2 : ℕ)) * ∑ i : Fin n, b i ^ (2 : ℕ) := by
    simpa only [sq_abs] using hCS
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |a i| * |b i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha_nonneg : 0 ≤ ∑ i : Fin n, a i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb_nonneg : 0 ≤ ∑ i : Fin n, b i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsqrt_nonneg :
      0 ≤ Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)) *
        Real.sqrt (∑ i : Fin n, b i ^ (2 : ℕ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq :
      (∑ i : Fin n, |a i| * |b i|) ^ (2 : ℕ) ≤
        (Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)) *
          Real.sqrt (∑ i : Fin n, b i ^ (2 : ℕ))) ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt ha_nonneg, Real.sq_sqrt hb_nonneg]
    exact hCS'
  exact le_trans hAbs ((sq_le_sq₀ hsum_nonneg hsqrt_nonneg).1 hsq)

private lemma finCoeffInner_le_one_of_unit {n : ℕ} {a b : Fin n → ℝ}
    (ha : finCoeffL2Sq a = 1) (hb : finCoeffL2Sq b = 1) :
    finCoeffInner a b ≤ 1 := by
  have h := finCoeffInner_abs_le a b
  rw [ha, hb, Real.sqrt_one, mul_one] at h
  exact le_trans (le_abs_self _) h

private lemma finCoeffL2Sq_eq_zero_iff {n : ℕ} (a : Fin n → ℝ) :
    finCoeffL2Sq a = 0 ↔ ∀ i, a i = 0 := by
  constructor
  · intro h i
    have hzero :
        ∀ x ∈ (Finset.univ : Finset (Fin n)), a x ^ (2 : ℕ) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => sq_nonneg (a x))).mp (by simpa [finCoeffL2Sq] using h)
    have hi := hzero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro h
    unfold finCoeffL2Sq
    exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]

private lemma transform_parameter_properties {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let s := Real.sqrt (1 - ρ ^ (2 : ℕ))
    let t := ρ / (1 + s)
    0 ≤ t ∧ t ≤ 1 ∧ ρ * (1 + t ^ (2 : ℕ)) - 2 * t = 0 := by
  intro s t
  have hρsq_le : ρ ^ (2 : ℕ) ≤ 1 := by nlinarith [sq_nonneg (ρ - 1), hρ0, hρ1]
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact Real.sqrt_nonneg _
  have hs_sq : s ^ (2 : ℕ) = 1 - ρ ^ (2 : ℕ) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    linarith
  have hden_pos : 0 < 1 + s := by nlinarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg hρ0 hden_pos.le
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have horth : ρ * (1 + t ^ (2 : ℕ)) - 2 * t = 0 := by
    dsimp [t]
    field_simp [ne_of_gt hden_pos]
    nlinarith
  exact ⟨ht0, ht1, horth⟩

private lemma abs_abs_sub_abs_t_le_of_nonneg (x y t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    abs (abs (x - t * y) - abs (y - t * x)) ≤ (1 + t) * abs (x - y) := by
  rw [abs_le]
  constructor
  · calc -((1 + t) * |x - y|)
        ≤ -(|x - y| + t * (y - x)) := by
            have hdy : y - x ≤ |x - y| := by
              rw [abs_sub_comm]
              exact le_abs_self _
            nlinarith [ht0]
      _ = -(|x - y| + |(1 - t) * x| - (x - t * y)) := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg hx]
            ring
      _ ≤ |x - t * y| - |y - t * x| := by
            have htri : |y - t * x| ≤ |y - x| + |(1 - t) * x| := by
              calc |y - t * x| = |(y - x) + (1 - t) * x| := by ring_nf
                _ ≤ |y - x| + |(1 - t) * x| := abs_add_le _ _
            rw [abs_sub_comm y x] at htri
            have hle : x - t * y ≤ |x - t * y| := le_abs_self _
            linarith
  · calc |x - t * y| - |y - t * x|
        ≤ |x - y| + |(1 - t) * y| - |y - t * x| := by
            have htri : |x - t * y| ≤ |x - y| + |(1 - t) * y| := by
              calc |x - t * y| = |(x - y) + (1 - t) * y| := by ring_nf
                _ ≤ |x - y| + |(1 - t) * y| := abs_add_le _ _
            linarith
      _ ≤ |x - y| + |(1 - t) * y| - (y - t * x) := by
            have hle : y - t * x ≤ |y - t * x| := le_abs_self _
            linarith
      _ = |x - y| + t * (x - y) := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg hy]
            ring
      _ ≤ (1 + t) * |x - y| := by
            have hdx : x - y ≤ |x - y| := le_abs_self _
            nlinarith [ht0]

private lemma abs_abs_sub_abs_t_le (x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    abs (abs (x - t * y) - abs (y - t * x)) ≤
      (1 + t) * abs (abs x - abs y) := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simpa [abs_of_nonneg hx, abs_of_nonneg hy] using
        abs_abs_sub_abs_t_le_of_nonneg x y t hx hy ht0 ht1
    · have hy_nonpos : y ≤ 0 := le_of_not_ge hy
      have h1 : 0 ≤ x - t * y := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 hy_nonpos]
      have h2 : y - t * x ≤ 0 := by
        nlinarith [mul_nonneg ht0 hx]
      calc abs (abs (x - t * y) - abs (y - t * x))
          = abs ((1 - t) * (x + y)) := by
              rw [abs_of_nonneg h1, abs_of_nonpos h2]
              ring_nf
        _ = (1 - t) * abs (x + y) := by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]
        _ ≤ (1 + t) * abs (x + y) := by
              have hle : 1 - t ≤ 1 + t := by nlinarith [ht0]
              exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = (1 + t) * abs (abs x - abs y) := by
              rw [abs_of_nonneg hx, abs_of_nonpos hy_nonpos]
              ring_nf
  · have hx_nonpos : x ≤ 0 := le_of_not_ge hx
    by_cases hy : 0 ≤ y
    · have h1 : x - t * y ≤ 0 := by
        nlinarith [mul_nonneg ht0 hy]
      have h2 : 0 ≤ y - t * x := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 hx_nonpos]
      calc abs (abs (x - t * y) - abs (y - t * x))
          = abs (-(1 - t) * (x + y)) := by
              rw [abs_of_nonpos h1, abs_of_nonneg h2]
              ring_nf
        _ = (1 - t) * abs (x + y) := by
              rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht1)]
        _ ≤ (1 + t) * abs (x + y) := by
              have hle : 1 - t ≤ 1 + t := by nlinarith [ht0]
              exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = (1 + t) * abs (abs x - abs y) := by
              rw [abs_of_nonpos hx_nonpos, abs_of_nonneg hy]
              ring_nf
              rw [show -x - y = -(x + y) by ring, abs_neg]
    · have hy_nonpos : y ≤ 0 := le_of_not_ge hy
      have hpos := abs_abs_sub_abs_t_le_of_nonneg (-x) (-y) t
        (by nlinarith) (by nlinarith) ht0 ht1
      have hA : abs ((-x) - t * (-y)) = abs (x - t * y) := by
        rw [show (-x) - t * (-y) = -(x - t * y) by ring, abs_neg]
      have hB : abs ((-y) - t * (-x)) = abs (y - t * x) := by
        rw [show (-y) - t * (-x) = -(y - t * x) by ring, abs_neg]
      have hR : abs ((-x) - (-y)) = abs (abs x - abs y) := by
        rw [abs_of_nonpos hx_nonpos, abs_of_nonpos hy_nonpos]
      rw [hA, hB, hR] at hpos
      exact hpos

private lemma modulusDiff_sq_integrable {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    letI := qd.mΩ
    Integrable
      (fun ω => (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ)) qd.μ := by
  letI := qd.mΩ
  have hmajor :
      Integrable
        (fun ω => 2 * ((finLinComb qd a ω) ^ (2 : ℕ) +
          (finLinComb qd b ω) ^ (2 : ℕ))) qd.μ :=
    ((finLinComb_sq_integrable qd a).add (finLinComb_sq_integrable qd b)).const_mul 2
  refine hmajor.mono' ?_ ?_
  · have hma : Measurable (fun ω => abs (finLinComb qd a ω)) :=
      continuous_abs.measurable.comp (finLinComb_measurable qd a)
    have hmb : Measurable (fun ω => abs (finLinComb qd b ω)) :=
      continuous_abs.measurable.comp (finLinComb_measurable qd b)
    exact (hma.sub hmb).pow_const _ |>.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ω
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (finLinComb qd a ω), sq_abs (finLinComb qd b ω),
      sq_nonneg (abs (finLinComb qd a ω) + abs (finLinComb qd b ω))]

private lemma modulusDiffAbs_sq_integrable {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    letI := qd.mΩ
    Integrable
      (fun ω => abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ)) qd.μ := by
  letI := qd.mΩ
  convert modulusDiff_sq_integrable qd a b using 1
  ext ω
  rw [sq_abs]

private lemma finModulusGap_smul_smul_of_nonneg {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (r : ℝ) (hr : 0 ≤ r) (a b : Fin n → ℝ) :
    finModulusGap qd (fun i => r * a i) (fun i => r * b i) =
      r * finModulusGap qd a b := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm randL2Sq
  have hpoint : ∀ ω,
      abs (finLinComb qd (fun i => r * a i) ω) -
          abs (finLinComb qd (fun i => r * b i) ω) =
        r * (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) := by
    intro ω
    rw [show finLinComb qd (fun i => r * a i) ω = r * finLinComb qd a ω by
        simpa using congrFun (finLinComb_smul qd r a) ω]
    rw [show finLinComb qd (fun i => r * b i) ω = r * finLinComb qd b ω by
        simpa using congrFun (finLinComb_smul qd r b) ω]
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    ring
  simp_rw [hpoint]
  have hsq : ∀ ω,
      abs (r * (abs (finLinComb qd a ω) - abs (finLinComb qd b ω))) ^ (2 : ℕ) =
        r ^ (2 : ℕ) *
          abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) := by
    intro ω
    rw [abs_mul, mul_pow, sq_abs]
  simp_rw [hsq]
  rw [integral_const_mul]
  have hIntNonneg :
      0 ≤ ∫ ω,
        abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) ∂qd.μ :=
    integral_nonneg fun ω => sq_nonneg _
  rw [Real.sqrt_mul (sq_nonneg r)]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

private lemma finModulusGap_le_mul_of_pointwise {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b c d : Fin n → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hpoint : ∀ ω,
      abs (abs (finLinComb qd c ω) - abs (finLinComb qd d ω)) ≤
        k * abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω))) :
    finModulusGap qd c d ≤ k * finModulusGap qd a b := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm randL2Sq
  have hIntNonneg :
      0 ≤ ∫ ω,
        abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) ∂qd.μ :=
    integral_nonneg fun ω => sq_nonneg _
  have hle :
      ∫ ω,
          abs (abs (finLinComb qd c ω) - abs (finLinComb qd d ω)) ^ (2 : ℕ) ∂qd.μ
        ≤
      ∫ ω,
          k ^ (2 : ℕ) *
            abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) ∂qd.μ := by
    apply integral_mono
    · exact modulusDiffAbs_sq_integrable qd c d
    · exact (modulusDiffAbs_sq_integrable qd a b).const_mul _
    · intro ω
      have h := hpoint ω
      have hright_nonneg :
          0 ≤ k * abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) :=
        mul_nonneg hk (abs_nonneg _)
      have hsquare := (sq_le_sq₀ (abs_nonneg _) hright_nonneg).2 h
      calc abs (abs (finLinComb qd c ω) - abs (finLinComb qd d ω)) ^ (2 : ℕ)
          ≤ (k * abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω))) ^ (2 : ℕ) :=
            hsquare
        _ = k ^ (2 : ℕ) *
              abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) := by
            ring
  calc Real.sqrt
        (∫ ω,
          abs (abs (finLinComb qd c ω) - abs (finLinComb qd d ω)) ^ (2 : ℕ) ∂qd.μ)
      ≤ Real.sqrt
        (∫ ω,
          k ^ (2 : ℕ) *
            abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) ∂qd.μ) :=
        Real.sqrt_le_sqrt hle
    _ = k * Real.sqrt
        (∫ ω,
          abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) ∂qd.μ) := by
        rw [integral_const_mul]
        rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs, abs_of_nonneg hk]

private def modulusCorr {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) : ℝ :=
  letI := qd.mΩ
  ∫ ω, abs (finLinComb qd a ω) * abs (finLinComb qd b ω) ∂qd.μ

private lemma modulusCorr_integrable {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    letI := qd.mΩ
    Integrable
      (fun ω => abs (finLinComb qd a ω) * abs (finLinComb qd b ω)) qd.μ := by
  letI := qd.mΩ
  have hmajor :
      Integrable
        (fun ω => (finLinComb qd a ω) ^ (2 : ℕ) +
          (finLinComb qd b ω) ^ (2 : ℕ)) qd.μ :=
    (finLinComb_sq_integrable qd a).add (finLinComb_sq_integrable qd b)
  refine hmajor.mono' ?_ ?_
  · have hma : Measurable (fun ω => abs (finLinComb qd a ω)) :=
      continuous_abs.measurable.comp (finLinComb_measurable qd a)
    have hmb : Measurable (fun ω => abs (finLinComb qd b ω)) :=
      continuous_abs.measurable.comp (finLinComb_measurable qd b)
    exact (hma.mul hmb).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ω
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    nlinarith [sq_abs (finLinComb qd a ω), sq_abs (finLinComb qd b ω),
      sq_nonneg (abs (finLinComb qd a ω) - abs (finLinComb qd b ω))]

private lemma finModulusGap_sq_eq_corr {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    finModulusGap qd a b ^ (2 : ℕ) =
      finCoeffL2Sq a + finCoeffL2Sq b - 2 * modulusCorr qd a b := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm randL2Sq modulusCorr
  rw [Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  have h_expand : ∀ ω,
      abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω)) ^ (2 : ℕ) =
        (finLinComb qd a ω) ^ (2 : ℕ) +
          (finLinComb qd b ω) ^ (2 : ℕ) -
            2 * (abs (finLinComb qd a ω) * abs (finLinComb qd b ω)) := by
    intro ω
    rw [sq_abs (abs (finLinComb qd a ω) - abs (finLinComb qd b ω))]
    nlinarith [sq_abs (finLinComb qd a ω), sq_abs (finLinComb qd b ω)]
  simp_rw [h_expand]
  have hsum_int :
      Integrable
        (fun ω => (finLinComb qd a ω) ^ (2 : ℕ) +
          (finLinComb qd b ω) ^ (2 : ℕ)) qd.μ :=
    (finLinComb_sq_integrable qd a).add (finLinComb_sq_integrable qd b)
  rw [integral_sub hsum_int ((modulusCorr_integrable qd a b).const_mul 2)]
  rw [integral_add (finLinComb_sq_integrable qd a) (finLinComb_sq_integrable qd b)]
  rw [integral_const_mul]
  have hAeq : ∫ ω, (finLinComb qd a ω) ^ (2 : ℕ) ∂qd.μ = finCoeffL2Sq a := by
    have h := randL2Sq_finLinComb_eq qd a
    unfold randL2Sq at h
    simp_rw [sq_abs] at h
    exact h
  have hBeq : ∫ ω, (finLinComb qd b ω) ^ (2 : ℕ) ∂qd.μ = finCoeffL2Sq b := by
    have h := randL2Sq_finLinComb_eq qd b
    unfold randL2Sq at h
    simp_rw [sq_abs] at h
    exact h
  rw [hAeq, hBeq]

private lemma modulusCorr_smul_smul_of_nonneg {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (a b : Fin n → ℝ) :
    modulusCorr qd (fun i => r * a i) (fun i => s * b i) =
      r * s * modulusCorr qd a b := by
  letI := qd.mΩ
  unfold modulusCorr
  have hpoint : ∀ ω,
      abs (finLinComb qd (fun i => r * a i) ω) *
          abs (finLinComb qd (fun i => s * b i) ω) =
        r * s * (abs (finLinComb qd a ω) * abs (finLinComb qd b ω)) := by
    intro ω
    rw [show finLinComb qd (fun i => r * a i) ω = r * finLinComb qd a ω by
        simpa using congrFun (finLinComb_smul qd r a) ω]
    rw [show finLinComb qd (fun i => s * b i) ω = s * finLinComb qd b ω by
        simpa using congrFun (finLinComb_smul qd s b) ω]
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]

private lemma min_add_mul {x y base k : ℝ} (hk : 0 ≤ k) :
    min (base + k * x) (base + k * y) = base + k * min x y := by
  by_cases hxy : x ≤ y
  · have hleft : base + k * x ≤ base + k * y := by nlinarith
    rw [min_eq_left hleft, min_eq_left hxy]
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hright : base + k * y ≤ base + k * x := by nlinarith
    rw [min_eq_right hright, min_eq_right hyx]

private lemma finPhaseDistance_sq_smul_unit {n : ℕ}
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (u v : Fin n → ℝ)
    (huNorm : finCoeffL2Sq u = 1) (hvNorm : finCoeffL2Sq v = 1) :
    finPhaseDistance (fun i => α * u i) (fun i => β * v i) ^ (2 : ℕ) =
      (α - β) ^ (2 : ℕ) + α * β * finPhaseDistance u v ^ (2 : ℕ) := by
  have hk : 0 ≤ α * β := mul_nonneg hα hβ
  rw [finPhaseDistance_sq_eq, finPhaseDistance_sq_eq]
  have hminus :
      finCoeffL2Sq (fun i => α * u i - β * v i) =
        (α - β) ^ (2 : ℕ) + α * β * finCoeffL2Sq (fun i => u i - v i) := by
    rw [finCoeffL2Sq_sub_eq, finCoeffL2Sq_sub_eq]
    rw [finCoeffL2Sq_smul, finCoeffL2Sq_smul, finCoeffInner_smul_left,
      finCoeffInner_smul_right, huNorm, hvNorm]
    ring
  have hplus :
      finCoeffL2Sq (fun i => α * u i + β * v i) =
        (α - β) ^ (2 : ℕ) + α * β * finCoeffL2Sq (fun i => u i + v i) := by
    rw [finCoeffL2Sq_add_eq, finCoeffL2Sq_add_eq]
    rw [finCoeffL2Sq_smul, finCoeffL2Sq_smul, finCoeffInner_smul_left,
      finCoeffInner_smul_right, huNorm, hvNorm]
    ring
  rw [hminus, hplus, min_add_mul hk]

private lemma finModulusGap_sq_smul_unit {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u v : Fin n → ℝ)
    (huNorm : finCoeffL2Sq u = 1) (hvNorm : finCoeffL2Sq v = 1) :
    finModulusGap qd (fun i => α * u i) (fun i => β * v i) ^ (2 : ℕ) =
      (α - β) ^ (2 : ℕ) + α * β * finModulusGap qd u v ^ (2 : ℕ) := by
  rw [finModulusGap_sq_eq_corr, finModulusGap_sq_eq_corr]
  rw [finCoeffL2Sq_smul, finCoeffL2Sq_smul, huNorm, hvNorm]
  rw [modulusCorr_smul_smul_of_nonneg qd α β hα hβ u v]
  ring

private theorem stable_modulus_lower_bound_unit_inner_nonneg {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ)
    (hA : 0 < A) (hB : B < 1)
    (haNorm : finCoeffL2Sq a = 1)
    (hbNorm : finCoeffL2Sq b = 1)
    (hInnerNonneg : 0 ≤ finCoeffInner a b) :
    cStable A B * finCoeffL2Norm (fun i => a i - b i) ≤ finModulusGap qd a b := by
  let ρ := finCoeffInner a b
  have hρ0 : 0 ≤ ρ := hInnerNonneg
  have hρ1 : ρ ≤ 1 := finCoeffInner_le_one_of_unit haNorm hbNorm
  by_cases hdist_zero : finCoeffL2Norm (fun i => a i - b i) = 0
  · rw [hdist_zero, mul_zero]
    exact finModulusGap_nonneg qd a b
  let s := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let t := ρ / (1 + s)
  have htProps := transform_parameter_properties hρ0 hρ1
  have ht0 : 0 ≤ t := by simpa [s, t] using htProps.1
  have ht1 : t ≤ 1 := by simpa [s, t] using htProps.2.1
  have hOrthScalar : ρ * (1 + t ^ (2 : ℕ)) - 2 * t = 0 := by
    simpa [s, t] using htProps.2.2
  set F : Fin n → ℝ := fun i => a i - t * b i
  set G : Fin n → ℝ := fun i => b i - t * a i
  have hF_sq : finCoeffL2Sq F = 1 - 2 * t * ρ + t ^ (2 : ℕ) := by
    simp [F, finCoeffL2Sq_sub_smul_eq, haNorm, hbNorm, ρ]
  have hG_sq : finCoeffL2Sq G = 1 - 2 * t * ρ + t ^ (2 : ℕ) := by
    rw [show G = fun i => b i - t * a i from rfl]
    rw [finCoeffL2Sq_sub_smul_eq, hbNorm, haNorm]
    have hsym : finCoeffInner b a = ρ := by
      unfold ρ finCoeffInner
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsym]
    ring
  have hFG_inner : finCoeffInner F G = 0 := by
    rw [show F = fun i => a i - t * b i from rfl,
      show G = fun i => b i - t * a i from rfl]
    rw [finCoeffInner_sub_smul_sub_smul_eq, haNorm, hbNorm]
    change (1 + t ^ (2 : ℕ)) * ρ - t * (1 + 1) = 0
    nlinarith [hOrthScalar]
  let r := finCoeffL2Norm F
  have hr_sq : r ^ (2 : ℕ) = finCoeffL2Sq F := by
    unfold r finCoeffL2Norm
    rw [Real.sq_sqrt (finCoeffL2Sq_nonneg F)]
  have hdist_sq : finCoeffL2Norm (fun i => a i - b i) ^ (2 : ℕ) =
      finCoeffL2Sq (fun i => a i - b i) := by
    unfold finCoeffL2Norm
    rw [Real.sq_sqrt (finCoeffL2Sq_nonneg _)]
  have hdiff_sq :
      finCoeffL2Sq (fun i => F i - G i) =
        (1 + t) ^ (2 : ℕ) * finCoeffL2Sq (fun i => a i - b i) := by
    rw [show (fun i => F i - G i) = fun i => (1 + t) * (a i - b i) by
      ext i; simp [F, G]; ring]
    exact finCoeffL2Sq_smul (1 + t) (fun i => a i - b i)
  have hdiff_sq_orth :
      finCoeffL2Sq (fun i => F i - G i) = 2 * r ^ (2 : ℕ) := by
    rw [finCoeffL2Sq_sub_eq, hFG_inner, hF_sq, hG_sq, hr_sq, hF_sq]
    ring
  have hden_pos : 0 < 1 + t := by nlinarith [ht0]
  have hr_pos : 0 < r := by
    by_contra hr_nonpos
    have hr_zero : r = 0 :=
      le_antisymm (le_of_not_gt hr_nonpos) (by unfold r finCoeffL2Norm; positivity)
    have hsq_zero : finCoeffL2Sq (fun i => a i - b i) = 0 := by
      have hmain : (1 + t) ^ (2 : ℕ) * finCoeffL2Sq (fun i => a i - b i) = 0 := by
        rw [← hdiff_sq, hdiff_sq_orth, hr_zero]
        ring
      have hpos : 0 < (1 + t) ^ (2 : ℕ) := sq_pos_of_pos hden_pos
      exact (mul_eq_zero.mp hmain).resolve_left (ne_of_gt hpos)
    have : finCoeffL2Norm (fun i => a i - b i) = 0 := by
      unfold finCoeffL2Norm
      rw [hsq_zero, Real.sqrt_zero]
    exact hdist_zero this
  set U : Fin n → ℝ := fun i => (1 / r) * F i
  set V : Fin n → ℝ := fun i => (1 / r) * G i
  have hU_norm : finCoeffL2Sq U = 1 := by
    have hF_ne : finCoeffL2Sq F ≠ 0 := by
      rw [← hr_sq]
      exact pow_ne_zero _ (ne_of_gt hr_pos)
    rw [show U = fun i => (1 / r) * F i from rfl, finCoeffL2Sq_smul, one_div,
      inv_pow, hr_sq]
    field_simp [ne_of_gt hr_pos, hF_ne]
  have hV_norm : finCoeffL2Sq V = 1 := by
    have hF_ne : finCoeffL2Sq F ≠ 0 := by
      rw [← hr_sq]
      exact pow_ne_zero _ (ne_of_gt hr_pos)
    rw [show V = fun i => (1 / r) * G i from rfl, finCoeffL2Sq_smul, one_div,
      inv_pow]
    rw [hG_sq, ← hF_sq, ← hr_sq]
    field_simp [ne_of_gt hr_pos, hF_ne]
  have hUV_inner : finCoeffInner U V = 0 := by
    rw [show U = fun i => (1 / r) * F i from rfl,
      show V = fun i => (1 / r) * G i from rfl]
    rw [finCoeffInner_smul_left, finCoeffInner_smul_right, hFG_inner]
    ring
  have hOrth := orthogonal_modulus_lower_bound qd U V hA hB hU_norm hV_norm hUV_inner
  have hScale :
      finModulusGap qd U V = (1 / r) * finModulusGap qd F G := by
    rw [show U = fun i => (1 / r) * F i from rfl,
      show V = fun i => (1 / r) * G i from rfl]
    exact finModulusGap_smul_smul_of_nonneg qd (1 / r) (by positivity) F G
  have hFG_le :
      finModulusGap qd F G ≤ (1 + t) * finModulusGap qd a b := by
    apply finModulusGap_le_mul_of_pointwise qd a b F G (1 + t) (by positivity)
    intro ω
    have hFω : finLinComb qd F ω =
        finLinComb qd a ω - t * finLinComb qd b ω := by
      simp [F, finLinComb, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hGω : finLinComb qd G ω =
        finLinComb qd b ω - t * finLinComb qd a ω := by
      simp [G, finLinComb, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hFω, hGω]
    exact abs_abs_sub_abs_t_le (finLinComb qd a ω) (finLinComb qd b ω) t ht0 ht1
  have hdist_le : finCoeffL2Norm (fun i => a i - b i) ≤ 2 * r / (1 + t) := by
    have hD_nonneg : 0 ≤ finCoeffL2Norm (fun i => a i - b i) := by
      unfold finCoeffL2Norm; positivity
    have hR_nonneg : 0 ≤ r := le_of_lt hr_pos
    have hsquares :
        ((1 + t) * finCoeffL2Norm (fun i => a i - b i)) ^ (2 : ℕ) =
          2 * r ^ (2 : ℕ) := by
      rw [mul_pow, hdist_sq, ← hdiff_sq, hdiff_sq_orth]
    have hsq_le :
        ((1 + t) * finCoeffL2Norm (fun i => a i - b i)) ^ (2 : ℕ) ≤
          (2 * r) ^ (2 : ℕ) := by
      rw [hsquares]
      nlinarith [sq_nonneg r]
    have hmul_le : (1 + t) * finCoeffL2Norm (fun i => a i - b i) ≤ 2 * r :=
      (sq_le_sq₀ (mul_nonneg hden_pos.le hD_nonneg)
        (mul_nonneg (by norm_num) hR_nonneg)).1 hsq_le
    rw [le_div_iff₀ hden_pos]
    nlinarith [hmul_le]
  have hcOrth_nonneg : 0 ≤ cOrth A B := by
    unfold cOrth cCross cLine dStar K
    positivity
  have hCombined : cOrth A B * r ≤ (1 + t) * finModulusGap qd a b := by
    have hOrth' : cOrth A B ≤ (1 / r) * finModulusGap qd F G := by
      simpa [hScale] using hOrth
    have hmul : cOrth A B * r ≤ finModulusGap qd F G := by
      rw [one_div_mul_eq_div] at hOrth'
      exact (le_div_iff₀ hr_pos).mp hOrth'
    exact le_trans hmul hFG_le
  unfold cStable
  calc (1 / 2 * cOrth A B) * finCoeffL2Norm (fun i => a i - b i)
      ≤ (1 / 2 * cOrth A B) * (2 * r / (1 + t)) := by
          apply mul_le_mul_of_nonneg_left hdist_le
          nlinarith [hcOrth_nonneg]
    _ = cOrth A B * r / (1 + t) := by ring
    _ ≤ finModulusGap qd a b := by
          rw [div_le_iff₀ hden_pos]
          simpa [mul_comm, mul_left_comm, mul_assoc] using hCombined

private lemma cStable_nonneg (A B : ℝ) :
    0 ≤ cStable A B := by
  unfold cStable cOrth cCross cLine dStar K
  positivity

private lemma cStable_le_one {A B : ℝ} (hA : 0 < A) (hA1 : A < 1) :
    cStable A B ≤ 1 := by
  have hA8 : A ^ (8 : ℕ) ≤ 1 := by
    exact pow_le_one₀ hA.le hA1.le
  have hCross : cCross A ≤ 1 := by
    unfold cCross
    have hden : (0 : ℝ) < (2 : ℝ) ^ (57 : ℕ) := by positivity
    calc A ^ (8 : ℕ) / (2 : ℝ) ^ (57 : ℕ)
        ≤ 1 / (2 : ℝ) ^ (57 : ℕ) := by
          exact div_le_div_of_nonneg_right hA8 hden.le
      _ ≤ 1 := by
          rw [div_le_iff₀ hden]
          nlinarith
  unfold cStable cOrth
  have hmin : min (cCross A) (cLine A B) ≤ cCross A := min_le_left _ _
  nlinarith

private lemma finLinComb_eq_zero_of_coeff_zero {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) {a : Fin n → ℝ} (ha : ∀ i, a i = 0) :
    finLinComb qd a = fun _ => 0 := by
  ext ω
  unfold finLinComb
  exact Finset.sum_eq_zero fun i _ => by rw [ha i, zero_mul]

private lemma finModulusGap_zero_left {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) {a b : Fin n → ℝ} (ha : ∀ i, a i = 0) :
    finModulusGap qd a b = finCoeffL2Norm b := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm randL2Sq finCoeffL2Norm
  have hlin := finLinComb_eq_zero_of_coeff_zero qd ha
  have hInt :
      ∫ ω,
          abs ((fun ω => abs (finLinComb qd a ω) -
            abs (finLinComb qd b ω)) ω) ^ (2 : ℕ) ∂qd.μ =
        ∫ ω, abs (finLinComb qd b ω) ^ (2 : ℕ) ∂qd.μ := by
    congr 1
    ext ω
    simp [show finLinComb qd a ω = 0 by simpa using congrFun hlin ω]
  rw [hInt]
  exact congrArg Real.sqrt (randL2Sq_finLinComb_eq qd b)

private lemma finModulusGap_zero_right {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) {a b : Fin n → ℝ} (hb : ∀ i, b i = 0) :
    finModulusGap qd a b = finCoeffL2Norm a := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm randL2Sq finCoeffL2Norm
  have hlin := finLinComb_eq_zero_of_coeff_zero qd hb
  have hInt :
      ∫ ω,
          abs ((fun ω => abs (finLinComb qd a ω) -
            abs (finLinComb qd b ω)) ω) ^ (2 : ℕ) ∂qd.μ =
        ∫ ω, abs (finLinComb qd a ω) ^ (2 : ℕ) ∂qd.μ := by
    congr 1
    ext ω
    simp [show finLinComb qd b ω = 0 by simpa using congrFun hlin ω]
  rw [hInt]
  exact congrArg Real.sqrt (randL2Sq_finLinComb_eq qd a)

private lemma finPhaseDistance_zero_left_le {n : ℕ}
    {a b : Fin n → ℝ} (ha : ∀ i, a i = 0) :
    finPhaseDistance a b ≤ finCoeffL2Norm b := by
  unfold finPhaseDistance finCoeffL2Norm finCoeffL2Sq
  calc min (Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)))
        (Real.sqrt (∑ i, (a i + b i) ^ (2 : ℕ)))
      ≤ Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)) := min_le_left _ _
    _ = Real.sqrt (∑ i, b i ^ (2 : ℕ)) := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [ha i]; ring

private lemma finPhaseDistance_zero_right_le {n : ℕ}
    {a b : Fin n → ℝ} (hb : ∀ i, b i = 0) :
    finPhaseDistance a b ≤ finCoeffL2Norm a := by
  unfold finPhaseDistance finCoeffL2Norm finCoeffL2Sq
  calc min (Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)))
        (Real.sqrt (∑ i, (a i + b i) ^ (2 : ℕ)))
      ≤ Real.sqrt (∑ i, (a i - b i) ^ (2 : ℕ)) := min_le_left _ _
    _ = Real.sqrt (∑ i, a i ^ (2 : ℕ)) := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hb i]; ring

private lemma neg_finModulusGap_right {A B : ℝ} {n : ℕ}
    (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    finModulusGap qd a (fun i => -b i) = finModulusGap qd a b := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm randL2Sq
  congr 2
  ext ω
  have hlin : finLinComb qd (fun i => -b i) ω = -finLinComb qd b ω := by
    simp only [finLinComb, neg_mul, Finset.sum_neg_distrib]
  simp [hlin]

private lemma neg_finPhaseDistance_right {n : ℕ} (a b : Fin n → ℝ) :
    finPhaseDistance a (fun i => -b i) = finPhaseDistance a b := by
  unfold finPhaseDistance
  have hsub :
      (∑ i : Fin n, (a i - -b i) ^ (2 : ℕ)) =
        ∑ i : Fin n, (a i + b i) ^ (2 : ℕ) := by
    exact Finset.sum_congr rfl fun i _ => by ring
  have hadd :
      (∑ i : Fin n, (a i + -b i) ^ (2 : ℕ)) =
        ∑ i : Fin n, (a i - b i) ^ (2 : ℕ) := by
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, hadd, min_comm]

private theorem stable_modulus_lower_bound_unit {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ)
    (hA : 0 < A) (hB : B < 1)
    (haNorm : finCoeffL2Sq a = 1)
    (hbNorm : finCoeffL2Sq b = 1) :
    cStable A B * finPhaseDistance a b ≤ finModulusGap qd a b := by
  by_cases hInner : 0 ≤ finCoeffInner a b
  · have hmain :=
      stable_modulus_lower_bound_unit_inner_nonneg qd a b hA hB haNorm hbNorm hInner
    have hphase_le :
        finPhaseDistance a b ≤ finCoeffL2Norm (fun i => a i - b i) := by
      unfold finPhaseDistance finCoeffL2Norm
      exact min_le_left _ _
    exact le_trans
      (mul_le_mul_of_nonneg_left hphase_le (cStable_nonneg A B))
      hmain
  · have hInnerNeg : 0 ≤ finCoeffInner a (fun i => -b i) := by
      unfold finCoeffInner at hInner ⊢
      simp only [mul_neg, Finset.sum_neg_distrib]
      exact neg_nonneg.mpr (le_of_not_ge hInner)
    have hbNegNorm : finCoeffL2Sq (fun i => -b i) = 1 := by
      simpa [finCoeffL2Sq] using hbNorm
    have hmain :=
      stable_modulus_lower_bound_unit_inner_nonneg qd a (fun i => -b i)
        hA hB haNorm hbNegNorm hInnerNeg
    have hphase_le :
        finPhaseDistance a b ≤ finCoeffL2Norm (fun i => a i - -b i) := by
      rw [← neg_finPhaseDistance_right a b]
      unfold finPhaseDistance finCoeffL2Norm
      exact min_le_left _ _
    have hmain' :
        cStable A B * finCoeffL2Norm (fun i => a i - -b i) ≤ finModulusGap qd a b := by
      simpa [neg_finModulusGap_right qd a b] using hmain
    exact le_trans
      (mul_le_mul_of_nonneg_left hphase_le (cStable_nonneg A B))
      hmain'

/-- Stable phase retrieval for arbitrary finite coefficient vectors, modulo the real phase
ambiguity. This is the additive layer on top of the orthogonal theorem. -/
theorem stable_modulus_lower_bound {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ)
    (hA : 0 < A) (hB : B < 1) :
    cStable A B * finPhaseDistance a b ≤ finModulusGap qd a b := by
  let α := finCoeffL2Norm a
  let β := finCoeffL2Norm b
  have hα_nonneg : 0 ≤ α := by unfold α finCoeffL2Norm; positivity
  have hβ_nonneg : 0 ≤ β := by unfold β finCoeffL2Norm; positivity
  by_cases hα_zero : α = 0
  · have ha_sq_zero : finCoeffL2Sq a = 0 := by
      have hα_sq : α ^ (2 : ℕ) = finCoeffL2Sq a := by
        unfold α finCoeffL2Norm
        rw [Real.sq_sqrt (finCoeffL2Sq_nonneg a)]
      rw [← hα_sq, hα_zero]
      ring
    have ha_zero : ∀ i, a i = 0 := (finCoeffL2Sq_eq_zero_iff a).mp ha_sq_zero
    rw [finModulusGap_zero_left qd ha_zero]
    calc cStable A B * finPhaseDistance a b
        ≤ 1 * finPhaseDistance a b := by
          exact mul_le_mul_of_nonneg_right
            (cStable_le_one hA qd.A_lt_one) (finPhaseDistance_nonneg a b)
      _ = finPhaseDistance a b := by ring
      _ ≤ finCoeffL2Norm b := finPhaseDistance_zero_left_le ha_zero
  by_cases hβ_zero : β = 0
  · have hb_sq_zero : finCoeffL2Sq b = 0 := by
      have hβ_sq : β ^ (2 : ℕ) = finCoeffL2Sq b := by
        unfold β finCoeffL2Norm
        rw [Real.sq_sqrt (finCoeffL2Sq_nonneg b)]
      rw [← hβ_sq, hβ_zero]
      ring
    have hb_zero : ∀ i, b i = 0 := (finCoeffL2Sq_eq_zero_iff b).mp hb_sq_zero
    rw [finModulusGap_zero_right qd hb_zero]
    calc cStable A B * finPhaseDistance a b
        ≤ 1 * finPhaseDistance a b := by
          exact mul_le_mul_of_nonneg_right
            (cStable_le_one hA qd.A_lt_one) (finPhaseDistance_nonneg a b)
      _ = finPhaseDistance a b := by ring
      _ ≤ finCoeffL2Norm a := finPhaseDistance_zero_right_le hb_zero
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (by intro h; exact hα_zero h.symm)
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg (by intro h; exact hβ_zero h.symm)
  let u : Fin n → ℝ := fun i => (1 / α) * a i
  let v : Fin n → ℝ := fun i => (1 / β) * b i
  have huNorm : finCoeffL2Sq u = 1 := by
    have hα_sq : α ^ (2 : ℕ) = finCoeffL2Sq a := by
      unfold α finCoeffL2Norm
      rw [Real.sq_sqrt (finCoeffL2Sq_nonneg a)]
    rw [show u = fun i => (1 / α) * a i from rfl, finCoeffL2Sq_smul, ← hα_sq]
    field_simp [ne_of_gt hα_pos]
  have hvNorm : finCoeffL2Sq v = 1 := by
    have hβ_sq : β ^ (2 : ℕ) = finCoeffL2Sq b := by
      unfold β finCoeffL2Norm
      rw [Real.sq_sqrt (finCoeffL2Sq_nonneg b)]
    rw [show v = fun i => (1 / β) * b i from rfl, finCoeffL2Sq_smul, ← hβ_sq]
    field_simp [ne_of_gt hβ_pos]
  have ha_repr : (fun i => α * u i) = a := by
    ext i
    dsimp [u]
    field_simp [ne_of_gt hα_pos]
  have hb_repr : (fun i => β * v i) = b := by
    ext i
    dsimp [v]
    field_simp [ne_of_gt hβ_pos]
  have hPhaseSq :
      finPhaseDistance a b ^ (2 : ℕ) =
        (α - β) ^ (2 : ℕ) + α * β * finPhaseDistance u v ^ (2 : ℕ) := by
    rw [← ha_repr, ← hb_repr]
    exact finPhaseDistance_sq_smul_unit α β hα_nonneg hβ_nonneg u v huNorm hvNorm
  have hGapSq :
      finModulusGap qd a b ^ (2 : ℕ) =
        (α - β) ^ (2 : ℕ) + α * β * finModulusGap qd u v ^ (2 : ℕ) := by
    rw [← ha_repr, ← hb_repr]
    exact finModulusGap_sq_smul_unit qd α β hα_nonneg hβ_nonneg u v huNorm hvNorm
  have hUnit := stable_modulus_lower_bound_unit qd u v hA hB huNorm hvNorm
  have hc_nonneg : 0 ≤ cStable A B := cStable_nonneg A B
  have hc_le_one : cStable A B ≤ 1 := cStable_le_one hA qd.A_lt_one
  have hUnitSq :
      cStable A B ^ (2 : ℕ) * finPhaseDistance u v ^ (2 : ℕ) ≤
        finModulusGap qd u v ^ (2 : ℕ) := by
    have hsq := (sq_le_sq₀
      (mul_nonneg hc_nonneg (finPhaseDistance_nonneg u v))
      (finModulusGap_nonneg qd u v)).2 hUnit
    simpa [mul_pow] using hsq
  have hStableSq :
      (cStable A B * finPhaseDistance a b) ^ (2 : ℕ) ≤
        finModulusGap qd a b ^ (2 : ℕ) := by
    rw [mul_pow, hPhaseSq, hGapSq]
    have hcSq_le_one : cStable A B ^ (2 : ℕ) ≤ 1 := by
      nlinarith [sq_nonneg (cStable A B - 1)]
    nlinarith [hUnitSq, hcSq_le_one, sq_nonneg (α - β),
      mul_nonneg hα_nonneg hβ_nonneg, sq_nonneg (finPhaseDistance u v)]
  exact (sq_le_sq₀
    (mul_nonneg hc_nonneg (finPhaseDistance_nonneg a b))
    (finModulusGap_nonneg qd a b)).1 hStableSq

end QuantitativePR
