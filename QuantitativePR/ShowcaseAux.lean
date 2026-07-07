import QuantitativePR.Main.PhaseReduction
import Mathlib.Probability.Notation

noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePR
open scoped BigOperators

private lemma cStable_le_one_of_le {A B : ℝ} (hA : 0 < A) (hA_le_one : A ≤ 1) :
    cStable A B ≤ 1 := by
  have hA8 : A ^ (8 : ℕ) ≤ 1 := pow_le_one₀ hA.le hA_le_one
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

private lemma scalar_phase_abs (x y : ℝ) :
    min (abs (x - y)) (abs (x + y)) = abs (abs x - abs y) := by
  by_cases hxy : 0 ≤ x * y
  · have hprod : abs x * abs y = x * y := by
      rw [← abs_mul, abs_of_nonneg hxy]
    have hsq : abs (abs x - abs y) ^ (2 : ℕ) = abs (x - y) ^ (2 : ℕ) := by
      nlinarith [sq_abs x, sq_abs y, sq_abs (abs x - abs y),
        sq_abs (x - y), hprod]
    have heq : abs (abs x - abs y) = abs (x - y) := by
      simpa using
        ((sq_eq_sq_iff_abs_eq_abs
          (abs (abs x - abs y)) (abs (x - y))).mp hsq)
    have hle_sq : abs (x - y) ^ (2 : ℕ) ≤ abs (x + y) ^ (2 : ℕ) := by
      nlinarith [sq_abs (x - y), sq_abs (x + y), hxy]
    have hle : abs (x - y) ≤ abs (x + y) :=
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).1 hle_sq
    rw [min_eq_left hle, heq]
  · have hxy_nonpos : x * y ≤ 0 := le_of_not_ge hxy
    have hprod : abs x * abs y = -(x * y) := by
      rw [← abs_mul, abs_of_nonpos hxy_nonpos]
    have hsq : abs (abs x - abs y) ^ (2 : ℕ) = abs (x + y) ^ (2 : ℕ) := by
      nlinarith [sq_abs x, sq_abs y, sq_abs (abs x - abs y),
        sq_abs (x + y), hprod]
    have heq : abs (abs x - abs y) = abs (x + y) := by
      simpa using
        ((sq_eq_sq_iff_abs_eq_abs
          (abs (abs x - abs y)) (abs (x + y))).mp hsq)
    have hle_sq : abs (x + y) ^ (2 : ℕ) ≤ abs (x - y) ^ (2 : ℕ) := by
      nlinarith [sq_abs (x - y), sq_abs (x + y), hxy_nonpos]
    have hle : abs (x + y) ≤ abs (x - y) :=
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).1 hle_sq
    rw [min_eq_right hle, heq]

private lemma cleanTerm_nonneg {A B : ℝ} (hA : 0 < A) (hB : B < 1) :
    0 ≤ min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) := by
  exact le_min (pow_nonneg hA.le _) (mul_nonneg (pow_nonneg hA.le _) (sub_nonneg.mpr hB.le))

private lemma cleanTerm_le_A8 {A B : ℝ} (hA : 0 < A) (hA_le_one : A ≤ 1) :
    min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) ≤ A ^ (8 : ℕ) := by
  calc min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B))
      ≤ A ^ (10 : ℕ) := min_le_left _ _
    _ ≤ A ^ (8 : ℕ) := by
      have hA2 : A ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hA.le hA_le_one
      rw [show A ^ (10 : ℕ) = A ^ (8 : ℕ) * A ^ (2 : ℕ) by ring]
      exact mul_le_of_le_one_right (pow_nonneg hA.le _) hA2

private lemma dStar_le_clean_bound {A : ℝ} (hA : 0 < A) (hA_le_one : A ≤ 1) :
    dStar A ≤ (2 : ℝ) ^ (42 : ℕ) / A ^ (6 : ℕ) := by
  have hA6_pos : 0 < A ^ (6 : ℕ) := by positivity
  have hA6_le : A ^ (6 : ℕ) ≤ 1 := pow_le_one₀ hA.le hA_le_one
  have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ) := by
    rw [le_div_iff₀ hA6_pos]
    nlinarith
  unfold dStar
  calc 2 + (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ)
      ≤ (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ) +
        (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ) := by linarith
    _ = (2 : ℝ) ^ (42 : ℕ) / A ^ (6 : ℕ) := by norm_num; ring

private lemma clean_left_le_cLine_branch {A : ℝ} (hA : 0 < A) (hA_le_one : A ≤ 1) :
    A ^ (10 : ℕ) / (2 : ℝ) ^ (60 : ℕ) ≤
      A ^ (2 : ℕ) / ((2 : ℝ) ^ (8 : ℕ) * dStar A * (4 / A ^ (2 : ℕ))) := by
  have hA2_pos : 0 < A ^ (2 : ℕ) := by positivity
  have hD_pos : 0 < dStar A := by unfold dStar; positivity
  have hD_bound := dStar_le_clean_bound hA hA_le_one
  have h_eq : A ^ (2 : ℕ) /
        ((2 : ℝ) ^ (8 : ℕ) * dStar A * (4 / A ^ (2 : ℕ))) =
      A ^ (4 : ℕ) / ((2 : ℝ) ^ (10 : ℕ) * dStar A) := by
    field_simp [ne_of_gt hA2_pos]
    norm_num
  rw [h_eq]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (60 : ℕ))
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (10 : ℕ) * dStar A)]
  have hmul :
      (2 : ℝ) ^ (10 : ℕ) * dStar A ≤ (2 : ℝ) ^ (52 : ℕ) / A ^ (6 : ℕ) := by
    calc (2 : ℝ) ^ (10 : ℕ) * dStar A
        ≤ (2 : ℝ) ^ (10 : ℕ) * ((2 : ℝ) ^ (42 : ℕ) / A ^ (6 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hD_bound (by positivity)
      _ = (2 : ℝ) ^ (52 : ℕ) / A ^ (6 : ℕ) := by norm_num; ring
  calc A ^ (10 : ℕ) * ((2 : ℝ) ^ (10 : ℕ) * dStar A)
      ≤ A ^ (10 : ℕ) * ((2 : ℝ) ^ (52 : ℕ) / A ^ (6 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hmul (pow_nonneg hA.le _)
    _ = A ^ (4 : ℕ) * (2 : ℝ) ^ (52 : ℕ) := by
        field_simp [ne_of_gt (by positivity : 0 < A ^ (6 : ℕ))]
    _ ≤ A ^ (4 : ℕ) * (2 : ℝ) ^ (60 : ℕ) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA.le _)
        norm_num

private lemma clean_right_le_cLine_branch {A B : ℝ}
    (hA : 0 < A) (hA_le_one : A ≤ 1) (hB : B < 1) :
    (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (60 : ℕ) ≤
      A ^ (2 : ℕ) / ((2 : ℝ) ^ (8 : ℕ) * dStar A * (2 / (1 - B))) := by
  have hOne_pos : 0 < 1 - B := sub_pos.mpr hB
  have hD_pos : 0 < dStar A := by unfold dStar; positivity
  have hD_bound := dStar_le_clean_bound hA hA_le_one
  have h_eq : A ^ (2 : ℕ) /
        ((2 : ℝ) ^ (8 : ℕ) * dStar A * (2 / (1 - B))) =
      (A ^ (2 : ℕ) * (1 - B)) / ((2 : ℝ) ^ (9 : ℕ) * dStar A) := by
    field_simp [ne_of_gt hOne_pos]
  rw [h_eq]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (60 : ℕ))
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (9 : ℕ) * dStar A)]
  have hmul :
      (2 : ℝ) ^ (9 : ℕ) * dStar A ≤ (2 : ℝ) ^ (51 : ℕ) / A ^ (6 : ℕ) := by
    calc (2 : ℝ) ^ (9 : ℕ) * dStar A
        ≤ (2 : ℝ) ^ (9 : ℕ) * ((2 : ℝ) ^ (42 : ℕ) / A ^ (6 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hD_bound (by positivity)
      _ = (2 : ℝ) ^ (51 : ℕ) / A ^ (6 : ℕ) := by norm_num; ring
  calc (A ^ (8 : ℕ) * (1 - B)) * ((2 : ℝ) ^ (9 : ℕ) * dStar A)
      ≤ (A ^ (8 : ℕ) * (1 - B)) * ((2 : ℝ) ^ (51 : ℕ) / A ^ (6 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hmul
          (mul_nonneg (pow_nonneg hA.le _) hOne_pos.le)
    _ = (A ^ (2 : ℕ) * (1 - B)) * (2 : ℝ) ^ (51 : ℕ) := by
        field_simp [ne_of_gt (by positivity : 0 < A ^ (6 : ℕ))]
    _ ≤ (A ^ (2 : ℕ) * (1 - B)) * (2 : ℝ) ^ (60 : ℕ) := by
        apply mul_le_mul_of_nonneg_left
        · norm_num
        · exact mul_nonneg (pow_nonneg hA.le _) hOne_pos.le

private lemma cleanStable_le_cStable {A B : ℝ}
    (hA : 0 < A) (hA_le_one : A ≤ 1) (hB : B < 1) :
    min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ) ≤
      cStable A B := by
  set T : ℝ := min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B))
  have hT_nonneg : 0 ≤ T := by simpa [T] using cleanTerm_nonneg hA hB
  have hCross : T / (2 : ℝ) ^ (60 : ℕ) ≤ cCross A := by
    unfold T cCross
    calc min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (60 : ℕ)
        ≤ A ^ (8 : ℕ) / (2 : ℝ) ^ (60 : ℕ) := by
          exact div_le_div_of_nonneg_right (cleanTerm_le_A8 hA hA_le_one) (by positivity)
      _ ≤ A ^ (8 : ℕ) / (2 : ℝ) ^ (57 : ℕ) := by
          apply div_le_div_of_nonneg_left (pow_nonneg hA.le _) <;> norm_num
  have hLine : T / (2 : ℝ) ^ (60 : ℕ) ≤ cLine A B := by
    unfold T cLine K
    by_cases hK : 4 / A ^ (2 : ℕ) ≤ 2 / (1 - B)
    · rw [max_eq_right hK]
      calc min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (60 : ℕ)
          ≤ (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (60 : ℕ) := by
            exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ A ^ (2 : ℕ) / ((2 : ℝ) ^ (8 : ℕ) * dStar A * (2 / (1 - B))) :=
            clean_right_le_cLine_branch hA hA_le_one hB
    · rw [max_eq_left (le_of_not_ge hK)]
      calc min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (60 : ℕ)
          ≤ A ^ (10 : ℕ) / (2 : ℝ) ^ (60 : ℕ) := by
            exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ A ^ (2 : ℕ) / ((2 : ℝ) ^ (8 : ℕ) * dStar A * (4 / A ^ (2 : ℕ))) :=
            clean_left_le_cLine_branch hA hA_le_one
  have hMin : T / (2 : ℝ) ^ (60 : ℕ) ≤ min (cCross A) (cLine A B) :=
    le_min hCross hLine
  unfold cStable cOrth
  calc T / (2 : ℝ) ^ (64 : ℕ)
      ≤ (1 / 4 : ℝ) * (T / (2 : ℝ) ^ (60 : ℕ)) := by
        rw [show (2 : ℝ) ^ (64 : ℕ) = 16 * (2 : ℝ) ^ (60 : ℕ) by norm_num]
        field_simp
        nlinarith
    _ ≤ (1 / 4 : ℝ) * min (cCross A) (cLine A B) := by
        exact mul_le_mul_of_nonneg_left hMin (by norm_num)
    _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * min (cCross A) (cLine A B)) := by ring

theorem quantitative_stable_phase_retrieval_aux
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (ξ i))
    (hIndep : iIndepFun (m := fun _ => inferInstance) ξ ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(ξ i) ^ 2] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i.val ≠ 0 → 𝔼[|ξ i|] ≤ B)
    (a b : Fin n → ℝ) :
    cStable A B *
        min
          (Real.sqrt (∑ i, (a i - b i) ^ 2))
          (Real.sqrt (∑ i, (a i + b i) ^ 2))
      ≤
    Real.sqrt (𝔼[(|∑ i, a i • ξ i| - |∑ i, b i • ξ i|) ^ 2]) := by
  by_cases hn_gt_one : 1 < n
  · have hA1 : A < 1 := by
      exact lt_of_le_of_lt
        (le_trans (hL1_lower ⟨1, hn_gt_one⟩) (hL1_upper ⟨1, hn_gt_one⟩ (by simp)))
        hB
    let qd : QuantitativeData A B n :=
      { Ω := Ω
        mΩ := inferInstance
        μ := ℙ
        ξ := ξ
        measurable_ξ := hMeas
        indep := hIndep
        mean_zero := hMean
        second_moment := hVar
        l1_lower := hL1_lower
        l1_upper := hL1_upper
        A_lt_one := hA1
        isProbabilityMeasure := inferInstance }
    have hbridge : finModulusGap qd a b =
        Real.sqrt (𝔼[(|∑ i, a i • ξ i| - |∑ i, b i • ξ i|) ^ 2]) := by
      simp_all only [finModulusGap, randL2Norm, randL2Sq,
                     finLinComb, sq_abs, Pi.pow_apply,
                     Pi.sub_apply, Pi.abs_apply, Finset.sum_apply,
                     Pi.smul_apply, smul_eq_mul, qd]
    rw [← hbridge]
    exact stable_modulus_lower_bound qd a b hA hB
  · push_neg at hn_gt_one
    interval_cases n
    · simp
    · have hA_le_one : A ≤ 1 := by
        let i : Fin 1 := 0
        have hsq_int : Integrable (fun ω => (ξ i ω) ^ (2 : ℕ)) ℙ := by
          apply integrable_of_integral_eq_one
          simpa [Pi.pow_apply] using hVar i
        have hupper_int : Integrable (fun ω => ((ξ i ω) ^ (2 : ℕ) + 1) / 2) ℙ := by
          simpa [div_eq_mul_inv, mul_add, add_comm, add_left_comm, add_assoc, mul_comm,
            mul_left_comm, mul_assoc] using
            (hsq_int.add (integrable_const 1)).const_mul (1 / 2)
        have habs_int : Integrable (fun ω => |ξ i ω|) ℙ := by
          refine hupper_int.mono' ?_ ?_
          · exact (continuous_abs.measurable.comp (hMeas i)).aestronglyMeasurable
          · apply Filter.Eventually.of_forall
            intro ω
            simp only [Real.norm_eq_abs, abs_abs]
            nlinarith [sq_nonneg (|ξ i ω| - 1), sq_abs (ξ i ω)]
        have hL1_le : (𝔼[|ξ i|] : ℝ) ≤ 1 := by
          calc (𝔼[|ξ i|] : ℝ)
              ≤ ∫ ω, ((ξ i ω) ^ (2 : ℕ) + 1) / 2 ∂ℙ := by
                apply integral_mono habs_int hupper_int
                intro ω
                nlinarith [sq_nonneg (|ξ i ω| - 1), sq_abs (ξ i ω)]
            _ = 1 := by
                rw [integral_div, integral_add hsq_int (integrable_const 1)]
                rw [show ∫ ω, (ξ i ω) ^ (2 : ℕ) ∂ℙ = 1 by
                  simpa [Pi.pow_apply] using hVar i]
                simp
        exact le_trans (hL1_lower i) hL1_le
      have hphase :
          min
              (Real.sqrt (∑ i, (a i - b i) ^ 2))
              (Real.sqrt (∑ i, (a i + b i) ^ 2)) =
            abs (abs (a 0) - abs (b 0)) := by
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
        exact scalar_phase_abs (a 0) (b 0)
      have hrhs :
          Real.sqrt (𝔼[(|∑ i, a i • ξ i| - |∑ i, b i • ξ i|) ^ 2]) =
            abs (abs (a 0) - abs (b 0)) := by
        have hpoint :
            (fun ω => (|∑ i, a i • ξ i ω| - |∑ i, b i • ξ i ω|) ^ (2 : ℕ)) =
              fun ω => abs (abs (a 0) - abs (b 0)) ^ (2 : ℕ) *
                (ξ 0 ω) ^ (2 : ℕ) := by
          ext ω
          rw [Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [smul_eq_mul]
          rw [abs_mul, abs_mul]
          ring_nf
          rw [sq_abs (abs (a 0) - abs (b 0)), sq_abs (ξ 0 ω)]
          ring_nf
        rw [show (𝔼[(|∑ i, a i • ξ i| - |∑ i, b i • ξ i|) ^ 2] : ℝ) =
            ∫ ω, abs (abs (a 0) - abs (b 0)) ^ (2 : ℕ) *
              (ξ 0 ω) ^ (2 : ℕ) ∂ℙ by
          simpa [Pi.pow_apply] using congrArg (fun f => ∫ ω, f ω ∂ℙ) hpoint]
        rw [integral_const_mul]
        rw [show ∫ ω, (ξ 0 ω) ^ (2 : ℕ) ∂ℙ = 1 by
          simpa [Pi.pow_apply] using hVar 0]
        rw [mul_one, Real.sqrt_sq_eq_abs, abs_abs]
      rw [hphase, hrhs]
      calc cStable A B * abs (abs (a 0) - abs (b 0))
          ≤ 1 * abs (abs (a 0) - abs (b 0)) := by
            exact mul_le_mul_of_nonneg_right
              (cStable_le_one_of_le hA hA_le_one) (abs_nonneg _)
        _ = abs (abs (a 0) - abs (b 0)) := by ring

theorem quantitative_stable_phase_retrieval_clean_aux
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (ξ i))
    (hIndep : iIndepFun (m := fun _ => inferInstance) ξ ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(ξ i) ^ 2] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i.val ≠ 0 → 𝔼[|ξ i|] ≤ B)
    (a b : Fin n → ℝ) :
    (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) *
        min
          (Real.sqrt (∑ i, (a i - b i) ^ 2))
          (Real.sqrt (∑ i, (a i + b i) ^ 2))
      ≤
    Real.sqrt (𝔼[(|∑ i, a i • ξ i| - |∑ i, b i • ξ i|) ^ 2]) := by
  by_cases hn_zero : n = 0
  · subst n
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_zero
    have hA_le_one : A ≤ 1 := by
      let i : Fin n := ⟨0, hn_pos⟩
      have hsq_int : Integrable (fun ω => (ξ i ω) ^ (2 : ℕ)) ℙ := by
        apply integrable_of_integral_eq_one
        simpa [Pi.pow_apply] using hVar i
      have hupper_int : Integrable (fun ω => ((ξ i ω) ^ (2 : ℕ) + 1) / 2) ℙ := by
        simpa [div_eq_mul_inv, mul_add, add_comm, add_left_comm, add_assoc, mul_comm,
          mul_left_comm, mul_assoc] using
          (hsq_int.add (integrable_const 1)).const_mul (1 / 2)
      have habs_int : Integrable (fun ω => |ξ i ω|) ℙ := by
        refine hupper_int.mono' ?_ ?_
        · exact (continuous_abs.measurable.comp (hMeas i)).aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro ω
          simp only [Real.norm_eq_abs, abs_abs]
          nlinarith [sq_nonneg (|ξ i ω| - 1), sq_abs (ξ i ω)]
      have hL1_le : (𝔼[|ξ i|] : ℝ) ≤ 1 := by
        calc (𝔼[|ξ i|] : ℝ)
            ≤ ∫ ω, ((ξ i ω) ^ (2 : ℕ) + 1) / 2 ∂ℙ := by
              apply integral_mono habs_int hupper_int
              intro ω
              nlinarith [sq_nonneg (|ξ i ω| - 1), sq_abs (ξ i ω)]
          _ = 1 := by
              rw [integral_div, integral_add hsq_int (integrable_const 1)]
              rw [show ∫ ω, (ξ i ω) ^ (2 : ℕ) ∂ℙ = 1 by
                simpa [Pi.pow_apply] using hVar i]
              simp
      exact le_trans (hL1_lower i) hL1_le
    have hconst := cleanStable_le_cStable hA hA_le_one hB
    have hphase_nonneg :
        0 ≤ min
          (Real.sqrt (∑ i, (a i - b i) ^ 2))
          (Real.sqrt (∑ i, (a i + b i) ^ 2)) :=
      le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact le_trans
      (mul_le_mul_of_nonneg_right hconst hphase_nonneg)
      (quantitative_stable_phase_retrieval_aux
        ξ hMeas hIndep hMean hVar hA hB hL1_lower hL1_upper a b)
