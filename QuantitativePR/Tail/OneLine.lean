import QuantitativePR.Core.FiniteModel
import QuantitativePR.Tail.SignMismatch
import QuantitativePR.Head.HeadMatrix

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace QuantitativePR

private theorem rank_one_sign_selection {n : ℕ}
    (x y : Fin n → ℝ) :
    finCoeffL2Sq (fun i => x i - y i) * finCoeffL2Sq (fun i => x i + y i)
      ≤ 2 * finFrobeniusNormSq (finD x y) := by
  set s := finCoeffL2Sq x
  set t := finCoeffL2Sq y
  set c := finCoeffInner x y
  have hSub : finCoeffL2Sq (fun i => x i - y i) = s + t - 2 * c := by
    simp only [s, t, c, finCoeffL2Sq, finCoeffInner]
    trans ∑ i : Fin n, (x i ^ 2 + y i ^ 2 - 2 * (x i * y i))
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hAdd : finCoeffL2Sq (fun i => x i + y i) = s + t + 2 * c := by
    simp only [s, t, c, finCoeffL2Sq, finCoeffInner]
    trans ∑ i : Fin n, (x i ^ 2 + y i ^ 2 + 2 * (x i * y i))
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hFrob : finFrobeniusNormSq (finD x y) = s ^ 2 + t ^ 2 - 2 * c ^ 2 := by
    simp only [s, t, c, finFrobeniusNormSq, finD, finCoeffL2Sq, finCoeffInner]
    have factor (f g : Fin n → ℝ) :
        (∑ i, f i) * (∑ j, g j) = ∑ i : Fin n, ∑ j : Fin n, f i * g j :=
      Finset.sum_mul_sum Finset.univ Finset.univ f g
    rw [show (∑ i : Fin n, x i ^ 2) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * x j ^ 2
      from by rw [sq, factor]]
    rw [show (∑ i : Fin n, y i ^ 2) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, y i ^ 2 * y j ^ 2
      from by rw [sq, factor]]
    rw [show (∑ i : Fin n, x i * y i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j)
      from by rw [sq, factor]]
    rw [show (2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j) =
        ∑ i : Fin n, ∑ j : Fin n, 2 * ((x i * y i) * (x j * y j))
      from by rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by ring))
  rw [hSub, hAdd, hFrob]
  nlinarith [sq_nonneg (s - t)]

private theorem rank_one_sign_selection_tau {n : ℕ}
    (H : Finset (Fin n)) (a b : Fin n → ℝ) (τ : ℝ)
    (hτ : τ = 1 ∨ τ = -1) :
    finCoeffL2Sq (fun i => restrictCoeff H a i - τ * restrictCoeff H b i) *
        finCoeffL2Sq (fun i => restrictCoeff H a i + τ * restrictCoeff H b i)
      ≤ 2 * finFrobeniusNormSq (finDH H a b) := by
  have hTauSq : τ ^ (2 : ℕ) = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hD : finD (restrictCoeff H a) (fun i => τ * restrictCoeff H b i) = finDH H a b := by
    ext i j; simp only [finD, finDH, restrictCoeff]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;>
      simp only [zero_mul, mul_zero, sub_right_inj,
        hi, hj, ↓reduceIte]
    have : τ * b i * (τ * b j) = τ ^ 2 * (b i * b j) := by
      ring
    rw [this, hTauSq, one_mul]
  calc finCoeffL2Sq (fun i => restrictCoeff H a i - τ * restrictCoeff H b i) *
      finCoeffL2Sq (fun i => restrictCoeff H a i + τ * restrictCoeff H b i)
      ≤ 2 * finFrobeniusNormSq (finD (restrictCoeff H a) (fun i => τ * restrictCoeff H b i)) :=
        rank_one_sign_selection _ _
    _ = 2 * finFrobeniusNormSq (finDH H a b) := by rw [hD]

private lemma abs_sum_mul_le_l2 {n : ℕ} (S : Finset (Fin n)) (u v : Fin n → ℝ) :
    |∑ i ∈ S, u i * v i| ≤
      Real.sqrt (∑ i ∈ S, u i ^ (2 : ℕ)) *
        Real.sqrt (∑ i ∈ S, v i ^ (2 : ℕ)) := by
  have hAbs : |∑ i ∈ S, u i * v i| ≤ ∑ i ∈ S, |u i| * |v i| := by
    calc |∑ i ∈ S, u i * v i| ≤ ∑ i ∈ S, |u i * v i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, |u i| * |v i| := by
          exact Finset.sum_congr rfl fun i _ => abs_mul (u i) (v i)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |u i|) (fun i => |v i|)
  have hCS' : (∑ i ∈ S, |u i| * |v i|) ^ (2 : ℕ) ≤
      (∑ i ∈ S, u i ^ (2 : ℕ)) * ∑ i ∈ S, v i ^ (2 : ℕ) := by
    simpa only [sq_abs] using hCS
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, |u i| * |v i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hu_nonneg : 0 ≤ ∑ i ∈ S, u i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv_nonneg : 0 ≤ ∑ i ∈ S, v i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ i ∈ S, u i ^ (2 : ℕ)) *
      Real.sqrt (∑ i ∈ S, v i ^ (2 : ℕ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq :
      (∑ i ∈ S, |u i| * |v i|) ^ (2 : ℕ) ≤
        (Real.sqrt (∑ i ∈ S, u i ^ (2 : ℕ)) *
          Real.sqrt (∑ i ∈ S, v i ^ (2 : ℕ))) ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt hu_nonneg, Real.sq_sqrt hv_nonneg]
    exact hCS'
  exact le_trans hAbs ((sq_le_sq₀ hsum_nonneg hsqrt_nonneg).1 hsq)

private lemma finCoeffL2Sq_tailCoeff_eq_sum_compl {n : ℕ}
    (H : Finset (Fin n)) (f : Fin n → ℝ) :
    finCoeffL2Sq (tailCoeff H f) = ∑ i ∈ Hᶜ, f i ^ (2 : ℕ) := by
  unfold finCoeffL2Sq tailCoeff
  conv_lhs =>
    arg 2
    ext i
    rw [show (if i ∈ H then (0 : ℝ) else f i) ^ (2 : ℕ) =
        if i ∈ H then 0 else f i ^ (2 : ℕ) from by split_ifs <;> simp]
  rw [← Finset.sum_compl_add_sum H (fun i => if i ∈ H then (0 : ℝ) else f i ^ (2 : ℕ))]
  have hCompl :
      ∑ i ∈ Hᶜ, (if i ∈ H then (0 : ℝ) else f i ^ (2 : ℕ)) =
        ∑ i ∈ Hᶜ, f i ^ (2 : ℕ) :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
  have hHead : ∑ i ∈ H, (if i ∈ H then (0 : ℝ) else f i ^ (2 : ℕ)) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [hi]
  rw [hCompl, hHead, add_zero]

private lemma head_selection_numeric {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    2 * (x ^ (2 : ℕ) + (x + t / 16) ^ (2 : ℕ)) ≤ (4 * x + t / 8) ^ (2 : ℕ) := by
  nlinarith

private theorem exceptional_diag_bound {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (H : Finset (Fin n)) (a b : Fin n → ℝ) (τ : ℝ)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0)
    (hTau : τ = 1 ∨ τ = -1)
    (hTail : finCoeffL2Norm (fun i => tailCoeff H a i - τ * tailCoeff H b i) ≤
      theta A / 32)
    {i : Fin n} (hiH : i ∈ H) (hi_zero : i.val = 0)
    (hEntryDiag : ∀ j ∈ H, j.val ≠ 0 →
      |finDH H a b j j| ≤ K A B * finEps qd a b) :
    |finDH H a b i i| ≤
      (H.card : ℝ) * (K A B * finEps qd a b) + theta A / 16 := by
  have hTauSq : τ ^ (2 : ℕ) = 1 := by rcases hTau with rfl | rfl <;> norm_num
  have hDH_i : finDH H a b i i = a i ^ (2 : ℕ) - b i ^ (2 : ℕ) := by
    simp [finDH, finD, restrictCoeff, hiH, sq]
  have hTrace : ∑ j : Fin n, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ)) = 0 := by
    rw [Finset.sum_sub_distrib, haNorm, hbNorm]; ring
  have hPartition : Finset.univ.erase i = H.erase i ∪ Hᶜ := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hiH]
    · by_cases hjH : j ∈ H <;> simp [hji, hjH]
  have hDisj : Disjoint (H.erase i) Hᶜ := by
    rw [Finset.disjoint_left]
    intro j hjErase hjCompl
    exact (Finset.mem_compl.mp hjCompl) (Finset.mem_of_mem_erase hjErase)
  have hTraceSplit :
      a i ^ (2 : ℕ) - b i ^ (2 : ℕ) =
        -((∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))) +
          ∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))) := by
    have hErase :
        Finset.sum (Finset.univ.erase i) (fun j => a j ^ (2 : ℕ) - b j ^ (2 : ℕ)) =
          (∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))) +
            ∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ)) := by
      rw [hPartition, Finset.sum_union hDisj]
    have hAdd := Finset.add_sum_erase Finset.univ (fun j => a j ^ (2 : ℕ) - b j ^ (2 : ℕ))
      (Finset.mem_univ i)
    rw [hTrace] at hAdd
    rw [hErase] at hAdd
    linarith
  have hGood :
      |∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))| ≤
        (H.card : ℝ) * (K A B * finEps qd a b) := by
    calc |∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))|
        ≤ ∑ j ∈ H.erase i, |a j ^ (2 : ℕ) - b j ^ (2 : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ H.erase i, K A B * finEps qd a b := by
          apply Finset.sum_le_sum
          intro j hj
          have hjH : j ∈ H := Finset.mem_of_mem_erase hj
          have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj_ne_zero : j.val ≠ 0 := by
            intro hz
            apply hj_ne_i
            exact Fin.ext (by rw [hz, hi_zero])
          have hD_j : finDH H a b j j = a j ^ (2 : ℕ) - b j ^ (2 : ℕ) := by
            simp [finDH, finD, restrictCoeff, hjH, sq]
          rw [← hD_j]
          exact hEntryDiag j hjH hj_ne_zero
      _ = ((H.erase i).card : ℝ) * (K A B * finEps qd a b) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H.card : ℝ) * (K A B * finEps qd a b) := by
          have hM_nonneg : 0 ≤ K A B * finEps qd a b :=
            mul_nonneg (by unfold K; positivity) (finEps_nonneg qd a b)
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_erase_le (s := H) (a := i))) hM_nonneg
  have hTailTrace :
      |∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))| ≤ theta A / 16 := by
    set u : Fin n → ℝ := fun j => a j - τ * b j
    set v : Fin n → ℝ := fun j => a j + τ * b j
    have hPoint : ∀ j, a j ^ (2 : ℕ) - b j ^ (2 : ℕ) = u j * v j := by
      intro j
      simp [u, v]
      nlinarith [hTauSq]
    have hCS := abs_sum_mul_le_l2 Hᶜ u v
    have hu_tail :
        Real.sqrt (∑ j ∈ Hᶜ, u j ^ (2 : ℕ)) ≤ theta A / 32 := by
      have hTailFun :
          (fun j => tailCoeff H a j - τ * tailCoeff H b j) = tailCoeff H u := by
        ext j
        simp [u, tailCoeff]
        by_cases hj : j ∈ H <;> simp [hj]
      rw [← finCoeffL2Sq_tailCoeff_eq_sum_compl H u]
      simpa [finCoeffL2Norm, hTailFun] using hTail
    have hv_total : ∑ j : Fin n, v j ^ (2 : ℕ) = 2 := by
      trans ∑ j : Fin n, (a j ^ 2 + b j ^ 2 + 2 * τ * (a j * b j))
      · exact Finset.sum_congr rfl fun j _ => by
          simp [v]
          nlinarith [hTauSq]
      · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [haNorm, hbNorm, hab]
        ring
    have hv_tail_le : Real.sqrt (∑ j ∈ Hᶜ, v j ^ (2 : ℕ)) ≤ 2 := by
      have hsub : ∑ j ∈ Hᶜ, v j ^ (2 : ℕ) ≤ ∑ j : Fin n, v j ^ (2 : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
      calc Real.sqrt (∑ j ∈ Hᶜ, v j ^ (2 : ℕ))
          ≤ Real.sqrt (∑ j : Fin n, v j ^ (2 : ℕ)) := Real.sqrt_le_sqrt hsub
        _ = Real.sqrt 2 := by rw [hv_total]
        _ ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
    calc |∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))|
        = |∑ j ∈ Hᶜ, u j * v j| := by
          congr 1
          exact Finset.sum_congr rfl fun j _ => hPoint j
      _ ≤ Real.sqrt (∑ j ∈ Hᶜ, u j ^ (2 : ℕ)) *
          Real.sqrt (∑ j ∈ Hᶜ, v j ^ (2 : ℕ)) := hCS
      _ ≤ (theta A / 32) * 2 := by
          have htheta_div_nonneg : 0 ≤ theta A / 32 := by unfold theta; positivity
          apply mul_le_mul hu_tail hv_tail_le (Real.sqrt_nonneg _) htheta_div_nonneg
      _ = theta A / 16 := by ring
  rw [hDH_i, hTraceSplit]
  calc abs (-((∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))) +
          ∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))))
      = |(∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))) +
          ∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))| := by rw [abs_neg]
    _ ≤ |∑ j ∈ H.erase i, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))| +
        |∑ j ∈ Hᶜ, (a j ^ (2 : ℕ) - b j ^ (2 : ℕ))| := abs_add_le _ _
    _ ≤ (H.card : ℝ) * (K A B * finEps qd a b) + theta A / 16 :=
        add_le_add hGood hTailTrace

private theorem head_sign_selection
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (H : Finset (Fin n)) (a b : Fin n → ℝ) (τ : ℝ)
    (haNorm : finCoeffL2Sq a = 1)
    (hbNorm : finCoeffL2Sq b = 1)
    (hab : finCoeffInner a b = 0)
    (hEntry : ∀ i ∈ H, ∀ j ∈ H, i ≠ j ∨ i.val ≠ 0 →
      |finDH H a b i j| ≤ K A B * finEps qd a b)
    (hTau : τ = 1 ∨ τ = -1)
    (hBeta :
      finCoeffL2Norm (fun i => tailCoeff H a i - τ * tailCoeff H b i) ≤
        theta A / 32)
    (hDenom :
      1 ≤
        Real.sqrt
          (2 - finCoeffL2Norm (fun i => tailCoeff H a i - τ * tailCoeff H b i) ^ (2 : ℕ))) :
    finCoeffL2Norm (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) ≤
      4 * (H.card : ℝ) * K A B * finEps qd a b + theta A / 8 := by
  have hTauSq : τ ^ (2 : ℕ) = 1 := by rcases hTau with rfl | rfl <;> norm_num
  -- Step 1: Product bound from rank_one_sign_selection_tau
  have hProd := rank_one_sign_selection_tau H a b τ hTau
  -- Step 2: Frobenius bound from entry bounds
  have hKepsNonneg : 0 ≤ K A B * finEps qd a b :=
    mul_nonneg (by unfold K; positivity) (finEps_nonneg qd a b)
  set M := K A B * finEps qd a b
  set Bad := (H.card : ℝ) * M + theta A / 16
  have hBadNonneg : 0 ≤ Bad := by
    have hThetaNonneg : 0 ≤ theta A := by unfold theta; positivity
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by simpa [M] using hKepsNonneg))
      (div_nonneg hThetaNonneg (by norm_num))
  have hFrobBound : finFrobeniusNormSq (finDH H a b) ≤
      (H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) + Bad ^ (2 : ℕ) := by
    rw [finFrobeniusNormSq_finDH_eq_sum]
    by_cases hz : ∃ z : Fin n, z ∈ H ∧ z.val = 0
    · rcases hz with ⟨z, hzH, hz0⟩
      have hUnique : ∀ {i : Fin n}, i ∈ H → i.val = 0 → i = z := by
        intro i _ hi0
        exact Fin.ext (by rw [hi0, hz0])
      have hBadEntry : |finDH H a b z z| ≤ Bad := by
        simpa [Bad, M] using
          exceptional_diag_bound qd H a b τ haNorm hbNorm hab hTau hBeta hzH hz0
            (fun j hj hj0 => hEntry j hj j hj (Or.inr hj0))
      have hTerm : ∀ i ∈ H, ∀ j ∈ H,
          finDH H a b i j ^ (2 : ℕ) ≤
            (if i = z ∧ j = z then Bad ^ (2 : ℕ) else M ^ (2 : ℕ)) := by
        intro i hi j hj
        by_cases hbad : i = z ∧ j = z
        · rw [if_pos hbad]
          rcases hbad with ⟨hiZ, hjZ⟩
          rw [hiZ, hjZ]
          have hb := hBadEntry
          exact sq_le_sq.2 (by simpa [abs_of_nonneg hBadNonneg] using hb)
        · rw [if_neg hbad]
          have hgood : i ≠ j ∨ i.val ≠ 0 := by
            by_cases hij : i = j
            · right
              intro hi0
              have hiz : i = z := hUnique hi hi0
              have hjz : j = z := by rw [← hij]; exact hiz
              exact hbad ⟨hiz, hjz⟩
            · exact Or.inl hij
          have he := hEntry i hi j hj hgood
          exact sq_le_sq.2 (by simpa [abs_of_nonneg hKepsNonneg] using he)
      calc ∑ i ∈ H, ∑ j ∈ H, finDH H a b i j ^ (2 : ℕ)
          ≤ ∑ i ∈ H, ∑ j ∈ H,
              (if i = z ∧ j = z then Bad ^ (2 : ℕ) else M ^ (2 : ℕ)) :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hTerm i hi j hj
        _ ≤ (H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) + Bad ^ (2 : ℕ) := by
            have hsplit :
                (∑ i ∈ H, ∑ j ∈ H,
                  (if i = z ∧ j = z then Bad ^ (2 : ℕ) else M ^ (2 : ℕ))) =
                (∑ i ∈ H, ∑ _j ∈ H, M ^ (2 : ℕ)) +
                  ∑ i ∈ H, ∑ j ∈ H,
                    (if i = z ∧ j = z then Bad ^ (2 : ℕ) - M ^ (2 : ℕ) else 0) := by
              rw [← Finset.sum_add_distrib]
              congr 1
              ext i
              rw [← Finset.sum_add_distrib]
              congr 1
              ext j
              by_cases hbad : i = z ∧ j = z <;> simp [hbad]
            rw [hsplit]
            have hconst : ∑ i ∈ H, ∑ _j ∈ H, M ^ (2 : ℕ) =
                (H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
            rw [hconst]
            have hind :
                ∑ i ∈ H, ∑ j ∈ H,
                    (if i = z ∧ j = z then Bad ^ (2 : ℕ) - M ^ (2 : ℕ) else 0)
                  ≤ Bad ^ (2 : ℕ) := by
              calc ∑ i ∈ H, ∑ j ∈ H,
                    (if i = z ∧ j = z then Bad ^ (2 : ℕ) - M ^ (2 : ℕ) else 0)
                  = Bad ^ (2 : ℕ) - M ^ (2 : ℕ) := by
                    calc ∑ i ∈ H, ∑ j ∈ H,
                        (if i = z ∧ j = z then Bad ^ (2 : ℕ) - M ^ (2 : ℕ) else 0)
                        = ∑ i ∈ H, if i = z then Bad ^ (2 : ℕ) - M ^ (2 : ℕ) else 0 := by
                          apply Finset.sum_congr rfl
                          intro i hi
                          by_cases hiz : i = z
                          · subst hiz
                            simp [hzH]
                          · simp [hiz]
                      _ = Bad ^ (2 : ℕ) - M ^ (2 : ℕ) := by simp [hzH]
                _ ≤ Bad ^ (2 : ℕ) := by nlinarith [sq_nonneg M]
            linarith
    · have hNoZero : ∀ i ∈ H, i.val ≠ 0 := by
        intro i hi hi0
        exact hz ⟨i, hi, hi0⟩
      calc ∑ i ∈ H, ∑ j ∈ H, finDH H a b i j ^ (2 : ℕ)
          ≤ ∑ i ∈ H, ∑ j ∈ H, M ^ (2 : ℕ) :=
            Finset.sum_le_sum fun i hi =>
              Finset.sum_le_sum fun j hj =>
                by
                  have he := hEntry i hi j hj (Or.inr (hNoZero i hi))
                  exact sq_le_sq.2 (by simpa [abs_of_nonneg hKepsNonneg] using he)
        _ = (H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) + Bad ^ (2 : ℕ) := by
            nlinarith [sq_nonneg Bad]
  -- Step 3: Pythagorean identity for restrict + tail
  have hPyth : ∀ (c : Fin n → ℝ),
      finCoeffL2Sq (restrictCoeff H c) + finCoeffL2Sq (tailCoeff H c) = finCoeffL2Sq c := by
    intro c; simp only [finCoeffL2Sq, restrictCoeff, tailCoeff]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ H <;> simp [hi]
  -- Step 4: The signed difference has L2 norm squared = 2
  have hRestrictLinear : (fun i => restrictCoeff H a i - τ * restrictCoeff H b i) =
      restrictCoeff H (fun i => a i - τ * b i) := by
    ext i; simp only [restrictCoeff]; split_ifs <;> ring
  have hTailLinear : (fun i => tailCoeff H a i - τ * tailCoeff H b i) =
      tailCoeff H (fun i => a i - τ * b i) := by
    ext i; simp only [tailCoeff]; split_ifs <;> ring
  have hSubNorm : finCoeffL2Sq (fun i => a i - τ * b i) = 2 := by
    simp only [finCoeffL2Sq, finCoeffInner] at haNorm hbNorm hab ⊢
    rcases hTau with rfl | rfl
    · -- τ = 1
      trans ∑ i : Fin n, (a i ^ 2 + b i ^ 2 - 2 * (a i * b i))
      · exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
    · -- τ = -1
      trans ∑ i : Fin n, (a i ^ 2 + b i ^ 2 + 2 * (a i * b i))
      · exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
  -- Step 5: L2Sq of the head piece ≥ 1
  set βSq := finCoeffL2Sq (fun i => tailCoeff H a i - τ * tailCoeff H b i)
  have hβNorm : βSq =
      finCoeffL2Norm (fun i =>
        tailCoeff H a i - τ * tailCoeff H b i) ^ (2 : ℕ) := by
    simp only [βSq, finCoeffL2Norm, Real.sq_sqrt (finCoeffL2Sq_nonneg _)]
  have hβSqLe2 : βSq ≤ 2 := by
    have h := hPyth (fun i => a i - τ * b i)
    rw [← hRestrictLinear, ← hTailLinear] at h
    linarith [finCoeffL2Sq_nonneg (fun i => restrictCoeff H a i - τ * restrictCoeff H b i),
              hSubNorm]
  have hDenomSq : 1 ≤ 2 - βSq := by
    have hNN : 0 ≤ 2 - βSq := by linarith
    have h1 : 1 ≤ Real.sqrt (2 - βSq) := by
      convert hDenom using 2
      rw [hβNorm]
    nlinarith [Real.sq_sqrt hNN]
  have hTruncGe : 1 ≤ finCoeffL2Sq (fun i => restrictCoeff H a i - τ * restrictCoeff H b i) := by
    have h := hPyth (fun i => a i - τ * b i)
    rw [← hRestrictLinear, ← hTailLinear] at h
    linarith [hSubNorm]
  -- Step 6: Combine
  have hL2SqPlus_nonneg :
      0 ≤ finCoeffL2Sq (fun i =>
        restrictCoeff H a i + τ * restrictCoeff H b i) :=
    finCoeffL2Sq_nonneg _
  have hL2SqPlus : finCoeffL2Sq (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) ≤
      2 * ((H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) + Bad ^ (2 : ℕ)) := by
    have h1 : finCoeffL2Sq (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) ≤
        finCoeffL2Sq (fun i => restrictCoeff H a i - τ * restrictCoeff H b i) *
        finCoeffL2Sq (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) :=
      le_mul_of_one_le_left hL2SqPlus_nonneg hTruncGe
    linarith [hProd, hFrobBound]
  -- Step 7: Take square root
  have hTarget : finCoeffL2Norm (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) ^ (2 : ℕ) ≤
      (4 * (H.card : ℝ) * K A B * finEps qd a b + theta A / 8) ^ (2 : ℕ) := by
    simp only [finCoeffL2Norm, Real.sq_sqrt (finCoeffL2Sq_nonneg _)]
    have hM_nonneg : 0 ≤ M := by simpa [M] using hKepsNonneg
    have htheta_nonneg : 0 ≤ theta A := by unfold theta; positivity
    set x := (H.card : ℝ) * M
    have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hM_nonneg
    calc finCoeffL2Sq (fun i => restrictCoeff H a i + τ * restrictCoeff H b i)
        ≤ 2 * ((H.card : ℝ) ^ (2 : ℕ) * M ^ (2 : ℕ) + Bad ^ (2 : ℕ)) := hL2SqPlus
      _ = 2 * (x ^ (2 : ℕ) + (x + theta A / 16) ^ (2 : ℕ)) := by
          simp [x, Bad]; ring
      _ ≤ (4 * x + theta A / 8) ^ (2 : ℕ) :=
          head_selection_numeric hx htheta_nonneg
      _ = (4 * (H.card : ℝ) * K A B * finEps qd a b + theta A / 8) ^ (2 : ℕ) := by
          simp [x, M]; ring
  have hRHS_nonneg : 0 ≤ 4 * (H.card : ℝ) * K A B * finEps qd a b + theta A / 8 :=
    by have : (0 : ℝ) ≤ K A B := by unfold K; positivity
       have htheta_nonneg : 0 ≤ theta A := by unfold theta; positivity
       nlinarith [Nat.cast_nonneg (α := ℝ) H.card, finEps_nonneg qd a b]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hRHS_nonneg).1 hTarget

private theorem beta_small_implies_denominator_ge_one
    (A β : ℝ) (hA : 0 < A) (hA1 : A < 1)
    (hBetaNonneg : 0 ≤ β)
    (hBeta : β ≤ theta A / 32) :
    1 ≤ Real.sqrt (2 - β ^ (2 : ℕ)) := by
  have hTheta : theta A / 32 < 1 := by
    rw [theta_eq]; nlinarith [sq_nonneg A]
  have hBetaLt1 : β < 1 := by linarith
  have hBetaSq : β ^ (2 : ℕ) ≤ 1 := by nlinarith
  have hInside : 1 ≤ 2 - β ^ (2 : ℕ) := by linarith
  have hNonneg : 0 ≤ 2 - β ^ (2 : ℕ) := by linarith
  have h1 := Real.sq_sqrt hNonneg
  -- h1 : √(2 - β²)² = 2 - β²
  -- hInside : 1 ≤ 2 - β² = √(2-β²)²
  -- So 1 ≤ √(2-β²)² and √(2-β²) ≥ 0 implies √(2-β²) ≥ 1
  nlinarith [Real.sqrt_nonneg (2 - β ^ (2 : ℕ)), sq_nonneg (Real.sqrt (2 - β ^ (2 : ℕ)) - 1)]

/-! ### One-line branch (Fin-native, no redundant integrability hypotheses) -/

theorem one_line_branch {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (H : Finset (Fin n)) (a b : Fin n → ℝ) (τ : ℝ)
    (hA : 0 < A) (_hB : B < 1)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0)
    (hEntry : ∀ i ∈ H, ∀ j ∈ H,
      i ≠ j ∨ i.val ≠ 0 →
      |finDH H a b i j| ≤
        K A B * finEps qd a b)
    (hTau : τ = 1 ∨ τ = -1)
    (hTail : finCoeffL2Norm
      (fun i => tailCoeff H a i - τ * tailCoeff H b i) ≤ theta A / 32)
    (hCard : (H.card : ℝ) ≤ dStar A) :
    finEps qd a b ≥ cLine A B := by
  -- Handle degenerate case
  have hA1 : A < 1 := qd.A_lt_one
  -- Helper: convert between restricted/tail sums and finset sums
  have restrict_sum (f : Fin n → ℝ) :
      ∑ i ∈ H, f i ^ (2 : ℕ) = finCoeffL2Sq (restrictCoeff H f) := by
    simp only [finCoeffL2Sq, restrictCoeff]
    rw [show ∑ i : Fin n, (if i ∈ H then f i else 0) ^ 2 =
        ∑ i : Fin n, if i ∈ H then f i ^ 2 else 0 from
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp]
    simp [Finset.sum_ite_mem]
  have tail_sum (f : Fin n → ℝ) :
      ∑ i ∈ Hᶜ, f i ^ (2 : ℕ) = finCoeffL2Sq (tailCoeff H f) := by
    simp only [finCoeffL2Sq, tailCoeff]
    conv_rhs => arg 2; ext i; rw [show (if i ∈ H then (0 : ℝ) else f i) ^ 2 =
        if i ∈ H then 0 else f i ^ 2 from by split_ifs <;> simp]
    rw [← Finset.sum_compl_add_sum H (fun i => if i ∈ H then (0 : ℝ) else f i ^ 2)]
    have h1 : ∑ i ∈ Hᶜ, (if i ∈ H then (0 : ℝ) else f i ^ 2) = ∑ i ∈ Hᶜ, f i ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
    have h2 : ∑ i ∈ H, (if i ∈ H then (0 : ℝ) else f i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hi]
    linarith
  have hDenom :=
    beta_small_implies_denominator_ge_one A
      (finCoeffL2Norm (fun i => tailCoeff H a i - τ * tailCoeff H b i))
      hA hA1 (Real.sqrt_nonneg _) hTail
  have hHeadSel :=
    head_sign_selection qd H a b τ haNorm hbNorm hab hEntry hTau hTail hDenom
  by_contra hFail
  have hlt : finEps qd a b < cLine A B := lt_of_not_ge hFail
  -- The head piece is small
  have hHeadSmall :
      finCoeffL2Norm (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) <
        theta A / 4 := by
    have hKPos : 0 < K A B := by unfold K; positivity
    have hDPos : 0 < dStar A := by unfold dStar; positivity
    calc finCoeffL2Norm (fun i => restrictCoeff H a i + τ * restrictCoeff H b i)
        ≤ 4 * (H.card : ℝ) * K A B * finEps qd a b + theta A / 8 := hHeadSel
      _ ≤ 4 * dStar A * K A B * finEps qd a b + theta A / 8 := by
          nlinarith [hCard, mul_nonneg (show (0 : ℝ) ≤ K A B from by positivity)
            (finEps_nonneg qd a b)]
      _ < 4 * dStar A * K A B * cLine A B + theta A / 8 := by
          have hFactorPos : 0 < 4 * dStar A * K A B := by positivity
          simpa [add_comm, add_left_comm, add_assoc] using
            add_lt_add_right (mul_lt_mul_of_pos_left hlt hFactorPos) (theta A / 8)
      _ = theta A / 4 := by unfold cLine; field_simp [hDPos.ne', hKPos.ne']; rw [theta_eq]; ring
  -- Alpha: √(∑_{H} (a-(-τ)b)^2) = finCoeffL2Norm(restrict(a+τb)) ≤ theta/4
  have hNegTauSq : (-τ) ^ (2 : ℕ) = 1 := by rcases hTau with rfl | rfl <;> norm_num
  have hAlphaFin :
      Real.sqrt (∑ i ∈ H, (a i - (-τ) * b i) ^ (2 : ℕ)) ≤ theta A / 4 := by
    conv_lhs => arg 1; arg 2; ext i; rw [show (a i - (-τ) * b i) = a i + τ * b i from by ring]
    rw [restrict_sum, ← finCoeffL2Norm]
    rw [show finCoeffL2Norm (restrictCoeff H fun i => a i + τ * b i) =
        finCoeffL2Norm (fun i => restrictCoeff H a i + τ * restrictCoeff H b i) from by
      congr 1; ext i; simp only [restrictCoeff]; split_ifs <;> ring]
    exact le_of_lt hHeadSmall
  -- Beta: √(∑_{Hᶜ} (a+(-τ)b)^2) = finCoeffL2Norm(tail(a-τb)) ≤ theta/32
  have hBetaFin :
      Real.sqrt (∑ i ∈ Hᶜ, (a i + (-τ) * b i) ^ (2 : ℕ)) ≤ theta A / 32 := by
    conv_lhs => arg 1; arg 2; ext i; rw [show (a i + (-τ) * b i) = a i - τ * b i from by ring]
    rw [tail_sum, ← finCoeffL2Norm]
    rw [show finCoeffL2Norm (tailCoeff H fun i => a i - τ * b i) =
        finCoeffL2Norm (fun i => tailCoeff H a i - τ * tailCoeff H b i) from by
      congr 1; ext i; simp only [tailCoeff]; split_ifs <;> ring]
    exact hTail
  have hGlue : finEps qd a b ≥ theta A / 4 :=
    fin_sign_mismatch_gluing_weak qd H (-τ) a b haNorm hbNorm hab hNegTauSq hA hA1
      hAlphaFin hBetaFin
  -- cLine < theta/4
  have hCLineLtTheta : cLine A B < theta A / 4 := by
    have hKPos : 0 < K A B := by unfold K; positivity
    have hDPos : 0 < dStar A := by unfold dStar; positivity
    have hA2pos : 0 < A ^ (2 : ℕ) := by positivity
    have hKFour : 4 < K A B := by
      have h1 : A ^ (2 : ℕ) < 1 := by nlinarith
      have h2 : 4 < 4 / A ^ (2 : ℕ) := by
        rw [lt_div_iff₀ hA2pos]; nlinarith
      exact lt_of_lt_of_le h2 (le_max_left _ _)
    have hDStar2 : 2 ≤ dStar A := by
      unfold dStar; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ) from by positivity]
    have hDenom : 32 < (2 : ℝ) ^ (8 : ℕ) * dStar A * K A B := by
      have : (2 : ℝ) ^ (8 : ℕ) = 256 := by norm_num
      nlinarith
    rw [cLine, show theta A / 4 = A ^ (2 : ℕ) / 32 from by rw [theta_eq]; ring]
    exact div_lt_div_of_pos_left hA2pos (by positivity) hDenom
  linarith

theorem headSet_one_line_branch {n : ℕ}
    {A B : ℝ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ) (τ : ℝ)
    (hA : 0 < A) (hB : B < 1) (hTau : τ = 1 ∨ τ = -1)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0)
    (hTail : finCoeffL2Norm (fun i => aTailFin A a b i -
        τ * bTailFin A a b i) ≤ theta A / 32) :
    finEps qd a b ≥ cLine A B := by
  set H := headSetFin A a b
  apply one_line_branch qd H a b τ hA hB haNorm hbNorm hab
  · -- Entry bounds
    intro i hi j hj hgood
    exact head_entry_bound_fin qd hA hB a b H hi hj hgood
  · exact hTau
  · -- Tail hypothesis: rewrite aTailFin/bTailFin as tailCoeff
    simpa [H, aTailFin, bTailFin] using hTail
  · -- Card bound
    exact headSetFin_card_le_dStar A hA a b haNorm hbNorm

end QuantitativePR
