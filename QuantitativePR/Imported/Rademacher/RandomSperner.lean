import QuantitativePR.Imported.Rademacher.Sperner
import QuantitativePR.Imported.Rademacher.SignInvariance
import QuantitativePR.Imported.IndicatorTails

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-! ## Sign-flip helpers for converting to absolute-value weights -/

/-- Flip sign pattern on coordinates where weight is negative. -/
private def signFlip {n : ℕ} (b : Fin n → ℝ) (ε : Fin n → Bool) : Fin n → Bool :=
  fun i => if 0 ≤ b i then ε i else !ε i

private lemma signFlip_involutive {n : ℕ} (b : Fin n → ℝ) :
    Function.Involutive (signFlip b) := by
  intro ε; ext i; simp [signFlip]; split_ifs <;> simp

private lemma sum_signed_signFlip {n : ℕ} (b : Fin n → ℝ) (ε : Fin n → Bool) :
    ∑ i, signed (ε i) * b i = ∑ i, signed (signFlip b ε i) * |b i| := by
  apply Finset.sum_congr rfl; intro i _
  simp only [signFlip]; split_ifs with h
  · rw [abs_of_nonneg h]
  · push_neg at h; rw [abs_of_neg h]; cases (ε i) <;> simp [signed]

private lemma signFlip_filter_card {n : ℕ} (b : Fin n → ℝ) (t r : ℝ) :
    (Finset.univ.filter (fun ε : Fin n → Bool =>
        |∑ i, signed (ε i) * b i - t| ≤ r)).card =
    (Finset.univ.filter (fun ε : Fin n → Bool =>
        |weightedSignSum (fun i => |b i|) ε - t| ≤ r)).card := by
  apply Finset.card_bij (fun ε _ => signFlip b ε)
  · intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    rw [weightedSignSum, ← sum_signed_signFlip b ε]; exact hε
  · exact fun _ _ _ _ h => (signFlip_involutive b).injective h
  · intro ε' hε'
    refine ⟨signFlip b ε', ?_, signFlip_involutive b ε'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε' ⊢
    rw [sum_signed_signFlip b (signFlip b ε')]
    simp_rw [signFlip_involutive b ε']
    rw [weightedSignSum] at hε'; exact hε'

/-! ## Fiber counting: partially large weights -/

private lemma weightedSignSum_insertNth {n : ℕ} (j₀ : Fin (n + 1))
    (b : Fin (n + 1) → ℝ) (v : Bool) (ε' : Fin n → Bool) :
    weightedSignSum b (j₀.insertNth v ε') =
      weightedSignSum (b ∘ j₀.succAbove) ε' + signed v * b j₀ := by
  simp only [weightedSignSum]
  rw [Fin.sum_univ_succAbove _ j₀]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp]
  ring

-- to_mathlib: Mathlib.Data.Fin.Tuple.Basic
/-- Fixing coordinate `j₀` in a predicate on `Fin (n+1) → Bool` bijects to `Fin n → Bool`. -/
lemma card_filter_fixed_coord {n : ℕ} (j₀ : Fin (n + 1)) (v : Bool)
    (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun ε : Fin (n + 1) → Bool => P ε ∧ ε j₀ = v)).card =
    (Finset.univ.filter (fun ε' : Fin n → Bool => P (j₀.insertNth v ε'))).card := by
  apply Finset.card_bij (fun ε _ => fun i => ε (j₀.succAbove i))
  · intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    convert hε.1 using 1; rw [← hε.2]; exact (Fin.insertNth_self_removeNth j₀ ε)
  · intro ε₁ hε₁ ε₂ hε₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε₁ hε₂
    ext i; by_cases hi : i = j₀
    · rw [hi, hε₁.2, hε₂.2]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact congr_fun h j
  · intro ε' hε'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε' ⊢
    exact ⟨j₀.insertNth v ε',
      ⟨hε', Fin.insertNth_apply_same (α := fun _ => Bool) j₀ v ε'⟩,
      by ext i; simp [Fin.insertNth_apply_succAbove]⟩

private lemma large_count_succAbove {n : ℕ} (b : Fin (n + 1) → ℝ) (a : ℝ)
    (j₀ : Fin (n + 1)) (hj₀ : ¬(a ≤ b j₀)) :
    (Finset.univ.filter (fun j : Fin n => a ≤ (b ∘ j₀.succAbove) j)).card =
    (Finset.univ.filter (fun j : Fin (n + 1) => a ≤ b j)).card := by
  apply Finset.card_bij (fun j _ => j₀.succAbove j)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact j₀.succAbove_right_injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
    exact ⟨i, by simp [Function.comp, hi, hj], hi⟩

/-- The key counting lemma: when at least 256 nonneg weights are ≥ a > r,
the fraction of sign patterns landing in a short interval is ≤ 1/16.
Proved by induction, peeling off non-large coordinates one at a time. -/
private lemma sign_count_partial_large
    {m : ℕ} (b : Fin m → ℝ) (a r t : ℝ)
    (ha : 0 < a) (hr : r < a) (hb_nn : ∀ j, 0 ≤ b j)
    (hlarge : 256 ≤ (Finset.univ.filter (fun j => a ≤ b j)).card) :
    ((Finset.univ.filter (fun ε : Fin m → Bool =>
        |weightedSignSum b ε - t| ≤ r)).card : ℝ) / (2 : ℝ) ^ m ≤ 1 / 16 := by
  revert b t
  induction m with
  | zero => intro b t _ hlarge; simp at hlarge
  | succ n ih =>
    intro b t hb_nn hlarge
    by_cases hall : ∀ j : Fin (n + 1), a ≤ b j
    · -- All large: use weighted_sign_interval_prob_le_inv_sqrt directly
      have hn : 256 ≤ n + 1 := by
        have h2 := Finset.card_filter_le Finset.univ (fun j : Fin (n + 1) => a ≤ b j)
        simp at h2; omega
      have hI : ∀ x y, x ∈ ({x : ℝ | |x - t| ≤ r} : Set ℝ) →
          y ∈ ({x : ℝ | |x - t| ≤ r} : Set ℝ) → |x - y| < 2 * a := by
        intro x y hx hy
        calc |x - y| = |(x - t) - (y - t)| := by ring_nf
          _ ≤ |x - t| + |y - t| := abs_sub _ _
          _ ≤ r + r := add_le_add hx hy
          _ < 2 * a := by linarith
      exact weighted_sign_interval_prob_le_inv_sqrt (n + 1) b a
        {x | |x - t| ≤ r} hall ha hI hn
    · -- Peel off a non-large coordinate j₀
      push_neg at hall; obtain ⟨j₀, hj₀⟩ := hall
      let b' := b ∘ j₀.succAbove
      have hb'_nn : ∀ j, 0 ≤ b' j := fun j => hb_nn _
      have hlarge' : 256 ≤ (Finset.univ.filter (fun j : Fin n => a ≤ b' j)).card := by
        rw [large_count_succAbove b a j₀ (not_le.mpr hj₀)]; exact hlarge
      -- Split by ε j₀ ∈ {true, false}
      have hsplit : (Finset.univ.filter (fun ε : Fin (n + 1) → Bool =>
          |weightedSignSum b ε - t| ≤ r)).card =
        (Finset.univ.filter (fun ε : Fin (n + 1) → Bool =>
          (|weightedSignSum b ε - t| ≤ r) ∧ ε j₀ = true)).card +
        (Finset.univ.filter (fun ε : Fin (n + 1) → Bool =>
          (|weightedSignSum b ε - t| ≤ r) ∧ ε j₀ = false)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ε
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro h; cases hv : ε j₀ <;> simp [h]
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
        · exact Finset.disjoint_filter.mpr fun ε _ ⟨_, h1⟩ ⟨_, h2⟩ => by cases h1 ▸ h2
      -- Each half bijects to a problem on Fin n
      have hcard_v : ∀ v : Bool,
          (Finset.univ.filter (fun ε : Fin (n + 1) → Bool =>
            (|weightedSignSum b ε - t| ≤ r) ∧ ε j₀ = v)).card =
          (Finset.univ.filter (fun ε' : Fin n → Bool =>
            |weightedSignSum b' ε' - (t - signed v * b j₀)| ≤ r)).card := by
        intro v; rw [card_filter_fixed_coord j₀ v]; congr 1; ext ε'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [weightedSignSum_insertNth]
        change |weightedSignSum b' ε' + signed v * b j₀ - t| ≤ r ↔
             |weightedSignSum b' ε' - (t - signed v * b j₀)| ≤ r
        ring_nf
      -- Apply IH
      have ih_true := ih b' (t - signed true * b j₀) hb'_nn hlarge'
      have ih_false := ih b' (t - signed false * b j₀) hb'_nn hlarge'
      rw [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n from by ring,
          hsplit, Nat.cast_add, hcard_v true, hcard_v false]
      have h2n_pos : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(div_le_iff₀ h2n_pos).mp ih_true, (div_le_iff₀ h2n_pos).mp ih_false]

/-! ## Main theorem: measure-theoretic shell -/

set_option maxHeartbeats 800000 in
-- lintegral + IdentDistrib measure-theoretic averaging over sign patterns
theorem sperner_sign_flip_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (Y : Fin m → Ω → ℝ) (r a t : ℝ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun (m := fun _ => inferInstance) Y μ)
    (hY_symm : ∀ j, μ.map (Y j) = μ.map (fun ω => -(Y j ω)))
    (ha : 0 < a) (hr : r < a)
    (_hm : 256 ≤ m) :
    (μ ({ω | |∑ j, Y j ω - t| ≤ r} ∩
        {ω | 256 ≤ (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card})).toReal
      ≤ 1 / 16 := by
  classical
  let B : Set Ω := {ω | 256 ≤ (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card}
  let E : Set Ω := {ω | |∑ j, Y j ω - t| ≤ r} ∩ B
  -- goodSigns ω = #{ε | |∑ signed(εⱼ) Yⱼ(ω) - t| ≤ r}
  let goodSigns : Ω → Finset (Fin m → Bool) := fun ω =>
    Finset.univ.filter (fun ε =>
      |∑ j, (if ε j then (1 : ℝ) else (-1 : ℝ)) * Y j ω - t| ≤ r)
  -- Pointwise bound: on B, goodSigns(ω)/2^m ≤ 1/16
  have h_good_bound : ∀ ω ∈ B,
      (((goodSigns ω).card : ℝ) / (2 : ℝ) ^ m) ≤ 1 / 16 := by
    intro ω hω
    have hLcard : 256 ≤ (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card := by
      simpa [B] using hω
    have key : (goodSigns ω).card =
        (Finset.univ.filter (fun ε : Fin m → Bool =>
          |weightedSignSum (fun j => |Y j ω|) ε - t| ≤ r)).card := by
      simpa [goodSigns, weightedSignSum, signed] using
        signFlip_filter_card (fun j => Y j ω) t r
    rw [key]
    exact sign_count_partial_large (fun j => |Y j ω|) a r t ha hr
      (fun j => abs_nonneg _) (by convert hLcard using 2)
  -- Sign-flip invariance: ∀ ε, μ(Sε ∩ B) = μ(E)
  let S : (Fin m → Bool) → Set Ω := fun ε =>
    {ω | |∑ j, (if ε j then (1 : ℝ) else (-1 : ℝ)) * Y j ω - t| ≤ r}
  let T : Set (Fin m → ℝ) :=
    {v | |∑ j, v j - t| ≤ r} ∩
    {v | 256 ≤ (Finset.univ.filter (fun j => a ≤ |v j|)).card}
  have abs_signed_mul : ∀ (b : Bool) (x : ℝ),
      |(if b then (1 : ℝ) else -1) * x| = |x| := by
    intro b x; cases b <;> simp
  have hSB_eq_E : ∀ ε : Fin m → Bool,
      μ ((fun ω j => (if ε j then (1 : ℝ) else -1) * Y j ω) ⁻¹' T) =
      μ ((fun ω j => Y j ω) ⁻¹' T) := by
    intro ε
    have hvec := identDistrib_signed_vec hY_indep hY_symm
      (fun j => (hY_meas j).aemeasurable) ε
    have hT_meas : MeasurableSet T := by
      apply MeasurableSet.inter
      · exact measurableSet_le (by fun_prop) measurable_const
      · exact measurableSet_le measurable_const (by
          have h_eq : (fun (v : Fin m → ℝ) =>
              ((Finset.univ.filter (fun j => a ≤ |v j|)).card : ℕ)) =
            fun v => ∑ j : Fin m, if a ≤ |v j| then 1 else 0 := by
            ext v; rw [Finset.card_filter]
          rw [h_eq]
          exact Finset.measurable_sum _ fun j _ =>
            Measurable.ite (measurableSet_le measurable_const
              (measurable_pi_apply j |>.norm)) measurable_const measurable_const)
    exact hvec.measure_mem_eq hT_meas
  have hpreimage_id : (fun ω j => Y j ω) ⁻¹' T = E := by
    ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, T, E, B]
  have hpreimage_signed : ∀ ε : Fin m → Bool,
      (fun ω j => (if ε j then (1 : ℝ) else -1) * Y j ω) ⁻¹' T = S ε ∩ B := by
    intro ε; ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, T, S, B]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨h1, by convert h2 using 2; congr 1; ext j; rw [abs_signed_mul]⟩
    · intro ⟨h1, h2⟩; exact ⟨h1, by convert h2 using 2; congr 1; ext j; rw [abs_signed_mul]⟩
  have hμSB : ∀ ε, μ (S ε ∩ B) = μ E := by
    intro ε; rw [← hpreimage_signed, ← hpreimage_id]; exact hSB_eq_E ε
  -- Averaging step: μ(E) ≤ ∫_B (goodSigns/2^m) dμ
  have hS_meas : ∀ ε, MeasurableSet (S ε) := by
    intro ε; exact measurableSet_le (by fun_prop) measurable_const
  have hB_meas : MeasurableSet B := by
    simp only [B]
    have : ∀ j, MeasurableSet {ω : Ω | a ≤ |Y j ω|} :=
      fun j => measurableSet_le measurable_const (continuous_abs.measurable.comp (hY_meas j))
    exact measurableSet_le measurable_const (by
      have h_eq : (fun ω => ((Finset.univ.filter (fun j => a ≤ |Y j ω|)).card : ℕ)) =
          fun ω => ∑ j : Fin m, if a ≤ |Y j ω| then 1 else 0 := by
        ext ω; rw [Finset.card_filter]
      rw [h_eq]
      exact Finset.measurable_sum _ fun j _ =>
        Measurable.ite (this j) measurable_const measurable_const)
  have hcard_ennreal : ∀ ω, ((goodSigns ω).card : ENNReal) =
      ∑ ε : Fin m → Bool, (S ε).indicator (fun _ : Ω => (1 : ENNReal)) ω := by
    intro ω
    simp only [goodSigns, S, Set.mem_setOf_eq, Set.indicator_apply]
    rw [Finset.card_filter]; push_cast; ring
  have hint_card : ∫⁻ ω in B, ↑(goodSigns ω).card ∂μ =
      ∑ ε : Fin m → Bool, μ (S ε ∩ B) := by
    simp_rw [hcard_ennreal]
    rw [lintegral_finset_sum _ (fun ε _ =>
      Measurable.indicator measurable_const (hS_meas ε))]
    congr 1; ext ε
    simp only [MeasureTheory.lintegral_indicator (hS_meas ε)]
    rw [Measure.restrict_restrict (hS_meas ε)]
    rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm]
  have hsum_eq : ∑ ε : Fin m → Bool, μ (S ε ∩ B) = 2 ^ m * μ E := by
    simp_rw [hμSB]; rw [Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_bool, Fintype.card_fin]
  have hint_eq : ∫⁻ ω in B, ↑(goodSigns ω).card ∂μ = 2 ^ m * μ E := by
    rw [hint_card, hsum_eq]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have h_average :
      μ E ≤ ∫⁻ ω in B, ENNReal.ofReal (((goodSigns ω).card : ℝ) / (2 : ℝ) ^ m) ∂μ := by
    have hofreal_eq : ∀ ω,
        ENNReal.ofReal (((goodSigns ω).card : ℝ) / (2 : ℝ) ^ m) =
        ↑(goodSigns ω).card * ((2 : ENNReal) ^ m)⁻¹ := by
      intro ω
      rw [ENNReal.ofReal_div_of_pos h2m_pos, ENNReal.ofReal_natCast,
        show ENNReal.ofReal ((2 : ℝ) ^ m) = (2 : ENNReal) ^ m from by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
        ENNReal.div_eq_inv_mul, mul_comm]
    simp_rw [hofreal_eq]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
    rw [hint_eq, mul_comm, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), one_mul]
  -- Bound the integral using the pointwise bound
  have h_integral_bound :
      ∫⁻ ω in B, ENNReal.ofReal (((goodSigns ω).card : ℝ) / (2 : ℝ) ^ m) ∂μ
        ≤ ∫⁻ ω in B, ENNReal.ofReal (1 / 16 : ℝ) ∂μ := by
    apply lintegral_mono_ae
    exact (ae_restrict_mem hB_meas).mono fun ω hω =>
      ENNReal.ofReal_le_ofReal (h_good_bound ω hω)
  -- Conclude
  have hμE_le : μ E ≤ ENNReal.ofReal (1 / 16 : ℝ) := by
    calc μ E ≤ ∫⁻ ω in B, ENNReal.ofReal (((goodSigns ω).card : ℝ) / (2 : ℝ) ^ m) ∂μ :=
          h_average
      _ ≤ ∫⁻ ω in B, ENNReal.ofReal (1 / 16 : ℝ) ∂μ := h_integral_bound
      _ = ENNReal.ofReal (1 / 16 : ℝ) * μ B := by simp
      _ ≤ ENNReal.ofReal (1 / 16 : ℝ) * 1 := by
          gcongr; calc μ B ≤ μ Set.univ := measure_mono (by intro ω _; simp)
            _ = 1 := by simp
      _ = ENNReal.ofReal (1 / 16 : ℝ) := by simp
  calc (μ ({ω | |∑ j, Y j ω - t| ≤ r} ∩
        {ω | 256 ≤ (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card})).toReal
      = (μ E).toReal := rfl
    _ ≤ (ENNReal.ofReal (1 / 16 : ℝ)).toReal :=
        ENNReal.toReal_mono (by simp) hμE_le
    _ = 1 / 16 := by simp

end QuantitativePR
