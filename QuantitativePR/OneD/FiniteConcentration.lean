import QuantitativePR.OneD.Blocks
import QuantitativePR.Imported.Symmetrization
import QuantitativePR.Imported.IndicatorTails
import QuantitativePR.Imported.Rademacher.RandomSperner
import QuantitativePR.Imported.L2Theory
import QuantitativePR.Imported.ElementaryBounds

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

private lemma sqrt_one_eighth_lt : Real.sqrt (1 / 8) < 3 / 8 := by
  rw [show (3 : ℝ) / 8 = Real.sqrt ((3/8)^2) from by
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/8)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma le_three_eighths_of_sq_le (x : ℝ) (hx : 0 ≤ x)
    (h : x ^ (2 : ℕ) ≤ 1 / 8) : x ≤ 3 / 8 := by
  have : x = Real.sqrt (x ^ (2 : ℕ)) := (Real.sqrt_sq hx).symm
  linarith [Real.sqrt_le_sqrt h, sqrt_one_eighth_lt]

private lemma smallBallMass_le_concFn'
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (r t : ℝ) :
    smallBallMass μ X r t ≤ concFn μ X r := by
  unfold concFn
  apply le_csSup
  · exact ⟨1, by
      rintro _ ⟨s', rfl⟩; unfold smallBallMass
      calc (μ {ω | |X ω - s'| ≤ r}).toReal
          ≤ (μ Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by rw [measure_univ]; simp⟩
  · exact ⟨t, rfl⟩

private lemma iIndepFun_disjoint_blockSums
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n m : ℕ} (D : Fin n → Ω → ℝ) (c : Fin n → ℝ)
    (G : Fin m → Finset (Fin n))
    (hD_indep : iIndepFun (m := fun _ => inferInstance) D μ)
    (hD_meas : ∀ i, Measurable (D i))
    (hG_disj : Pairwise fun j k => Disjoint (G j) (G k)) :
    iIndepFun (m := fun _ => inferInstance)
      (fun j (ω : Ω) => ∑ i ∈ G j, c i * D i ω) μ := by
  rw [iIndepFun_iff_iIndep]
  apply iIndep_of_iIndep_of_le
    (m₂ := fun j => ⨆ i ∈ (G j : Set (Fin n)),
      MeasurableSpace.comap (D i) inferInstance)
  · rw [iIndep_iff]
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S' hj ih =>
      have h_inter : ⋂ i ∈ (insert j S' : Finset _), f i =
          f j ∩ ⋂ i ∈ S', f i := by
        ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
        exact ⟨fun h => ⟨h j (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩,
          fun ⟨hj', hs⟩ i hi => hi.elim (fun h => h ▸ hj') (hs i)⟩
      rw [h_inter, Finset.prod_insert hj]
      have h_disj_set : Disjoint (G j : Set (Fin n))
          (⋃ k ∈ (S' : Set (Fin m)), (G k : Set (Fin n))) := by
        simp only [Set.disjoint_left, Finset.mem_coe, Set.mem_iUnion]
        intro i hi ⟨k, hk, hik⟩
        have hjk : j ≠ k := by intro h; subst h; exact hj hk
        exact Finset.disjoint_left.mp (hG_disj hjk) hi hik
      have h_pair := indep_iSup_of_disjoint
        (fun i => (hD_meas i).comap_le) hD_indep.iIndep h_disj_set
      have hmeas_inter :
          MeasurableSet[⨆ i ∈ (⋃ k ∈ (S' : Set (Fin m)),
            (G k : Set (Fin n))),
            MeasurableSpace.comap (D i) inferInstance]
          (⋂ k ∈ S', f k) := by
        apply MeasurableSet.biInter (Finset.countable_toSet S')
        intro k hk
        exact (iSup₂_le (fun i (hi : i ∈ (G k : Set (Fin n))) =>
          le_iSup₂ (f := fun (i' : Fin n)
            (_ : i' ∈ (⋃ k' ∈ (S' : Set (Fin m)),
              (G k' : Set (Fin n)))) =>
            MeasurableSpace.comap (D i') inferInstance) i
          (Set.mem_biUnion (Finset.mem_coe.mpr hk) hi))) _
          (hf k (Finset.mem_insert_of_mem hk))
      have h_eq := (Indep_iff _ _ μ).mp h_pair _ _
        (hf j (Finset.mem_insert_self j S')) hmeas_inter
      rw [h_eq]
      congr 1
      exact ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
  · intro j
    rw [← measurable_iff_comap_le]
    apply Finset.measurable_sum
    intro i hi
    exact (measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun (i' : Fin n) (_ : i' ∈ (G j : Set (Fin n))) =>
        MeasurableSpace.comap (D i') inferInstance)
        i (Finset.mem_coe.mpr hi))).const_mul _

private lemma block_two_sided_mass
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (hA : 0 < A)
    (a : Fin n → ℝ) (s : ℝ) (hs_pos : 0 < s)
    (G_j : Finset (Fin n))
    (hG_lower : etaBlock A s ≤ ∑ i ∈ G_j, a i ^ (2 : ℕ))
    (hG_nonempty : G_j.Nonempty) :
    letI := qd.mΩ
    let D : Fin n → qd.Ω × qd.Ω → ℝ := fun i p => qd.ξ i p.1 - qd.ξ i p.2
    let a₀ := (A / 16) * Real.sqrt (etaBlock A s)
    (A : ℝ) ^ (2 : ℕ) / 256 ≤
      ((qd.μ.prod qd.μ) {p | a₀ ≤ |∑ i ∈ G_j, a i * D i p|}).toReal := by
  haveI := qd.isProbabilityMeasure
  letI := qd.mΩ
  set W : qd.Ω → ℝ := fun ω => ∑ i ∈ G_j, a i * qd.ξ i ω with hW_def
  set thresh := (A / 16) * Real.sqrt (∑ i ∈ G_j, a i ^ (2 : ℕ))
  have h_thresh_ge : (A / 16) * Real.sqrt (etaBlock A s) ≤ thresh :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG_lower) (by positivity)
  set m := G_j.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hG_nonempty
  set e := G_j.equivFin
  set ξ' : Fin m → qd.Ω → ℝ := fun k => qd.ξ (e.symm k)
  set c' : Fin m → ℝ := fun k => a (e.symm k)
  have h_sum_sq : ∑ k : Fin m, c' k ^ (2 : ℕ) = ∑ i ∈ G_j, a i ^ (2 : ℕ) := by
    conv_rhs => rw [← G_j.sum_coe_sort (fun i => a i ^ (2 : ℕ))]
    exact e.symm.sum_comp (fun i : G_j => a i ^ (2 : ℕ))
  have h_sum_prod : ∀ ω, ∑ k : Fin m, c' k * ξ' k ω = W ω := by
    intro ω; change _ = ∑ i ∈ G_j, a i * qd.ξ i ω
    rw [← G_j.sum_coe_sort (fun i => a i * qd.ξ i ω)]
    exact e.symm.sum_comp (fun i : G_j => a i * qd.ξ i ω)
  have h_indep' : iIndepFun (m := fun _ => inferInstance) ξ' qd.μ := by
    have : Function.Injective (fun k : Fin m => (e.symm k : Fin n)) :=
      Subtype.val_injective.comp e.symm.injective
    exact qd.indep.precomp this
  have h_meas' : ∀ k, Measurable (ξ' k) := fun k => qd.measurable_ξ _
  have h_mean' : ∀ k, ∫ ω, ξ' k ω ∂qd.μ = 0 := fun k => qd.mean_zero _
  have h_l2' : ∀ k, ∫ ω, (ξ' k ω) ^ (2 : ℕ) ∂qd.μ = 1 := fun k => qd.second_moment _
  have h_l1' : ∀ k, A ≤ ∫ ω, |ξ' k ω| ∂qd.μ := fun k => qd.l1_lower _
  have h_pos_tail :
      (qd.μ {ω | thresh ≤ W ω}).toReal ≥ A ^ (2 : ℕ) / 256 := by
    have key := finite_projected_sum_two_sided_mass qd.μ ξ' c' A
      h_indep' h_meas' h_mean' h_l2' h_l1' hA hm_pos
    simp only [h_sum_sq] at key
    have heq : {ω | thresh ≤ ∑ i : Fin m, c' i * ξ' i ω} = {ω | thresh ≤ W ω} := by
      ext ω; simp only [Set.mem_setOf_eq, h_sum_prod]
    rw [heq] at key; linarith
  have h_neg_tail :
      (qd.μ {ω | thresh ≤ -W ω}).toReal ≥ A ^ (2 : ℕ) / 256 := by
    set c'' : Fin m → ℝ := fun k => -(c' k)
    have h_sum_sq'' : ∑ k : Fin m, c'' k ^ (2 : ℕ) = ∑ i ∈ G_j, a i ^ (2 : ℕ) := by
      simp_rw [c'', neg_pow_two]; exact h_sum_sq
    have h_sum_prod'' : ∀ ω, ∑ k : Fin m, c'' k * ξ' k ω = -W ω := by
      intro ω; simp_rw [c'', neg_mul, Finset.sum_neg_distrib, h_sum_prod]
    have key := finite_projected_sum_two_sided_mass qd.μ ξ' c'' A
      h_indep' h_meas' h_mean' h_l2' h_l1' hA hm_pos
    simp only [h_sum_sq''] at key
    have heq : {ω | thresh ≤ ∑ i : Fin m, c'' i * ξ' i ω} = {ω | thresh ≤ -W ω} := by
      ext ω; simp only [Set.mem_setOf_eq, h_sum_prod'']
    rw [heq] at key; linarith
  set S_pos := {ω : qd.Ω | thresh ≤ W ω}
  set S_neg := {ω : qd.Ω | thresh ≤ -W ω}
  set T_nonneg := {ω : qd.Ω | 0 ≤ W ω}
  set T_nonpos := {ω : qd.Ω | W ω ≤ 0}
  have hW_meas : Measurable W :=
    Finset.measurable_sum _ fun i _ => (qd.measurable_ξ i).const_mul _
  have hS_pos_meas : MeasurableSet S_pos := measurableSet_le measurable_const hW_meas
  have hS_neg_meas : MeasurableSet S_neg := measurableSet_le measurable_const hW_meas.neg
  have hT_nonneg_meas : MeasurableSet T_nonneg := measurableSet_le measurable_const hW_meas
  have hT_nonpos_meas : MeasurableSet T_nonpos := measurableSet_le hW_meas measurable_const
  have hW_diff : ∀ ω₁ ω₂ : qd.Ω,
      ∑ i ∈ G_j, a i * (qd.ξ i ω₁ - qd.ξ i ω₂) = W ω₁ - W ω₂ := by
    intro ω₁ ω₂; simp only [hW_def, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
  have h_thresh_pos : 0 < thresh := by
    have heta_pos : 0 < etaBlock A s := by
      unfold etaBlock
      exact div_pos hs_pos
        (mul_pos (by norm_num)
          (by exact_mod_cast Nat.ceil_pos.mpr (by positivity)))
    linarith [mul_pos (div_pos hA (by norm_num : (0:ℝ) < 16)) (Real.sqrt_pos.mpr heta_pos)]
  have h_sub1 : ∀ p : qd.Ω × qd.Ω, p ∈ S_pos ×ˢ T_nonpos →
      (A / 16) * Real.sqrt (etaBlock A s) ≤
        |∑ i ∈ G_j, a i * (qd.ξ i p.1 - qd.ξ i p.2)| := by
    intro ⟨ω₁, ω₂⟩ ⟨h1, h2⟩; rw [hW_diff]
    calc (A / 16) * Real.sqrt (etaBlock A s) ≤ thresh := h_thresh_ge
      _ ≤ W ω₁ - W ω₂ := by linarith [show thresh ≤ W ω₁ from h1, show W ω₂ ≤ 0 from h2]
      _ ≤ |W ω₁ - W ω₂| := le_abs_self _
  have h_sub2 : ∀ p : qd.Ω × qd.Ω, p ∈ S_neg ×ˢ T_nonneg →
      (A / 16) * Real.sqrt (etaBlock A s) ≤
        |∑ i ∈ G_j, a i * (qd.ξ i p.1 - qd.ξ i p.2)| := by
    intro ⟨ω₁, ω₂⟩ ⟨h1, h2⟩; rw [hW_diff]
    calc (A / 16) * Real.sqrt (etaBlock A s) ≤ thresh := h_thresh_ge
      _ ≤ W ω₂ - W ω₁ := by linarith [show thresh ≤ -(W ω₁) from h1, show 0 ≤ W ω₂ from h2]
      _ ≤ |W ω₂ - W ω₁| := le_abs_self _
      _ = |W ω₁ - W ω₂| := abs_sub_comm _ _
  have h_disjoint : Disjoint (S_pos ×ˢ T_nonpos) (S_neg ×ˢ T_nonneg) := by
    rw [Set.disjoint_left]
    intro ⟨ω₁, _⟩ ⟨h1, _⟩ ⟨h3, _⟩; linarith [show thresh ≤ W ω₁ from h1,
      show thresh ≤ -(W ω₁) from h3]
  have h_prod1 : (qd.μ.prod qd.μ) (S_pos ×ˢ T_nonpos) =
      qd.μ S_pos * qd.μ T_nonpos := Measure.prod_prod S_pos T_nonpos
  have h_prod2 : (qd.μ.prod qd.μ) (S_neg ×ˢ T_nonneg) =
      qd.μ S_neg * qd.μ T_nonneg := Measure.prod_prod S_neg T_nonneg
  have h_cover : qd.μ T_nonpos + qd.μ T_nonneg ≥ 1 := by
    have h_union : T_nonpos ∪ T_nonneg = Set.univ := by
      ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases le_total (W ω) 0 with h | h
      · left; exact h
      · right; exact h
    calc qd.μ T_nonpos + qd.μ T_nonneg
        ≥ qd.μ (T_nonpos ∪ T_nonneg) := measure_union_le _ _
      _ = qd.μ Set.univ := by rw [h_union]
      _ = 1 := measure_univ
  have h_union_sub : (S_pos ×ˢ T_nonpos) ∪ (S_neg ×ˢ T_nonneg) ⊆
      {p : qd.Ω × qd.Ω | (A / 16) * Real.sqrt (etaBlock A s) ≤
        |∑ i ∈ G_j, a i * (qd.ξ i p.1 - qd.ξ i p.2)|} := by
    intro p hp; rcases hp with hp1 | hp2
    · exact h_sub1 p hp1
    · exact h_sub2 p hp2
  have h_ne_top_1 : qd.μ S_pos * qd.μ T_nonpos ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h_ne_top_2 : qd.μ S_neg * qd.μ T_nonneg ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  calc A ^ (2 : ℕ) / 256
      ≤ (qd.μ S_pos).toReal * (qd.μ T_nonpos).toReal +
        (qd.μ S_neg).toReal * (qd.μ T_nonneg).toReal := by
        have hc : 1 ≤ (qd.μ T_nonpos).toReal + (qd.μ T_nonneg).toReal := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h_cover
        nlinarith [ENNReal.toReal_nonneg (a := qd.μ T_nonpos),
                   ENNReal.toReal_nonneg (a := qd.μ T_nonneg)]
    _ = ((qd.μ.prod qd.μ) (S_pos ×ˢ T_nonpos)).toReal +
        ((qd.μ.prod qd.μ) (S_neg ×ˢ T_nonneg)).toReal := by
        rw [h_prod1, h_prod2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    _ = ((qd.μ.prod qd.μ) ((S_pos ×ˢ T_nonpos) ∪ (S_neg ×ˢ T_nonneg))).toReal := by
        rw [measure_union h_disjoint (hS_neg_meas.prod hT_nonneg_meas)]
        rw [ENNReal.toReal_add
          (by rw [h_prod1]; exact h_ne_top_1) (by rw [h_prod2]; exact h_ne_top_2)]
    _ ≤ ((qd.μ.prod qd.μ)
          {p | (A / 16) * Real.sqrt (etaBlock A s) ≤
            |∑ i ∈ G_j, a i * (qd.ξ i p.1 - qd.ξ i p.2)|}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_union_sub)

private lemma smallBallMass_sum_symmetric_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M_blocks : ℕ} (Y : Fin M_blocks → Ω → ℝ) (r a : ℝ)
    (hY_indep : iIndepFun (m := fun _ => inferInstance) Y μ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_symm : ∀ j, μ.map (Y j) = μ.map (fun ω => -(Y j ω)))
    (hEK_sum : 1024 ≤ ∑ j, (μ {ω | a ≤ |Y j ω|}).toReal)
    (hM : 256 ≤ M_blocks)
    (hr : 2 * r < 2 * a) (ha : 0 < a) :
    ∀ t, smallBallMass μ (fun ω => ∑ j, Y j ω) r t ≤ 1 / 8 := by
  intro t
  unfold smallBallMass
  set K := fun ω => (Finset.univ.filter (fun j => a ≤ |Y j ω|)).card
  set S := {ω | |∑ j, Y j ω - t| ≤ r}
  -- P(S) ≤ P(S ∩ {K≥256}) + P(K<256) ≤ 1/16 + 1/16 = 1/8
  have h_sign_flip_avg : (μ S).toReal ≤ 1 / 16 + (μ {ω | K ω < 256}).toReal := by
    have h_split : μ S ≤ μ (S ∩ {ω | 256 ≤ K ω}) + μ {ω | K ω < 256} := by
      calc μ S ≤ μ ((S ∩ {ω | 256 ≤ K ω}) ∪ {ω | K ω < 256}) :=
            measure_mono (fun ω hω => by
              by_cases hK : 256 ≤ K ω
              · left; exact ⟨hω, hK⟩
              · right; push_neg at hK; exact hK)
        _ ≤ μ (S ∩ {ω | 256 ≤ K ω}) + μ {ω | K ω < 256} := measure_union_le _ _
    have h_sperner_bound : μ (S ∩ {ω | 256 ≤ K ω}) ≤ ENNReal.ofReal (1 / 16) := by
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by norm_num)]
      exact sperner_sign_flip_bound μ Y r a t hY_meas hY_indep hY_symm ha
        (by linarith [hr]) hM
    have hne1 : μ (S ∩ {ω | 256 ≤ K ω}) ≠ ⊤ := measure_ne_top μ _
    have hne2 : μ {ω | K ω < 256} ≠ ⊤ := measure_ne_top μ _
    calc (μ S).toReal
        ≤ (μ (S ∩ {ω | 256 ≤ K ω}) + μ {ω | K ω < 256}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h_split
      _ = (μ (S ∩ {ω | 256 ≤ K ω})).toReal + (μ {ω | K ω < 256}).toReal :=
          ENNReal.toReal_add hne1 hne2
      _ ≤ 1 / 16 + (μ {ω | K ω < 256}).toReal := by
          linarith [ENNReal.toReal_le_of_le_ofReal (by norm_num : (0:ℝ) ≤ 1/16) h_sperner_bound]
  have h_chebyshev : (μ {ω | K ω < 256}).toReal ≤ 1 / 16 :=
    chebyshev_active_count' μ Y a hY_indep hY_meas hEK_sum
  linarith

theorem symmetrized_small_ball_le
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (_hB : B < 1)
    (s : ℝ) (a : Fin n → ℝ)
    (hs_pos : 0 < s)
    (hs : s ≤ ∑ i, a i ^ (2 : ℕ))
    (hmax : ∀ i, |a i| ≤ lambda0 A s) :
    letI := qd.mΩ
    concFn qd.μ (finLinComb qd a) (r0 A s) ≤ 3 / 8 := by
  haveI := qd.isProbabilityMeasure
  letI := qd.mΩ
  have hn_pos : 0 < n := by
    by_contra h; push_neg at h; interval_cases n
    simp at hs; linarith
  have hA1 : A < 1 := qd.A_lt_one
  have hmax_sq : ∀ i, a i ^ (2 : ℕ) ≤ etaBlock A s := by
    intro i
    have h := hmax i
    have hab := abs_le.mp h
    calc a i ^ (2 : ℕ) ≤ lambda0 A s ^ (2 : ℕ) := sq_le_sq' (by linarith [hab.1]) hab.2
      _ ≤ etaBlock A s := by
          unfold lambda0 etaBlock M
          have hA2 : 0 < A ^ (2 : ℕ) := by positivity
          have hM_pos : (0 : ℝ) < ↑⌈(2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ)⌉₊ := by
            exact_mod_cast Nat.ceil_pos.mpr (by positivity)
          have hceil : (↑⌈(2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ)⌉₊ : ℝ) ≤
              (2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ) + 1 :=
            le_of_lt (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^18 / A^2))
          rw [show (A * Real.sqrt s / 2048) ^ 2 = A ^ 2 * s / 2048 ^ 2 from by
            rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le]]
          rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2048 ^ (2:ℕ)) (by positivity)]
          have h1 : A ^ 2 * s * (4 * (↑⌈2 ^ 18 / A ^ 2⌉₊ : ℝ)) ≤
              A ^ 2 * s * (4 * (2 ^ 18 / A ^ 2 + 1)) := by gcongr
          have h2 : A ^ 2 * s * (4 * (2 ^ 18 / A ^ 2 + 1)) =
              s * (2 ^ 20 + 4 * A ^ 2) := by field_simp; ring
          have h3 : A ^ 2 * s * (4 * ↑⌈2 ^ 18 / A ^ 2⌉₊) ≤ s * (2 ^ 20 + 4 * A ^ 2) :=
            le_trans h1 (le_of_eq h2)
          have h4 : s * (2 ^ 20 + 4 * A ^ 2) ≤ s * 2048 ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ hs_pos.le
            have : A ^ 2 < 1 := by nlinarith [sq_abs A]
            norm_num; linarith
          linarith
  obtain ⟨G, hG_disj, hG_lower, hG_upper⟩ :=
    exists_block_partition_with_bounds A s a hA hs_pos hs hmax_sq
  unfold concFn
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  -- Via unsymmetrization: smallBallMass(W, r0, t)^2 ≤ P_prod(|W1-W2| ≤ 2*r0) ≤ 1/8
  apply le_three_eighths_of_sq_le _ (by exact ENNReal.toReal_nonneg)
  set W := finLinComb qd a with hW_def
  set r := r0 A s
  unfold smallBallMass
  have hW_meas : Measurable W :=
    Finset.measurable_sum _ fun i _ => (qd.measurable_ξ i).const_mul _
  have h_unsym := unsymmetrization_product_space qd.μ W r t hW_meas
  have h1 : (qd.μ {ω | |W ω - t| ≤ r}).toReal ^ (2 : ℕ) ≤
      ((qd.μ.prod qd.μ) {p | |W p.1 - W p.2| ≤ 2 * r}).toReal := by
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h_unsym
  suffices h2 : ((qd.μ.prod qd.μ) {p | |W p.1 - W p.2| ≤ 2 * r}).toReal ≤ 1 / 8 by
    linarith
  set D : Fin n → qd.Ω × qd.Ω → ℝ := fun i p => qd.ξ i p.1 - qd.ξ i p.2
  set Y : Fin (M A) → qd.Ω × qd.Ω → ℝ := fun j p => ∑ i ∈ G j, a i * D i p
  set covered : Finset (Fin n) := Finset.univ.biUnion G
  set T : qd.Ω × qd.Ω → ℝ := fun p => ∑ i ∈ Finset.univ \ covered, a i * D i p
  have hW_diff : ∀ p : qd.Ω × qd.Ω, W p.1 - W p.2 =
      ∑ i : Fin n, a i * (qd.ξ i p.1 - qd.ξ i p.2) := by
    intro p; simp only [hW_def, finLinComb, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
  have hdecomp : ∀ p : qd.Ω × qd.Ω, W p.1 - W p.2 = (∑ j, Y j p) + T p := by
    intro p
    have h1 : W p.1 - W p.2 = ∑ i : Fin n, a i * D i p := hW_diff p
    have h2 : ∑ i : Fin n, a i * D i p =
        ∑ i ∈ covered, a i * D i p + ∑ i ∈ Finset.univ \ covered, a i * D i p :=
      by rw [← Finset.sum_sdiff (Finset.subset_univ covered)]; ring
    have h3 : ∑ i ∈ covered, a i * D i p = ∑ j, Y j p := by
      simp only [Y, covered]
      rw [Finset.sum_biUnion (fun i _ j _ hij => hG_disj hij)]
    linarith [h1, h2, h3]
  have hset_eq : {p | |W p.1 - W p.2| ≤ 2 * r} = {p | |(∑ j, Y j p) + T p| ≤ 2 * r} := by
    ext p; simp [hdecomp p]
  rw [hset_eq]
  have hD_meas : ∀ i : Fin n, Measurable (D i) :=
    fun i => ((qd.measurable_ξ i).comp measurable_fst).sub
      ((qd.measurable_ξ i).comp measurable_snd)
  have hY_meas : ∀ j, Measurable (Y j) :=
    fun j => Finset.measurable_sum _ fun i _ => (hD_meas i).const_mul _
  have hSumY_meas : Measurable (fun p => ∑ j, Y j p) :=
    Finset.measurable_sum _ fun j _ => hY_meas j
  have hT_meas : Measurable T :=
    Finset.measurable_sum _ fun i _ => (hD_meas i).const_mul _
  have hD_indep : iIndepFun (m := fun _ => inferInstance) D (qd.μ.prod qd.μ) :=
    iIndepFun_differences qd.μ (fun i => qd.ξ i) qd.indep (fun i => qd.measurable_ξ i)
  have hBT_indep : IndepFun (fun p => ∑ j, Y j p) T (qd.μ.prod qd.μ) := by
    suffices h : IndepFun
        (fun p => ∑ i ∈ covered, a i * D i p)
        (fun p => ∑ i ∈ Finset.univ \ covered, a i * D i p) (qd.μ.prod qd.μ) by
      convert h using 1
      ext p; simp only [Y, covered]
      rw [Finset.sum_biUnion (fun i _ j _ hij => hG_disj hij)]
    have h_tuple := hD_indep.indepFun_finset covered (Finset.univ \ covered)
      (Finset.disjoint_sdiff) (fun i => hD_meas i)
    let g₁ : (↥covered → ℝ) → ℝ := fun v => ∑ i : ↥covered, a ↑i * v i
    let g₂ : (↥(Finset.univ \ covered) → ℝ) → ℝ :=
      fun v => ∑ i : ↥(Finset.univ \ covered), a ↑i * v i
    have hg₁ : Measurable g₁ :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    have hg₂ : Measurable g₂ :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    have h_comp := h_tuple.comp hg₁ hg₂
    have heq1 : (fun p => ∑ i ∈ covered, a i * D i p) =
        g₁ ∘ (fun p (i : ↥covered) => D ↑i p) := by
      ext p; simp only [g₁, Function.comp]; exact (Finset.sum_coe_sort _ _).symm
    have heq2 : (fun p => ∑ i ∈ Finset.univ \ covered, a i * D i p) =
        g₂ ∘ (fun p (i : ↥(Finset.univ \ covered)) => D ↑i p) := by
      ext p; simp only [g₂, Function.comp]; exact (Finset.sum_coe_sort _ _).symm
    rw [heq1, heq2]; exact h_comp
  have h_concFn_le : concFn (qd.μ.prod qd.μ) (fun p => (∑ j, Y j p) + T p) (2 * r) ≤
      concFn (qd.μ.prod qd.μ) (fun p => ∑ j, Y j p) (2 * r) :=
    concFn_add_indep_le _ _ _ _ hSumY_meas hT_meas hBT_indep
  have h_sbm_le : ((qd.μ.prod qd.μ) {p | |(∑ j, Y j p) + T p| ≤ 2 * r}).toReal ≤
      concFn (qd.μ.prod qd.μ) (fun p => (∑ j, Y j p) + T p) (2 * r) := by
    have : {p | |(∑ j, Y j p) + T p| ≤ 2 * r} =
        {p | |(fun p => (∑ j, Y j p) + T p) p - 0| ≤ 2 * r} := by ext p; simp
    rw [this]; exact smallBallMass_le_concFn' _ _ _ _
  suffices h_concFn_blocks : concFn (qd.μ.prod qd.μ) (fun p => ∑ j, Y j p) (2 * r) ≤ 1 / 8 by
    linarith
  unfold concFn
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t', rfl⟩; dsimp only
  set a₀ := (A / 16) * Real.sqrt (etaBlock A s)
  have hY_indep : iIndepFun (m := fun _ => inferInstance) Y (qd.μ.prod qd.μ) :=
    iIndepFun_disjoint_blockSums _ D a G hD_indep hD_meas hG_disj
  -- Symmetry: swapping (p.1,p.2) negates each Y_j since D_i flips sign
  have hY_symm : ∀ j, (qd.μ.prod qd.μ).map (Y j) =
      (qd.μ.prod qd.μ).map (fun p => -(Y j p)) := by
    intro j
    have h_neg : ∀ p : qd.Ω × qd.Ω, Y j (p.2, p.1) = -(Y j p) := by
      intro p; simp only [Y, D]; rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
    have h_swap : (qd.μ.prod qd.μ).map Prod.swap = qd.μ.prod qd.μ :=
      Measure.prod_swap ..
    calc (qd.μ.prod qd.μ).map (Y j)
        = ((qd.μ.prod qd.μ).map Prod.swap).map (Y j) := by rw [h_swap]
      _ = (qd.μ.prod qd.μ).map (Y j ∘ Prod.swap) := by
          rw [Measure.map_map (hY_meas j) measurable_swap]
      _ = (qd.μ.prod qd.μ).map (fun p => -(Y j p)) := by
          congr 1; ext p; exact h_neg p
  have hη_pos : 0 < etaBlock A s := by
    unfold etaBlock; exact div_pos hs_pos
      (mul_pos (by norm_num) (by exact_mod_cast Nat.ceil_pos.mpr (by positivity)))
  have hG_nonempty : ∀ j, (G j).Nonempty := by
    intro j
    by_contra h
    have hempty : G j = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have := hG_lower j
    rw [hempty] at this
    simp at this; linarith
  have h_mass : ∀ j, ((qd.μ.prod qd.μ) {p | a₀ ≤ |Y j p|}).toReal ≥ A ^ (2 : ℕ) / 256 := by
    intro j
    exact block_two_sided_mass qd hA a s hs_pos (G j) (hG_lower j) (hG_nonempty j)
  have hEK_sum : 1024 ≤ ∑ j, ((qd.μ.prod qd.μ) {p | a₀ ≤ |Y j p|}).toReal := by
    calc 1024 ≤ (M A : ℝ) * (A ^ (2 : ℕ) / 256) := by
          have hM : (2 : ℝ) ^ 18 / A ^ 2 ≤ (M A : ℝ) := by
            change (2:ℝ) ^ 18 / A ^ 2 ≤ ↑(Nat.ceil ((2:ℝ) ^ 18 / A ^ 2))
            exact Nat.le_ceil _
          have hA2 : (0:ℝ) < A ^ 2 := by positivity
          have h1 : (2:ℝ) ^ 18 / A ^ 2 * (A ^ 2 / 256) = 1024 := by
            field_simp; ring
          nlinarith [mul_le_mul_of_nonneg_right hM
            (div_nonneg (sq_nonneg A) (by norm_num : (0:ℝ) ≤ 256))]
      _ ≤ ∑ j, ((qd.μ.prod qd.μ) {p | a₀ ≤ |Y j p|}).toReal := by
          calc (M A : ℝ) * (A ^ (2 : ℕ) / 256)
              = ∑ _ : Fin (M A), (A ^ (2 : ℕ) / 256) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ j, ((qd.μ.prod qd.μ) {p | a₀ ≤ |Y j p|}).toReal :=
                Finset.sum_le_sum fun j _ => by linarith [h_mass j]
  have hM_ge : 256 ≤ M A := by
    have hM : (2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ) ≤ (M A : ℝ) := by
      change (2:ℝ) ^ 18 / A ^ 2 ≤ ↑(Nat.ceil ((2:ℝ) ^ 18 / A ^ 2))
      exact Nat.le_ceil _
    have : (256 : ℝ) ≤ (M A : ℝ) := by
      calc (256 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ) := by
            rw [le_div_iff₀ (by positivity : (0:ℝ) < A ^ 2)]
            have : A ^ 2 < 1 := by nlinarith [sq_abs A]
            nlinarith
        _ ≤ (M A : ℝ) := hM
    exact_mod_cast this
  have ha₀_pos : 0 < a₀ := by
    change 0 < A / 16 * Real.sqrt (etaBlock A s)
    exact mul_pos (div_pos hA (by norm_num)) (Real.sqrt_pos.mpr hη_pos)
  have hr_lt : 2 * (2 * r) < 2 * a₀ := by
    -- Compare via squares since both sides are positive
    suffices h : 2 * r < a₀ by linarith
    have h2r_pos : 0 < 2 * r := by change 0 < 2 * r0 A s; unfold r0; positivity
    rw [← Real.sqrt_sq h2r_pos.le, ← Real.sqrt_sq ha₀_pos.le]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have ha₀_sq : a₀ ^ 2 = (A / 16) ^ 2 * etaBlock A s := by
      change (A / 16 * Real.sqrt (etaBlock A s)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt hη_pos.le]
    rw [ha₀_sq]
    have h2r_sq : (2 * r) ^ 2 = 4 * (r0 A s) ^ 2 := by ring
    rw [h2r_sq]
    unfold r0
    rw [show (A ^ 2 * Real.sqrt s / 65536) ^ 2 = A ^ 4 * s / 65536 ^ 2 from by
      rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring]
    unfold etaBlock M
    have hceil_pos : (0 : ℝ) < ↑⌈(2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ)⌉₊ := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    have hceil : (↑⌈(2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ)⌉₊ : ℝ) ≤
        (2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^18 / A^2))
    rw [show 4 * (A ^ 4 * s / 65536 ^ 2) = 4 * A ^ 4 * s / 65536 ^ 2 from by ring,
        show (A / 16) ^ 2 * (s / (4 * ↑⌈2 ^ 18 / A ^ 2⌉₊)) =
          A ^ 2 * s / (256 * (4 * ↑⌈2 ^ 18 / A ^ 2⌉₊)) from by ring]
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 65536 ^ 2)
      (by positivity : (0:ℝ) < 256 * (4 * ↑⌈2 ^ 18 / A ^ 2⌉₊))]
    have h1 : 4 * A ^ 4 * s * (256 * (4 * ↑⌈2 ^ 18 / A ^ 2⌉₊)) ≤
        4 * A ^ 4 * s * (256 * (4 * (2 ^ 18 / A ^ 2 + 1))) := by gcongr
    have h2 : 4 * A ^ 4 * s * (256 * (4 * (2 ^ 18 / A ^ 2 + 1))) =
        s * (A ^ 2 * 2 ^ 30 + 4096 * A ^ 4) := by field_simp; ring
    have h3 : s * (A ^ 2 * 2 ^ 30 + 4096 * A ^ 4) < s * (A ^ 2 * 65536 ^ 2) := by
      apply mul_lt_mul_of_pos_left _ hs_pos
      have hA2 : A ^ 2 < 1 := by nlinarith [sq_abs A]
      nlinarith
    linarith
  exact smallBallMass_sum_symmetric_le _ Y (2 * r) a₀ hY_indep hY_meas hY_symm
    hEK_sum hM_ge hr_lt ha₀_pos t'

theorem finite_concentration'
    {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (hA : 0 < A) (hB : B < 1)
    (s : ℝ) (a : Fin n → ℝ)
    (hs_pos : 0 < s)
    (hs : s ≤ ∑ i, a i ^ (2 : ℕ))
    (hmax : ∀ i, |a i| ≤ lambda0 A s) :
    letI := qd.mΩ
    ∀ t : ℝ, smallBallMass qd.μ (finLinComb qd a) (r0 A s) t ≤ 3 / 8 := by
  haveI := qd.isProbabilityMeasure
  letI := qd.mΩ
  intro t
  exact le_trans (smallBallMass_le_concFn' _ _ _ _)
    (symmetrized_small_ball_le qd hA hB s a hs_pos hs hmax)

end QuantitativePR
