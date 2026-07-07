import QuantitativePR.ShowcaseAux
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Constructions.SumProd

noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePR
open scoped BigOperators

private lemma continuous_abs_Lp
    {Ω : Type*} [MeasureSpace Ω] :
    Continuous (fun X : Lp ℝ 2 (ℙ : Measure Ω) => |X|) := by
  refine (lipschitzWith_iff_norm_sub_le.mpr ?_ :
    LipschitzWith 1 (fun X : Lp ℝ 2 (ℙ : Measure Ω) => |X|)).continuous
  intro X Y
  simpa using norm_abs_sub_abs X Y

private lemma closed_submodule_pair_mem
    {Ω : Type*} [MeasureSpace Ω]
    (S : Submodule ℝ (Lp ℝ 2 (ℙ : Measure Ω)))
    (P : Set (Lp ℝ 2 (ℙ : Measure Ω) × Lp ℝ 2 (ℙ : Measure Ω)))
    (hClosed : IsClosed P)
    (hSpan : (S : Set (Lp ℝ 2 (ℙ : Measure Ω))) ×ˢ
        (S : Set (Lp ℝ 2 (ℙ : Measure Ω))) ⊆ P)
    (X Y : Lp ℝ 2 (ℙ : Measure Ω))
    (hX : X ∈ S.topologicalClosure)
    (hY : Y ∈ S.topologicalClosure) :
    (X, Y) ∈ P := by
  have hXYClosure : (X, Y) ∈
      closure ((S : Set (Lp ℝ 2 (ℙ : Measure Ω))) ×ˢ
        (S : Set (Lp ℝ 2 (ℙ : Measure Ω)))) := by
    rw [closure_prod_eq]
    constructor
    · exact hX
    · exact hY
  exact closure_minimal hSpan hClosed hXYClosure

private lemma lpNorm_eq_sqrt_integral_sq
    {Ω : Type*} [MeasureSpace Ω] (X : Lp ℝ 2 (ℙ : Measure Ω)) :
    ‖X‖ = Real.sqrt (∫ ω, (X ω) ^ (2 : ℕ) ∂(ℙ : Measure Ω)) := by
  have hsq : ‖X‖ ^ (2 : ℕ) = ∫ ω, (X ω) ^ (2 : ℕ) ∂(ℙ : Measure Ω) := by
    rw [← real_inner_self_eq_norm_sq X, L2.inner_def]
    simp [sq]
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg X)]

private lemma coeFn_finset_sum_smul
    {Ω ι : Type*} [MeasureSpace Ω]
    (ξ : ι → Lp ℝ 2 (ℙ : Measure Ω)) (c : ι → ℝ) (s : Finset ι) :
    ((s.sum (fun i => c i • ξ i) : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ)
      =ᶠ[ae ℙ] fun ω => s.sum fun i => c i * ξ i ω := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ (2 : ENNReal) (ℙ : Measure Ω)
  · intro i s his hs
    have hi :
        (((c i • ξ i) : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ)
          =ᶠ[ae ℙ] fun ω => c i * ξ i ω := by
      exact Lp.coeFn_smul (α := Ω) (μ := (ℙ : Measure Ω)) (p := (2 : ENNReal))
        (c i) (ξ i)
    have hsum :=
      Lp.coeFn_add (c i • ξ i) (s.sum (fun j => c j • ξ j) :
        Lp ℝ 2 (ℙ : Measure Ω))
    have h := hsum.trans (hi.add hs)
    exact h.mono fun ω hω => by
      simpa [Finset.sum_insert his] using hω

private lemma finite_sq_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hVar : ∀ i, (∫ ω, (ξ i ω) ^ (2 : ℕ) ∂μ : ℝ) = 1) (i : Fin n) :
    Integrable (fun ω => ξ i ω ^ (2 : ℕ)) μ := by
  apply integrable_of_integral_eq_one
  simpa [Pi.pow_apply] using hVar i

private lemma finite_mul_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (ξ i))
    (hVar : ∀ i, (∫ ω, (ξ i ω) ^ (2 : ℕ) ∂μ : ℝ) = 1)
    (i j : Fin n) :
    Integrable (fun ω => ξ i ω * ξ j ω) μ := by
  apply Integrable.mono' ((finite_sq_integrable ξ hVar i).add
    (finite_sq_integrable ξ hVar j)) ((hMeas i).mul (hMeas j)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs (ξ i ω * ξ j ω), sq_nonneg (ξ i ω - ξ j ω),
    sq_abs (ξ i ω), sq_abs (ξ j ω)]

private lemma finite_cross_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (ξ i))
    (hIndep : iIndepFun (m := fun _ => inferInstance) ξ μ)
    (hMean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    (i j : Fin n) (hij : i ≠ j) :
    ∫ ω, ξ i ω * ξ j ω ∂μ = 0 := by
  have h_indep : IndepFun (ξ i) (ξ j) μ := hIndep.indepFun hij
  rw [IndepFun.integral_fun_mul_eq_mul_integral h_indep
    (hMeas i).aestronglyMeasurable (hMeas j).aestronglyMeasurable]
  simp [hMean i, hMean j]

private lemma finite_diag_integral_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hVar : ∀ i, (∫ ω, (ξ i ω) ^ (2 : ℕ) ∂μ : ℝ) = 1) (i : Fin n) :
    ∫ ω, ξ i ω * ξ i ω ∂μ = 1 := by
  have : (fun ω => ξ i ω * ξ i ω) = (fun ω => ξ i ω ^ (2 : ℕ)) := by
    ext ω
    ring
  rw [this, hVar i]

private theorem integral_finSum_sq_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (ξ : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (ξ i))
    (hIndep : iIndepFun (m := fun _ => inferInstance) ξ μ)
    (hMean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    (hVar : ∀ i, (∫ ω, (ξ i ω) ^ (2 : ℕ) ∂μ : ℝ) = 1)
    (c : Fin n → ℝ) :
    ∫ ω, (∑ i : Fin n, c i * ξ i ω) ^ (2 : ℕ) ∂μ =
      ∑ i : Fin n, c i ^ (2 : ℕ) := by
  have h_expand : ∀ ω, (∑ i : Fin n, c i * ξ i ω) ^ (2 : ℕ) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * (ξ i ω * ξ j ω) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    congr 1
    ext i
    congr 1
    ext j
    ring
  simp_rw [h_expand]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (finite_mul_integrable ξ hMeas hVar i j).const_mul _))]
  congr 1
  ext i
  rw [integral_finset_sum _ (fun j _ =>
    (finite_mul_integrable ξ hMeas hVar i j).const_mul _)]
  simp_rw [integral_const_mul]
  have : ∑ j : Fin n, c i * c j * ∫ ω, ξ i ω * ξ j ω ∂μ = c i ^ (2 : ℕ) := by
    have h_terms : ∀ j : Fin n,
        c i * c j * ∫ ω, ξ i ω * ξ j ω ∂μ =
          if i = j then c i ^ (2 : ℕ) else 0 := by
      intro j
      split
      · next hij =>
          subst hij
          rw [finite_diag_integral_eq_one ξ hVar i]
          ring
      · next hij =>
          rw [finite_cross_integral_eq_zero ξ hMeas hIndep hMean i j hij]
          ring
    simp_rw [h_terms]
    rw [Finset.sum_ite_eq Finset.univ i]
    split
    · rfl
    · exact absurd (Finset.mem_univ i) (by assumption)
  exact this

private lemma lpNorm_fin_sum_eq
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω))
    (hMeas : ∀ i, Measurable (ξ i : Ω → ℝ))
    (hIndep : iIndepFun (m := fun _ => inferInstance) (fun i ω => ξ i ω) ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(fun ω => (ξ i ω) ^ (2 : ℕ))] : ℝ) = 1)
    {n : ℕ} (c : Fin n → ℝ) :
    ‖∑ i : Fin n, c i • ξ i.val‖ = Real.sqrt (∑ i : Fin n, c i ^ (2 : ℕ)) := by
  rw [lpNorm_eq_sqrt_integral_sq]
  have hcoe := coeFn_finset_sum_smul (fun i : Fin n => ξ i.val) c Finset.univ
  have hsq_ae :
      (fun ω =>
          (((∑ i : Fin n, c i • ξ i.val) : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ) ω
            ^ (2 : ℕ))
        =ᶠ[ae ℙ] fun ω => (∑ i : Fin n, c i * ξ i.val ω) ^ (2 : ℕ) := by
    exact hcoe.fun_comp (fun x => x ^ (2 : ℕ))
  rw [MeasureTheory.integral_congr_ae hsq_ae]
  rw [integral_finSum_sq_eq (fun i : Fin n => (ξ i.val : Ω → ℝ))
    (fun i => hMeas i.val)
    (hIndep.precomp Fin.val_injective)
    (fun i => hMean i.val)
    (fun i => hVar i.val) c]

private lemma lpModulusGap_fin_sum_eq
    {Ω : Type*} [MeasureSpace Ω]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω)) {n : ℕ} (a b : Fin n → ℝ) :
    let X : Lp ℝ 2 (ℙ : Measure Ω) := ∑ i : Fin n, a i • ξ i.val
    let Y : Lp ℝ 2 (ℙ : Measure Ω) := ∑ i : Fin n, b i • ξ i.val
    ‖|X| - |Y|‖ =
      Real.sqrt (∫ ω,
        (|∑ i : Fin n, a i * ξ i.val ω| -
          |∑ i : Fin n, b i * ξ i.val ω|) ^ (2 : ℕ) ∂(ℙ : Measure Ω)) := by
  intro X Y
  rw [lpNorm_eq_sqrt_integral_sq]
  have hXcoe := coeFn_finset_sum_smul (fun i : Fin n => ξ i.val) a Finset.univ
  have hYcoe := coeFn_finset_sum_smul (fun i : Fin n => ξ i.val) b Finset.univ
  have hAbsX :
      (fun ω => ((|X| : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ) ω)
        =ᶠ[ae ℙ] fun ω => |∑ i : Fin n, a i * ξ i.val ω| := by
    exact (Lp.coeFn_abs X).trans (hXcoe.fun_comp fun x => |x|)
  have hAbsY :
      (fun ω => ((|Y| : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ) ω)
        =ᶠ[ae ℙ] fun ω => |∑ i : Fin n, b i * ξ i.val ω| := by
    exact (Lp.coeFn_abs Y).trans (hYcoe.fun_comp fun x => |x|)
  have hGap :
      (fun ω => (((|X| - |Y|) : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ) ω)
        =ᶠ[ae ℙ]
          fun ω => |∑ i : Fin n, a i * ξ i.val ω| -
            |∑ i : Fin n, b i * ξ i.val ω| := by
    exact (Lp.coeFn_sub |X| |Y|).trans (hAbsX.sub hAbsY)
  have hsq_ae :
      (fun ω => (((|X| - |Y|) : Lp ℝ 2 (ℙ : Measure Ω)) : Ω → ℝ) ω
          ^ (2 : ℕ))
        =ᶠ[ae ℙ]
          fun ω => (|∑ i : Fin n, a i * ξ i.val ω| -
            |∑ i : Fin n, b i * ξ i.val ω|) ^ (2 : ℕ) := by
    exact hGap.fun_comp (fun x => x ^ (2 : ℕ))
  rw [MeasureTheory.integral_congr_ae hsq_ae]

private lemma finsupp_sum_eq_fin_sum
    {Ω : Type*} [MeasureSpace Ω]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω)) (a : ℕ →₀ ℝ) (n : ℕ)
    (hsupp : a.support ⊆ Finset.range n) :
    a.sum (fun i ai => ai • ξ i) = ∑ i : Fin n, a i.val • ξ i.val := by
  calc a.sum (fun i ai => ai • ξ i)
      = ∑ k ∈ Finset.range n, a k • ξ k := by
          exact Finsupp.sum_of_support_subset a hsupp
            (fun i ai => ai • ξ i) (by simp)
    _ = ∑ i : Fin n, a i.val • ξ i.val := by
          exact (Fin.sum_univ_eq_sum_range (fun k => a k • ξ k) n).symm

private lemma phase_bound_for_finsupp
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω))
    (hMeas : ∀ i, Measurable (ξ i : Ω → ℝ))
    (hIndep : iIndepFun (m := fun _ => inferInstance) (fun i ω => ξ i ω) ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(fun ω => (ξ i ω) ^ (2 : ℕ))] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i ≠ 0 → 𝔼[|ξ i|] ≤ B)
    (a b : ℕ →₀ ℝ) :
    (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) *
        min
          ‖a.sum (fun i ai => ai • ξ i) - b.sum (fun i bi => bi • ξ i)‖
          ‖a.sum (fun i ai => ai • ξ i) + b.sum (fun i bi => bi • ξ i)‖
      ≤
    ‖|a.sum (fun i ai => ai • ξ i)| - |b.sum (fun i bi => bi • ξ i)|‖ := by
  let s : Finset ℕ := a.support ∪ b.support
  let n : ℕ := (s.sup id).succ
  let avec : Fin n → ℝ := fun i => a i.val
  let bvec : Fin n → ℝ := fun i => b i.val
  have hs : s ⊆ Finset.range n := by
    simpa [n] using Finset.subset_range_sup_succ s
  have haSupport : a.support ⊆ Finset.range n := by
    intro k hk
    exact hs (by simp [s, hk])
  have hbSupport : b.support ⊆ Finset.range n := by
    intro k hk
    exact hs (by simp [s, hk])
  have haSum := finsupp_sum_eq_fin_sum ξ a n haSupport
  have hbSum := finsupp_sum_eq_fin_sum ξ b n hbSupport
  have hfinite :
      (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) *
          min
            (Real.sqrt (∑ i : Fin n, (avec i - bvec i) ^ (2 : ℕ)))
            (Real.sqrt (∑ i : Fin n, (avec i + bvec i) ^ (2 : ℕ)))
        ≤
      Real.sqrt (𝔼[
        (|∑ i : Fin n, avec i • (fun ω => ξ i.val ω)| -
          |∑ i : Fin n, bvec i • (fun ω => ξ i.val ω)|) ^ (2 : ℕ)]) := by
    refine quantitative_stable_phase_retrieval_clean_aux
      (fun i : Fin n => (ξ i.val : Ω → ℝ)) ?_ ?_ ?_ ?_
      hA hB ?_ ?_ avec bvec
    · intro i
      exact hMeas i.val
    · exact hIndep.precomp Fin.val_injective
    · intro i
      exact hMean i.val
    · intro i
      simpa [Pi.pow_apply] using hVar i.val
    · intro i
      simpa [Pi.abs_apply] using hL1_lower i.val
    · intro i hi
      simpa [Pi.abs_apply] using hL1_upper i.val hi
  have hsub :
      ‖(∑ i : Fin n, avec i • ξ i.val) - (∑ i : Fin n, bvec i • ξ i.val)‖ =
        Real.sqrt (∑ i : Fin n, (avec i - bvec i) ^ (2 : ℕ)) := by
    rw [show (∑ i : Fin n, avec i • ξ i.val) - (∑ i : Fin n, bvec i • ξ i.val) =
        ∑ i : Fin n, (avec i - bvec i) • ξ i.val by
      simp [sub_smul, Finset.sum_sub_distrib]]
    exact lpNorm_fin_sum_eq ξ hMeas hIndep hMean hVar (fun i => avec i - bvec i)
  have hadd :
      ‖(∑ i : Fin n, avec i • ξ i.val) + (∑ i : Fin n, bvec i • ξ i.val)‖ =
        Real.sqrt (∑ i : Fin n, (avec i + bvec i) ^ (2 : ℕ)) := by
    rw [show (∑ i : Fin n, avec i • ξ i.val) + (∑ i : Fin n, bvec i • ξ i.val) =
        ∑ i : Fin n, (avec i + bvec i) • ξ i.val by
      simp [add_smul, Finset.sum_add_distrib]]
    exact lpNorm_fin_sum_eq ξ hMeas hIndep hMean hVar (fun i => avec i + bvec i)
  have hgap := lpModulusGap_fin_sum_eq ξ avec bvec
  have hfiniteLp :
      (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) *
          min
            ‖(∑ i : Fin n, avec i • ξ i.val) - (∑ i : Fin n, bvec i • ξ i.val)‖
            ‖(∑ i : Fin n, avec i • ξ i.val) + (∑ i : Fin n, bvec i • ξ i.val)‖
        ≤
      ‖|∑ i : Fin n, avec i • ξ i.val| -
        |∑ i : Fin n, bvec i • ξ i.val|‖ := by
    rw [hsub, hadd, hgap]
    simpa [avec, bvec, Pi.smul_apply, Pi.pow_apply, Pi.sub_apply, Pi.abs_apply,
      smul_eq_mul] using hfinite
  simpa [haSum, hbSum] using hfiniteLp

private lemma phase_bound_on_span
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω))
    (hMeas : ∀ i, Measurable (ξ i : Ω → ℝ))
    (hIndep : iIndepFun (m := fun _ => inferInstance) (fun i ω => ξ i ω) ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(fun ω => (ξ i ω) ^ (2 : ℕ))] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i ≠ 0 → 𝔼[|ξ i|] ≤ B)
    {X Y : Lp ℝ 2 (ℙ : Measure Ω)}
    (hX : X ∈ Submodule.span ℝ (Set.range ξ))
    (hY : Y ∈ Submodule.span ℝ (Set.range ξ)) :
    (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) *
        min ‖X - Y‖ ‖X + Y‖ ≤ ‖|X| - |Y|‖ := by
  rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℝ) (v := ξ)).mp hX
    with ⟨a, ha⟩
  rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℝ) (v := ξ)).mp hY
    with ⟨b, hb⟩
  simpa [ha, hb] using
    phase_bound_for_finsupp ξ hMeas hIndep hMean hVar hA hB
      hL1_lower hL1_upper a b

theorem quantitative_stable_phase_retrieval_Lp_aux
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω))
    (hMeas : ∀ i, Measurable (ξ i : Ω → ℝ))
    (hIndep : iIndepFun (m := fun _ => inferInstance) (fun i ω => ξ i ω) ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(fun ω => (ξ i ω) ^ (2 : ℕ))] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i ≠ 0 → 𝔼[|ξ i|] ≤ B)
    (X Y : Lp ℝ 2 (ℙ : Measure Ω))
    (hX : X ∈ (Submodule.span ℝ (Set.range ξ)).topologicalClosure)
    (hY : Y ∈ (Submodule.span ℝ (Set.range ξ)).topologicalClosure) :
    (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) *
        min ‖X - Y‖ ‖X + Y‖ ≤ ‖|X| - |Y|‖ := by
  let E := Lp ℝ 2 (ℙ : Measure Ω)
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range ξ)
  let C : ℝ := min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)
  let P : Set (E × E) :=
    {p | C * min ‖p.1 - p.2‖ ‖p.1 + p.2‖ ≤ ‖|p.1| - |p.2|‖}
  have hClosed : IsClosed P := by
    apply isClosed_le
    · exact continuous_const.mul (((continuous_fst.sub continuous_snd).norm).min
        ((continuous_fst.add continuous_snd).norm))
    · exact ((continuous_abs_Lp.comp continuous_fst).sub
        (continuous_abs_Lp.comp continuous_snd)).norm
  have hSpan : (S : Set E) ×ˢ (S : Set E) ⊆ P := by
    rintro ⟨X0, Y0⟩ ⟨hX0, hY0⟩
    exact phase_bound_on_span ξ hMeas hIndep hMean hVar hA hB
      hL1_lower hL1_upper hX0 hY0
  have hPair : (X, Y) ∈ P := by
    exact closed_submodule_pair_mem S P hClosed hSpan X Y
      (by simpa [S] using hX) (by simpa [S] using hY)
  exact hPair

private lemma upperStabilityConstant_nonneg {A B : ℝ} (hA : 0 < A) :
    0 ≤ (2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) := by
  positivity

private lemma one_le_upperStabilityConstant_mul_lowerConstant {A B : ℝ} (hA : 0 < A)
    (hB : B < 1) :
    1 ≤ ((2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B))) *
      (min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) := by
  have hA10_pos : 0 < A ^ (10 : ℕ) := pow_pos hA _
  have hA8_pos : 0 < A ^ (8 : ℕ) := pow_pos hA _
  have hOneMinusB_pos : 0 < 1 - B := sub_pos.mpr hB
  have hq_pos : 0 < A ^ (8 : ℕ) * (1 - B) := mul_pos hA8_pos hOneMinusB_pos
  have hden_pos : 0 < (2 : ℝ) ^ (64 : ℕ) := pow_pos (by norm_num) _
  have hden_ne : (2 : ℝ) ^ (64 : ℕ) ≠ 0 := ne_of_gt hden_pos
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hA10_ne : A ^ (10 : ℕ) ≠ 0 := pow_ne_zero _ hA_ne
  have hA8_ne : A ^ (8 : ℕ) ≠ 0 := pow_ne_zero _ hA_ne
  have hOneMinusB_ne : 1 - B ≠ 0 := ne_of_gt hOneMinusB_pos
  by_cases hpq : A ^ (10 : ℕ) ≤ A ^ (8 : ℕ) * (1 - B)
  · have hmin :
        min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) = A ^ (10 : ℕ) :=
      min_eq_left hpq
    have hmax :
        A ^ (-10 : ℤ) ≤ max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) :=
      le_max_left _ _
    have hprod :
        1 ≤ max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) * A ^ (10 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right hmax (le_of_lt hA10_pos)
      have hunit : A ^ (-10 : ℤ) * A ^ (10 : ℕ) = 1 := by
        rw [zpow_neg]
        exact inv_mul_cancel₀ hA10_ne
      nlinarith
    rw [hmin]
    calc
      1 ≤ max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) * A ^ (10 : ℕ) :=
        hprod
      _ = ((2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ))
            (A ^ (-8 : ℤ) / (1 - B))) *
          (A ^ (10 : ℕ) / (2 : ℝ) ^ (64 : ℕ)) := by
        field_simp [hden_ne]
  · have hqp : A ^ (8 : ℕ) * (1 - B) ≤ A ^ (10 : ℕ) := le_of_not_ge hpq
    have hmin :
        min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) = A ^ (8 : ℕ) * (1 - B) :=
      min_eq_right hqp
    have hmax :
        A ^ (-8 : ℤ) / (1 - B) ≤ max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) :=
      le_max_right _ _
    have hprod :
        1 ≤ max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) *
          (A ^ (8 : ℕ) * (1 - B)) := by
      have hmul := mul_le_mul_of_nonneg_right hmax (le_of_lt hq_pos)
      have hunit :
          A ^ (-8 : ℤ) / (1 - B) * (A ^ (8 : ℕ) * (1 - B)) = 1 := by
        rw [zpow_neg]
        field_simp [hA8_ne, hOneMinusB_ne]
      nlinarith
    rw [hmin]
    calc
      1 ≤ max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B)) *
          (A ^ (8 : ℕ) * (1 - B)) :=
        hprod
      _ = ((2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ))
            (A ^ (-8 : ℤ) / (1 - B))) *
          ((A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)) := by
        field_simp [hden_ne]

theorem quantitative_stable_phase_retrieval_L2_aux
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (ξ : ℕ → Lp ℝ 2 (ℙ : Measure Ω))
    (hMeas : ∀ i, Measurable (ξ i : Ω → ℝ))
    (hIndep : iIndepFun (m := fun _ => inferInstance) (fun i ω => ξ i ω) ℙ)
    (hMean : ∀ i, 𝔼[ξ i] = 0)
    (hVar : ∀ i, (𝔼[(fun ω => (ξ i ω) ^ (2 : ℕ))] : ℝ) = 1)
    {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (hL1_lower : ∀ i, A ≤ 𝔼[|ξ i|])
    (hL1_upper : ∀ i, i ≠ 0 → 𝔼[|ξ i|] ≤ B)
    (X Y : Lp ℝ 2 (ℙ : Measure Ω))
    (hX : X ∈ (Submodule.span ℝ (Set.range ξ)).topologicalClosure)
    (hY : Y ∈ (Submodule.span ℝ (Set.range ξ)).topologicalClosure) :
    min ‖X - Y‖ ‖X + Y‖ ≤
      ((2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B))) *
        ‖|X| - |Y|‖ := by
  let lowerConstant : ℝ :=
    min (A ^ (10 : ℕ)) (A ^ (8 : ℕ) * (1 - B)) / (2 : ℝ) ^ (64 : ℕ)
  let distanceToSign : ℝ := min ‖X - Y‖ ‖X + Y‖
  let modulusGap : ℝ := ‖|X| - |Y|‖
  let upperConstant : ℝ :=
    (2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B))
  have hLower : lowerConstant * distanceToSign ≤ modulusGap := by
    simpa [lowerConstant, distanceToSign, modulusGap] using
      quantitative_stable_phase_retrieval_Lp_aux
        ξ hMeas hIndep hMean hVar hA hB hL1_lower hL1_upper X Y hX hY
  have hDistance_nonneg : 0 ≤ distanceToSign := by
    simp [distanceToSign]
  have hUpper_nonneg : 0 ≤ upperConstant := by
    simpa [upperConstant] using upperStabilityConstant_nonneg hA
  have hScale : 1 ≤ upperConstant * lowerConstant := by
    simpa [upperConstant, lowerConstant] using one_le_upperStabilityConstant_mul_lowerConstant hA hB
  calc
    min ‖X - Y‖ ‖X + Y‖ = 1 * distanceToSign := by
      simp [distanceToSign]
    _ ≤ (upperConstant * lowerConstant) * distanceToSign :=
      mul_le_mul_of_nonneg_right hScale hDistance_nonneg
    _ = upperConstant * (lowerConstant * distanceToSign) := by
      ring
    _ ≤ upperConstant * modulusGap :=
      mul_le_mul_of_nonneg_left hLower hUpper_nonneg
    _ = ((2 : ℝ) ^ (64 : ℕ) * max (A ^ (-10 : ℤ)) (A ^ (-8 : ℤ) / (1 - B))) *
        ‖|X| - |Y|‖ := by
      simp [upperConstant, modulusGap]
