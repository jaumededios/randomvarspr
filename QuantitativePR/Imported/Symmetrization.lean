import QuantitativePR.Core.Defs
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-- Product-space unsymmetrization inequality. -/
theorem unsymmetrization_product_space
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (r t : ℝ) (hW : Measurable W) :
    (μ {ω | |W ω - t| ≤ r}) ^ 2 ≤
      (μ.prod μ) {p : Ω × Ω | |W p.1 - W p.2| ≤ 2 * r} := by
  let A : Set Ω := {ω | |W ω - t| ≤ r}
  let B : Set (Ω × Ω) := {p : Ω × Ω | |W p.1 - W p.2| ≤ 2 * r}
  by_cases hr : 0 ≤ r
  · have hA_meas : MeasurableSet A := by
      simp_all only [measurableSet_setOf, A]; fun_prop
    have hsubset : A ×ˢ A ⊆ B := by
      intro p hp; rcases hp with ⟨hp1, hp2⟩
      change |W p.1 - W p.2| ≤ 2 * r
      calc |W p.1 - W p.2| = |(W p.1 - t) - (W p.2 - t)| := by ring_nf
        _ ≤ |W p.1 - t| + |W p.2 - t| := abs_sub _ _
        _ ≤ r + r := add_le_add hp1 hp2
        _ = 2 * r := by ring
    have h_prod : (μ.prod μ) (A ×ˢ A) = μ A * μ A :=
      Measure.prod_prod A A
    calc (μ A) ^ 2 = μ A * μ A := sq (μ A)
      _ = (μ.prod μ) (A ×ˢ A) := h_prod.symm
      _ ≤ (μ.prod μ) B := measure_mono hsubset
  · have hr' : r < 0 := lt_of_not_ge hr
    have hA_empty : A = ∅ := by
      ext ω; constructor
      · intro hω; exfalso; exact not_le.mpr (lt_of_lt_of_le hr' (abs_nonneg _)) hω
      · intro hω; simp at hω
    simp [A, hA_empty]

/-- Taking differences against an independent copy preserves mutual independence. -/
theorem iIndepFun_differences
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {n : ℕ} (ζ : Fin n → Ω → ℝ)
    (h_indep : iIndepFun (m := fun _ => inferInstance) ζ μ)
    (h_meas : ∀ i, Measurable (ζ i)) :
    iIndepFun (m := fun _ => inferInstance)
      (fun i (p : Ω × Ω) => ζ i p.1 - ζ i p.2) (μ.prod μ) := by
  let Φ : Ω → Fin n → ℝ := fun ω i => ζ i ω
  have hΦ_meas : Measurable Φ := measurable_pi_lambda Φ h_meas
  have hΦ_ae : ∀ i, AEMeasurable (ζ i) μ := fun i => (h_meas i).aemeasurable
  have hlaw : Measure.map Φ μ = Measure.pi (fun i => Measure.map (ζ i) μ) := by
    simpa [Φ] using
      (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (μ := μ) (f := ζ) hΦ_ae).1 h_indep
  have hFG : IndepFun (fun p : Ω × Ω => Φ p.1) (fun p : Ω × Ω => Φ p.2) (μ.prod μ) :=
    ProbabilityTheory.indepFun_prod hΦ_meas hΦ_meas
  have hFG_map : Measure.map (fun p : Ω × Ω => (Φ p.1, Φ p.2)) (μ.prod μ) =
      (Measure.map Φ μ).prod (Measure.map Φ μ) := by
    have h0 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (μ := μ.prod μ) (f := fun p : Ω × Ω => Φ p.1) (g := fun p : Ω × Ω => Φ p.2)
        (hΦ_meas.aemeasurable.comp_measurable measurable_fst)
        (hΦ_meas.aemeasurable.comp_measurable measurable_snd)).1 hFG
    rw [h0]
    have rw1 : Measure.map (fun p : Ω × Ω => Φ p.1) (μ.prod μ) = Measure.map Φ μ := by
      rw [show (fun p : Ω × Ω => Φ p.1) = Φ ∘ Prod.fst from rfl,
          ← Measure.map_map hΦ_meas measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
    have rw2 : Measure.map (fun p : Ω × Ω => Φ p.2) (μ.prod μ) = Measure.map Φ μ := by
      rw [show (fun p : Ω × Ω => Φ p.2) = Φ ∘ Prod.snd from rfl,
          ← Measure.map_map hΦ_meas measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul]
    rw [rw1, rw2]
  let e : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hpair_meas :
      Measurable (fun p : Ω × Ω => fun i => (ζ i p.1, ζ i p.2)) := by fun_prop
  have he_map :
      Measure.map e (Measure.pi (fun i => (Measure.map (ζ i) μ).prod (Measure.map (ζ i) μ)))
        = (Measure.pi (fun i => Measure.map (ζ i) μ)).prod
            (Measure.pi (fun i => Measure.map (ζ i) μ)) := by
    simpa [e] using
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow
        (α := ℝ) (β := ℝ) (γ := Fin n)
        (μ := fun i => Measure.map (ζ i) μ)
        (ν := fun i => Measure.map (ζ i) μ)).map_eq
  have hpair_map :
      Measure.map (fun p : Ω × Ω => fun i => (ζ i p.1, ζ i p.2)) (μ.prod μ)
        = Measure.pi (fun i => (Measure.map (ζ i) μ).prod (Measure.map (ζ i) μ)) := by
    have hafter :
        Measure.map e
            (Measure.map (fun p : Ω × Ω => fun i => (ζ i p.1, ζ i p.2)) (μ.prod μ))
          =
        Measure.map e
            (Measure.pi (fun i => (Measure.map (ζ i) μ).prod (Measure.map (ζ i) μ))) := by
      have hcomp : (fun p : Ω × Ω => (Φ p.1, Φ p.2)) =
          e ∘ fun p : Ω × Ω => fun i => (ζ i p.1, ζ i p.2) := by
        ext p <;> simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow]
      calc Measure.map e
            (Measure.map (fun p : Ω × Ω => fun i => (ζ i p.1, ζ i p.2)) (μ.prod μ))
          = Measure.map (fun p : Ω × Ω => (Φ p.1, Φ p.2)) (μ.prod μ) := by
              rw [hcomp, Measure.map_map e.measurable hpair_meas]
        _ = (Measure.map Φ μ).prod (Measure.map Φ μ) := hFG_map
        _ = (Measure.pi (fun i => Measure.map (ζ i) μ)).prod
              (Measure.pi (fun i => Measure.map (ζ i) μ)) := by simp [hlaw]
        _ = Measure.map e
              (Measure.pi (fun i => (Measure.map (ζ i) μ).prod (Measure.map (ζ i) μ))) := by
              simpa using he_map.symm
    have := congrArg (Measure.map e.symm) hafter
    simpa [e, Measure.map_map, Function.comp] using this
  have hcoord : ∀ i,
      Measure.map (fun p : Ω × Ω => (ζ i p.1, ζ i p.2)) (μ.prod μ)
        = (Measure.map (ζ i) μ).prod (Measure.map (ζ i) μ) := by
    intro i
    have hi : IndepFun (fun p : Ω × Ω => ζ i p.1) (fun p : Ω × Ω => ζ i p.2) (μ.prod μ) :=
      ProbabilityTheory.indepFun_prod (h_meas i) (h_meas i)
    have hint :
        Measure.map (fun p : Ω × Ω => (ζ i p.1, ζ i p.2)) (μ.prod μ) =
          (Measure.map (fun p : Ω × Ω => ζ i p.1) (μ.prod μ)).prod
            (Measure.map (fun p : Ω × Ω => ζ i p.2) (μ.prod μ)) :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (μ := μ.prod μ) (f := fun p : Ω × Ω => ζ i p.1) (g := fun p : Ω × Ω => ζ i p.2)
        ((h_meas i).aemeasurable.comp_measurable measurable_fst)
        ((h_meas i).aemeasurable.comp_measurable measurable_snd)).1 hi
    rw [hint]
    have rw1 : Measure.map (fun p : Ω × Ω => ζ i p.1) (μ.prod μ) = Measure.map (ζ i) μ := by
      rw [show (fun p : Ω × Ω => ζ i p.1) = ζ i ∘ Prod.fst from rfl,
          ← Measure.map_map (h_meas i) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
    have rw2 : Measure.map (fun p : Ω × Ω => ζ i p.2) (μ.prod μ) = Measure.map (ζ i) μ := by
      rw [show (fun p : Ω × Ω => ζ i p.2) = ζ i ∘ Prod.snd from rfl,
          ← Measure.map_map (h_meas i) measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul]
    rw [rw1, rw2]
  let g : Fin n → (ℝ × ℝ → ℝ) := fun _ q => q.1 - q.2
  have hg : ∀ i, Measurable (g i) := fun i => by dsimp [g]; exact measurable_fst.sub measurable_snd
  have hpair :
      iIndepFun (m := fun _ => inferInstance)
        (fun i (p : Ω × Ω) => (ζ i p.1, ζ i p.2)) (μ.prod μ) := by
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        (μ := μ.prod μ) (f := fun i (p : Ω × Ω) => (ζ i p.1, ζ i p.2)) ?_).2 ?_
    · intro i; fun_prop
    · calc Measure.map (fun p : Ω × Ω => fun i => (ζ i p.1, ζ i p.2)) (μ.prod μ)
          = Measure.pi (fun i => (Measure.map (ζ i) μ).prod (Measure.map (ζ i) μ)) := hpair_map
        _ = Measure.pi (fun i =>
              Measure.map (fun p : Ω × Ω => (ζ i p.1, ζ i p.2)) (μ.prod μ)) := by
              congr with i; symm; simp_all only [Φ, e, g]
  change iIndepFun (fun i (p : Ω × Ω) => g i (ζ i p.1, ζ i p.2)) (μ.prod μ)
  exact hpair.comp g hg

/-- Product-space desymmetrization bound used by the finite lower bound argument. -/
theorem desymmetrization_l1_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (hS : Integrable S μ) :
    randL1Norm (μ.prod μ) (fun p : Ω × Ω => S p.1 - S p.2)
      ≤ 2 * randL1Norm μ S := by
  unfold randL1Norm
  have hS_abs_int := hS.abs
  calc ∫ p, |S p.1 - S p.2| ∂(μ.prod μ)
      ≤ ∫ p, (|S p.1| + |S p.2|) ∂(μ.prod μ) := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          ((hS_abs_int.comp_fst μ).add (hS_abs_int.comp_snd μ))
          (Filter.Eventually.of_forall fun p => abs_sub (S p.1) (S p.2))
    _ = ∫ p, |S p.1| ∂(μ.prod μ) + ∫ p, |S p.2| ∂(μ.prod μ) :=
        integral_add (hS_abs_int.comp_fst μ) (hS_abs_int.comp_snd μ)
    _ = 2 * ∫ ω, |S ω| ∂μ := by
        have h1 : ∫ p : Ω × Ω, |S p.1| ∂μ.prod μ = ∫ ω, |S ω| ∂μ := by
          have := integral_fun_fst (μ := μ) (ν := μ) (fun ω => |S ω|)
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at this
          exact this
        have h2 : ∫ p : Ω × Ω, |S p.2| ∂μ.prod μ = ∫ ω, |S ω| ∂μ := by
          have := integral_fun_snd (μ := μ) (ν := μ) (fun ω => |S ω|)
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at this
          exact this
        rw [h1, h2]; ring

end QuantitativePR
