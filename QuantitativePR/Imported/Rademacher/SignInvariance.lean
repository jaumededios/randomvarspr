import QuantitativePR.Imported.Rademacher.Basic
import Mathlib.Probability.IdentDistribIndep

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-- Flipping the sign of a symmetric RV preserves its distribution. -/
private lemma identDistrib_neg_of_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ}
    (h_symm : μ.map Z = μ.map (fun ω => -(Z ω)))
    (h_meas : AEMeasurable Z μ) :
    IdentDistrib (fun ω => -(Z ω)) Z μ μ where
  aemeasurable_fst := h_meas.neg
  aemeasurable_snd := h_meas
  map_eq := h_symm.symm

/-- `signed b * Z` preserves distribution for a fixed Bool `b`. -/
private lemma identDistrib_signed_bool_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ}
    (h_symm : μ.map Z = μ.map (fun ω => -(Z ω)))
    (h_meas : AEMeasurable Z μ)
    (b : Bool) :
    IdentDistrib (fun ω => signed b * Z ω) Z μ μ := by
  match b with
  | true =>
    have h : (fun ω => signed true * Z ω) = Z := by ext ω; simp [signed]
    rw [h]; exact IdentDistrib.refl h_meas
  | false =>
    have h : (fun ω => signed false * Z ω) = fun ω => -(Z ω) := by
      ext ω; simp [signed]
    rw [h]; exact identDistrib_neg_of_symm h_symm h_meas

/-- A fixed sign flip preserves the law of a symmetric coordinate. -/
lemma identDistrib_signed_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ}
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (ε : Fin n → Bool) (i : Fin n) :
    IdentDistrib (fun ω => signed (ε i) * Z i ω) (Z i) μ μ :=
  identDistrib_signed_bool_mul (h_symm i) (h_meas i) (ε i)

/-- A fixed sign pattern preserves the joint law of independent symmetric coordinates. -/
lemma identDistrib_signed_vec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (ε : Fin n → Bool) :
    IdentDistrib
      (fun ω (i : Fin n) => signed (ε i) * Z i ω)
      (fun ω (i : Fin n) => Z i ω)
      μ μ :=
  IdentDistrib.pi
    (fun i => identDistrib_signed_mul h_symm h_meas ε i)
    (h_indep.comp (fun i => fun z => signed (ε i) * z)
      (fun _ => measurable_const.mul measurable_id))
    h_indep

/-- A fixed sign pattern does not change the `L¹` norm of the symmetric sum. -/
theorem sign_flip_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {c : Fin n → ℝ}
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (ε : Fin n → Bool) :
    randL1Norm μ (fun ω => ∑ i, c i * (signed (ε i) * Z i ω)) =
      randL1Norm μ (fun ω => ∑ i, c i * Z i ω) := by
  unfold randL1Norm
  have hvec := identDistrib_signed_vec h_indep h_symm h_meas ε
  have hm : Measurable (fun (v : Fin n → ℝ) => ∑ i, c i * v i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  exact (hvec.comp hm.norm).integral_eq

/-- Averaging over sign patterns recovers the unsigned `L¹` norm. -/
theorem avg_signed_eq_unsigned {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {c : Fin n → ℝ}
    (h_indep : iIndepFun (m := fun _ => inferInstance) Z μ)
    (h_symm : ∀ i, μ.map (Z i) = μ.map (fun ω => -(Z i ω)))
    (h_meas : ∀ i, AEMeasurable (Z i) μ) :
    (∑ ε : Fin n → Bool,
      randL1Norm μ (fun ω => ∑ i, c i * (signed (ε i) * Z i ω))) /
        (2 : ℝ) ^ n =
      randL1Norm μ (fun ω => ∑ i, c i * Z i ω) := by
  simp_rw [sign_flip_integral_eq h_indep h_symm h_meas, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel_left₀]
  exact ne_of_gt (pow_pos (by norm_num : (0:ℝ) < 2) n)

end QuantitativePR
