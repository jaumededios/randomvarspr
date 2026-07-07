import QuantitativePR.Imported.Rademacher.Basic
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Probability.IdentDistribIndep

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-! ### Helper lemmas -/

/-- `signed b` squares to `1` for any `b : Bool`. -/
private lemma signed_sq (b : Bool) : signed b ^ (2 : ℕ) = 1 := by
  cases b <;> simp [signed]

/-- Split a sum over `Bool × α` into paired sums `f(true, ·) + f(false, ·)`.
Combines `Fintype.sum_prod_type_right` with `Fintype.sum_bool`. -/
private lemma sum_bool_prod_split {α : Type*} [Fintype α] (f : Bool × α → ℝ) :
    ∑ p : Bool × α, f p =
      ∑ a : α, (f (true, a) + f (false, a)) := by
  trans ∑ a : α, ∑ b : Bool, f (b, a)
  · exact Fintype.sum_prod_type_right f
  · congr 1; ext a; rw [Fintype.sum_bool]

/-- L2 orthogonality: `∑_ε f(ε)² = 2^n · ∑ xᵢ²`. -/
private lemma rademacher_l2_identity (n : ℕ) (x : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (weightedSignSum x ε) ^ (2 : ℕ) =
      (2 : ℝ) ^ n * ∑ i, x i ^ (2 : ℕ) := by
  induction n with
  | zero => simp [weightedSignSum]
  | succ n ih =>
    set x' : Fin n → ℝ := fun i => x i.succ
    set t : ℝ := x 0
    rw [sum_finSuccBool_split, sum_bool_prod_split]
    have hpair : ∀ ε' : Fin n → Bool,
        (weightedSignSum x (finSuccBoolEquiv.symm (true, ε'))) ^ (2 : ℕ) +
        (weightedSignSum x (finSuccBoolEquiv.symm (false, ε'))) ^ (2 : ℕ) =
        2 * (weightedSignSum x' ε') ^ (2 : ℕ) + 2 * t ^ (2 : ℕ) := by
      intro ε'
      rw [weightedSignSum_split, weightedSignSum_split]
      simp [signed]; ring
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih x']
    have hconst : ∑ _ : Fin n → Bool, t ^ (2 : ℕ) = (2 : ℝ) ^ n * t ^ (2 : ℕ) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hconst]
    rw [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n from by ring,
        Fin.sum_univ_succ (f := fun i => x i ^ (2 : ℕ))]
    ring

/-- Fourth moment bound: `∑_ε f(ε)⁴ ≤ 3 · 2^n · (∑ xᵢ²)²`. -/
private lemma rademacher_fourth_moment (n : ℕ) (x : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (weightedSignSum x ε) ^ (4 : ℕ) ≤
      3 * (2 : ℝ) ^ n * (∑ i, x i ^ (2 : ℕ)) ^ (2 : ℕ) := by
  induction n with
  | zero => simp [weightedSignSum]
  | succ n ih =>
    set x' : Fin n → ℝ := fun i => x i.succ
    set t : ℝ := x 0
    rw [sum_finSuccBool_split, sum_bool_prod_split]
    have hpair : ∀ ε' : Fin n → Bool,
        (weightedSignSum x (finSuccBoolEquiv.symm (true, ε'))) ^ (4 : ℕ) +
        (weightedSignSum x (finSuccBoolEquiv.symm (false, ε'))) ^ (4 : ℕ) =
        2 * (weightedSignSum x' ε') ^ (4 : ℕ) +
        12 * (weightedSignSum x' ε') ^ (2 : ℕ) * t ^ (2 : ℕ) +
        2 * t ^ (4 : ℕ) := by
      intro ε'
      rw [weightedSignSum_split, weightedSignSum_split]
      simp [signed]; ring
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hih := ih x'
    have hl2 := rademacher_l2_identity n x'
    have hconst4 : ∑ _ : Fin n → Bool, t ^ (4 : ℕ) = (2 : ℝ) ^ n * t ^ (4 : ℕ) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hconst4]
    -- Pull out 12*t² from middle sum
    have hmid : ∑ ε' : Fin n → Bool, 12 * (weightedSignSum x' ε') ^ (2 : ℕ) * t ^ (2 : ℕ) =
        12 * t ^ (2 : ℕ) * ∑ ε' : Fin n → Bool, (weightedSignSum x' ε') ^ (2 : ℕ) := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    rw [hmid, hl2]
    set V' := ∑ i : Fin n, x' i ^ (2 : ℕ)
    rw [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n from by ring,
        Fin.sum_univ_succ (f := fun i => x i ^ (2 : ℕ))]
    have h2n := pow_pos (show (0:ℝ) < 2 by norm_num) n
    nlinarith [sq_nonneg t, sq_nonneg V', hih, h2n, sq_nonneg (t ^ (2 : ℕ))]

-- to_mathlib: Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-- Weighted Cauchy-Schwarz: for non-negative `a`, `(∑ a²)² ≤ (∑ a)(∑ a³)`.
Proved via `Finset.sum_mul_sq_le_sq_mul_sq` with `f = √a, g = a√a`. -/
lemma sum_sq_le_sum_mul_sum_cube {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i ^ (2 : ℕ)) ^ (2 : ℕ) ≤ (∑ i, a i) * (∑ i, a i ^ (3 : ℕ)) := by
  set f : ι → ℝ := fun i => Real.sqrt (a i)
  set g : ι → ℝ := fun i => a i * Real.sqrt (a i)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hfg : ∑ i : ι, f i * g i = ∑ i, a i ^ (2 : ℕ) := by
    apply Finset.sum_congr rfl; intro i _
    simp only [f, g]
    rw [show Real.sqrt (a i) * (a i * Real.sqrt (a i)) =
        a i * (Real.sqrt (a i) * Real.sqrt (a i)) from by ring,
      Real.mul_self_sqrt (ha i)]; ring
  have hf2 : ∑ i : ι, f i ^ (2 : ℕ) = ∑ i, a i := by
    apply Finset.sum_congr rfl; intro i _; exact Real.sq_sqrt (ha i)
  have hg2 : ∑ i : ι, g i ^ (2 : ℕ) = ∑ i, a i ^ (3 : ℕ) := by
    apply Finset.sum_congr rfl; intro i _
    simp only [g]; rw [mul_pow, Real.sq_sqrt (ha i)]; ring
  rw [hfg, hf2, hg2] at hCS; exact hCS

/-- Squared Khintchine: `(1/4) · ∑ xᵢ² ≤ (E|f|)²`. -/
private lemma rademacher_sq_lower (n : ℕ) (x : Fin n → ℝ) :
    (1 : ℝ) / 4 * ∑ i, x i ^ (2 : ℕ) ≤
      ((∑ ε : Fin n → Bool, |weightedSignSum x ε|) / (2 : ℝ) ^ n) ^ (2 : ℕ) := by
  set V := ∑ i, x i ^ (2 : ℕ) with hV_def
  set N := (2 : ℝ) ^ n with hN_def
  set S1 := ∑ ε : Fin n → Bool, |weightedSignSum x ε| with hS1_def
  by_cases hV : V = 0
  · simp only [hV, one_div, mul_zero, ge_iff_le]; positivity
  have hV_pos : 0 < V := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hV)
  have hN_pos : (0 : ℝ) < N := pow_pos (by norm_num) n
  set NV := ∑ ε : Fin n → Bool, (weightedSignSum x ε) ^ (2 : ℕ) with hNV_def
  have hNV_eq : NV = N * V := rademacher_l2_identity n x
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun ε _ => abs_nonneg _
  -- CS1: (∑ f²)² ≤ (∑ |f|)(∑ |f|³)
  set a : (Fin n → Bool) → ℝ := fun ε => |weightedSignSum x ε|
  have ha_nn : ∀ ε, 0 ≤ a ε := fun ε => abs_nonneg _
  have hCS1 := sum_sq_le_sum_mul_sum_cube a ha_nn
  have ha2 : ∑ ε, a ε ^ (2 : ℕ) = NV := by
    apply Finset.sum_congr rfl; intro ε _; simp [a, sq_abs]
  have ha1 : ∑ ε, a ε = S1 := rfl
  rw [ha2, ha1] at hCS1
  set S3 := ∑ ε : Fin n → Bool, |weightedSignSum x ε| ^ (3 : ℕ)
  set S4 := ∑ ε : Fin n → Bool, (weightedSignSum x ε) ^ (4 : ℕ)
  -- CS2: (∑ |f|³)² ≤ (∑ f²)(∑ f⁴)
  have hCS2 : S3 ^ (2 : ℕ) ≤ NV * S4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : Fin n → Bool => |weightedSignSum x ε|)
      (fun ε : Fin n → Bool => (weightedSignSum x ε) ^ (2 : ℕ))
    have hlhs : ∀ ε : Fin n → Bool, ε ∈ Finset.univ →
        |weightedSignSum x ε| * (weightedSignSum x ε) ^ (2 : ℕ) =
        |weightedSignSum x ε| ^ (3 : ℕ) := by
      intro ε _; rw [show |weightedSignSum x ε| ^ (3 : ℕ) =
        |weightedSignSum x ε| * |weightedSignSum x ε| ^ (2 : ℕ) from by ring]
      congr 1; rw [sq_abs]
    have hf2 : ∀ ε : Fin n → Bool, ε ∈ Finset.univ →
        |weightedSignSum x ε| ^ (2 : ℕ) = (weightedSignSum x ε) ^ (2 : ℕ) :=
      fun ε _ => sq_abs _
    have hg2 : ∀ ε : Fin n → Bool, ε ∈ Finset.univ →
        ((weightedSignSum x ε) ^ (2 : ℕ)) ^ (2 : ℕ) = (weightedSignSum x ε) ^ (4 : ℕ) :=
      fun ε _ => by ring
    rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hf2,
        Finset.sum_congr rfl hg2] at h
    convert h using 1
  -- Fourth moment bound
  have h4th := rademacher_fourth_moment n x
  -- Chain and conclude
  have hS3sq : S3 ^ (2 : ℕ) ≤ 3 * N ^ (2 : ℕ) * V ^ (3 : ℕ) := by
    calc S3 ^ (2 : ℕ) ≤ NV * S4 := hCS2
      _ ≤ NV * (3 * N * V ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left h4th (by positivity)
      _ = 3 * N ^ (2 : ℕ) * V ^ (3 : ℕ) := by rw [hNV_eq]; ring
  rw [div_pow, le_div_iff₀ (by positivity : 0 < N ^ (2 : ℕ))]
  have hCS1sq : NV ^ (4 : ℕ) ≤ S1 ^ (2 : ℕ) * S3 ^ (2 : ℕ) := by
    nlinarith [sq_nonneg (S1 * S3 - NV ^ (2 : ℕ)), hCS1]
  have hchain : NV ^ (4 : ℕ) ≤ 3 * N ^ (2 : ℕ) * V ^ (3 : ℕ) * S1 ^ (2 : ℕ) := by
    calc NV ^ (4 : ℕ) ≤ S1 ^ (2 : ℕ) * S3 ^ (2 : ℕ) := hCS1sq
      _ ≤ S1 ^ (2 : ℕ) * (3 * N ^ (2 : ℕ) * V ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hS3sq (sq_nonneg _)
      _ = 3 * N ^ (2 : ℕ) * V ^ (3 : ℕ) * S1 ^ (2 : ℕ) := by ring
  suffices h : N ^ (2 : ℕ) * V ≤ 3 * S1 ^ (2 : ℕ) by nlinarith [hV_pos, pow_pos hN_pos 2]
  have hNV4 : NV ^ (4 : ℕ) = N ^ (4 : ℕ) * V ^ (4 : ℕ) := by rw [hNV_eq]; ring
  exact le_of_mul_le_mul_right
    (by nlinarith [hchain, hNV4])
    (by positivity : 0 < N ^ (2 : ℕ) * V ^ (3 : ℕ))

/-- Finite Rademacher `L¹` lower bound. -/
theorem rademacher_l1_lower (n : ℕ) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) * Real.sqrt (∑ i, x i ^ (2 : ℕ))
      ≤ (∑ ε : Fin n → Bool, |weightedSignSum x ε|) / (2 : ℝ) ^ n := by
  set V := ∑ i, x i ^ (2 : ℕ)
  set R := (∑ ε : Fin n → Bool, |weightedSignSum x ε|) / (2 : ℝ) ^ n
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR_nn : 0 ≤ R :=
    div_nonneg (Finset.sum_nonneg fun ε _ => abs_nonneg _) (pow_nonneg (by norm_num) n)
  have hLHS_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt V := by positivity
  suffices h : ((1 / 2 : ℝ) * Real.sqrt V) ^ (2 : ℕ) ≤ R ^ (2 : ℕ) by
    exact (sq_le_sq₀ hLHS_nn hR_nn).mp h
  rw [mul_pow, Real.sq_sqrt hV_nn]
  linarith [rademacher_sq_lower n x]

end QuantitativePR
