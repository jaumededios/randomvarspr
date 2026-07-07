import QuantitativePR.Core.Defs

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace QuantitativePR

def finCoeffL2Sq {n : ℕ} (c : Fin n → ℝ) : ℝ := ∑ i, c i ^ (2 : ℕ)

def finCoeffL2Norm {n : ℕ} (c : Fin n → ℝ) : ℝ := Real.sqrt (finCoeffL2Sq c)

def finCoeffInner {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

lemma finCoeffL2Sq_nonneg {n : ℕ} (c : Fin n → ℝ) : 0 ≤ finCoeffL2Sq c := by
  unfold finCoeffL2Sq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Restrict a finite coefficient vector to a subset of coordinates. -/
def restrictCoeff {n : ℕ} (H : Finset (Fin n)) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ H then c i else 0

/-- Zero out a finite coefficient vector on a subset of coordinates. -/
def tailCoeff {n : ℕ} (H : Finset (Fin n)) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ H then 0 else c i

/-- Finitary head set: the set of indices where `max(|aᵢ|, |bᵢ|) > λ(A)`. -/
noncomputable def headSetFin (A : ℝ) {n : ℕ} (a b : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lambda A < max (|a i|) (|b i|)

def aHeadFin (A : ℝ) {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ :=
  restrictCoeff (headSetFin A a b) a

def bHeadFin (A : ℝ) {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ :=
  restrictCoeff (headSetFin A a b) b

def aTailFin (A : ℝ) {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ :=
  tailCoeff (headSetFin A a b) a

def bTailFin (A : ℝ) {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ :=
  tailCoeff (headSetFin A a b) b

def finD {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a i * a j - b i * b j

def finDH {n : ℕ} (H : Finset (Fin n)) (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  finD (restrictCoeff H a) (restrictCoeff H b)

def finFrobeniusNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ (2 : ℕ)

def finFrobeniusNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (finFrobeniusNormSq M)

lemma finFrobeniusNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ finFrobeniusNormSq M := by
  unfold finFrobeniusNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Finite linear combination `∑ᵢ cᵢ ξᵢ`. -/
def finLinComb {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (c : Fin n → ℝ) : qd.Ω → ℝ :=
  fun ω => ∑ i : Fin n, c i * qd.ξ i ω

/-- Finite epsilon quantity. -/
def finEps {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (a b : Fin n → ℝ) : ℝ :=
  letI := qd.mΩ
  randL1Norm qd.μ (fun ω => (finLinComb qd a ω) ^ (2 : ℕ) - (finLinComb qd b ω) ^ (2 : ℕ))

/-- Finite modulus gap. -/
def finModulusGap {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (a b : Fin n → ℝ) : ℝ :=
  letI := qd.mΩ
  randL2Norm qd.μ (fun ω => |finLinComb qd a ω| - |finLinComb qd b ω|)

lemma finEps_nonneg {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n) (a b : Fin n → ℝ) :
    0 ≤ finEps qd a b := by
  letI := qd.mΩ
  unfold finEps
  exact randL1Norm_nonneg _ _

lemma finModulusGap_nonneg {A B : ℝ} {n : ℕ} (qd : QuantitativeData A B n)
    (a b : Fin n → ℝ) :
    0 ≤ finModulusGap qd a b := by
  letI := qd.mΩ
  unfold finModulusGap randL2Norm
  exact Real.sqrt_nonneg _

-- to_mathlib: Mathlib.Algebra.Order.Ring.Lemmas
/-- The square of the max is at most the sum of the squares. -/
lemma max_sq_le_sq_add_sq (x y : ℝ) :
    max x y ^ (2 : ℕ) ≤ x ^ (2 : ℕ) + y ^ (2 : ℕ) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg x]
  · rw [max_eq_left h]; linarith [sq_nonneg y]

lemma mem_headSetFin_iff {n : ℕ} {A : ℝ} {a b : Fin n → ℝ} {i : Fin n} :
    i ∈ headSetFin A a b ↔ lambda A < max (|a i|) (|b i|) := by
  unfold headSetFin
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem headSetFin_card_le_dStar {n : ℕ} (A : ℝ) (hA : 0 < A) (a b : Fin n → ℝ)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1) :
    ((headSetFin A a b).card : ℝ) ≤ dStar A := by
  set H := headSetFin A a b
  have hLamPos : 0 < lambda A := by unfold lambda; positivity
  have hLamSqPos : 0 < lambda A ^ (2 : ℕ) := sq_pos_of_pos hLamPos
  -- Each i ∈ H has lambda(A) < max(|a i|, |b i|), hence lambda² < a i² + b i²
  have hSum : (H.card : ℝ) * lambda A ^ (2 : ℕ) ≤ 2 := by
    calc (H.card : ℝ) * lambda A ^ (2 : ℕ)
        = ∑ _i ∈ H, lambda A ^ (2 : ℕ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ H, (a i ^ (2 : ℕ) + b i ^ (2 : ℕ)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := mem_headSetFin_iff.mp hi
          calc lambda A ^ (2 : ℕ)
                ≤ max (|a i|) (|b i|) ^ (2 : ℕ) :=
                  pow_le_pow_left₀ hLamPos.le (le_of_lt hi') 2
              _ ≤ |a i| ^ (2 : ℕ) + |b i| ^ (2 : ℕ) :=
                  max_sq_le_sq_add_sq _ _
              _ = a i ^ (2 : ℕ) + b i ^ (2 : ℕ) := by
                  rw [sq_abs, sq_abs]
      _ ≤ ∑ i, a i ^ (2 : ℕ) + ∑ i, b i ^ (2 : ℕ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => by positivity
      _ = 2 := by rw [haNorm, hbNorm]; ring
  -- Therefore |H| ≤ 2 / lambda² = 2^41 / A^6 ≤ dStar A
  calc (H.card : ℝ) ≤ 2 / lambda A ^ (2 : ℕ) := by
          rwa [le_div_iff₀ hLamSqPos]
    _ = (2 : ℝ) ^ (41 : ℕ) / A ^ (6 : ℕ) := by rw [lambda_sq]; ring
    _ ≤ dStar A := by unfold dStar; linarith

theorem headSetFin_tail_max_le_lambda {n : ℕ} (A : ℝ) (hA : 0 < A) (a b : Fin n → ℝ) :
    ∀ i, max (|aTailFin A a b i|) (|bTailFin A a b i|) ≤ lambda A := by
  intro i
  unfold aTailFin bTailFin tailCoeff
  by_cases hi : i ∈ headSetFin A a b
  · -- i ∈ headSetFin: both tails are 0
    simp only [hi, ↓reduceIte, abs_zero, sup_le_iff]
    exact ⟨le_of_lt (by unfold lambda; positivity), le_of_lt (by unfold lambda; positivity)⟩
  · -- i ∉ headSetFin: max(|a i|, |b i|) ≤ lambda A
    simp only [hi, ↓reduceIte, sup_le_iff]
    have := not_lt.mp (mem_headSetFin_iff.not.mp hi)
    exact ⟨le_of_max_le_left this, le_of_max_le_right this⟩

end QuantitativePR
