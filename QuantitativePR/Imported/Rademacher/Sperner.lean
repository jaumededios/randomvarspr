import QuantitativePR.Imported.Rademacher.Basic
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Probability.Moments.Variance

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

/-! ### Sperner antichain bound for weighted sign sums -/

private lemma toFinset_injective (n : ℕ) :
    Function.Injective (fun ε : Fin n → Bool =>
      Finset.univ.filter (fun i => ε i = true)) := by
  intro ε₁ ε₂ h
  funext i
  have hmem : ε₁ i = true ↔ ε₂ i = true := by
    have h' := Finset.ext_iff.mp h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
    exact h'
  cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp_all

private lemma subset_imp {n : ℕ} (ε₁ ε₂ : Fin n → Bool)
    (hsub : Finset.univ.filter (fun i => ε₁ i = true) ⊆
            Finset.univ.filter (fun i => ε₂ i = true))
    (i : Fin n) (h1 : ε₁ i = true) : ε₂ i = true := by
  have : i ∈ Finset.univ.filter (fun j => ε₁ j = true) := by simp [h1]
  have := hsub this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

private lemma weightedSignSum_diff_of_subset {n : ℕ} (b : Fin n → ℝ) (a : ℝ)
    (hb : ∀ i, a ≤ b i) (ha : 0 < a)
    (ε₁ ε₂ : Fin n → Bool)
    (hsub : Finset.univ.filter (fun i => ε₁ i = true) ⊆
            Finset.univ.filter (fun i => ε₂ i = true))
    (hne : ε₁ ≠ ε₂) :
    weightedSignSum b ε₂ - weightedSignSum b ε₁ ≥ 2 * a := by
  have hne' : Finset.univ.filter (fun i => ε₁ i = true) ≠
              Finset.univ.filter (fun i => ε₂ i = true) := by
    intro heq; exact hne (toFinset_injective n heq)
  have hsub_strict := ssubset_of_subset_of_ne hsub hne'
  obtain ⟨j, hj_mem, hj_nmem⟩ := Finset.exists_of_ssubset hsub_strict
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem hj_nmem
  have hj_false : ε₁ j = false := by
    cases h : ε₁ j
    · rfl
    · exact absurd h hj_nmem
  have hterm_nn : ∀ i ∈ Finset.univ,
      0 ≤ signed (ε₂ i) * b i - signed (ε₁ i) * b i := by
    intro i _
    rw [show signed (ε₂ i) * b i - signed (ε₁ i) * b i =
        (signed (ε₂ i) - signed (ε₁ i)) * b i from by ring]
    have hbi : 0 ≤ b i := le_trans (le_of_lt ha) (hb i)
    apply mul_nonneg _ hbi
    cases h1 : ε₁ i
    · cases h2 : ε₂ i <;> simp [signed]
    · have h2 := subset_imp ε₁ ε₂ hsub i h1
      simp [h2, signed]
  have hterm_j : signed (ε₂ j) * b j - signed (ε₁ j) * b j ≥ 2 * a := by
    rw [hj_mem, hj_false]; simp [signed]; linarith [hb j]
  have hdiff : weightedSignSum b ε₂ - weightedSignSum b ε₁ =
      ∑ i : Fin n, (signed (ε₂ i) * b i - signed (ε₁ i) * b i) := by
    simp only [weightedSignSum, ← Finset.sum_sub_distrib]
  rw [hdiff]
  calc ∑ i : Fin n, (signed (ε₂ i) * b i - signed (ε₁ i) * b i)
      ≥ signed (ε₂ j) * b j - signed (ε₁ j) * b j :=
        Finset.single_le_sum hterm_nn (Finset.mem_univ j)
    _ ≥ 2 * a := hterm_j

open Classical in
theorem weighted_sign_interval_antichain
    (n : ℕ) (b : Fin n → ℝ) (a : ℝ)
    (hb : ∀ i, a ≤ b i) (ha : 0 < a)
    (I : Set ℝ) (hI : ∀ x y, x ∈ I → y ∈ I → |x - y| < 2 * a) :
    (Finset.univ.filter (fun ε : Fin n → Bool =>
        weightedSignSum b ε ∈ I)).card
      ≤ n.choose (n / 2) := by
  set toFS := fun ε : Fin n → Bool => Finset.univ.filter (fun i => ε i = true)
  set F := Finset.univ.filter (fun ε : Fin n → Bool => weightedSignSum b ε ∈ I)
  set 𝒜 := F.image toFS
  have hcard : 𝒜.card = F.card :=
    Finset.card_image_of_injective F (toFinset_injective n)
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ hne hsub
    rw [Finset.mem_coe, Finset.mem_image] at hs₁ hs₂
    obtain ⟨ε₁, hε₁_mem, rfl⟩ := hs₁
    obtain ⟨ε₂, hε₂_mem, rfl⟩ := hs₂
    rw [Finset.mem_filter] at hε₁_mem hε₂_mem
    have hε_ne : ε₁ ≠ ε₂ := fun h => hne (congrArg toFS h)
    have hdiff := weightedSignSum_diff_of_subset b a hb ha ε₁ ε₂ hsub hε_ne
    have hsmall := hI _ _ hε₂_mem.2 hε₁_mem.2
    have : 2 * a ≤ |weightedSignSum b ε₂ - weightedSignSum b ε₁| :=
      le_trans hdiff (le_abs_self _)
    linarith
  rw [← hcard]
  have hsperner := IsAntichain.sperner hanti
  rwa [Fintype.card_fin] at hsperner

/-! ### Central binomial bound -/

private lemma centralBinom_le_four_mul (m : ℕ) :
    Nat.centralBinom (m + 1) ≤ 4 * Nat.centralBinom m := by
  have h := Nat.succ_mul_centralBinom_succ m
  have hpos := Nat.succ_pos m
  have h2 : 2 * (2 * m + 1) ≤ 4 * (m + 1) := by omega
  have h3 : (m + 1) * Nat.centralBinom (m + 1) ≤ (m + 1) * (4 * Nat.centralBinom m) := by
    rw [h]
    calc 2 * (2 * m + 1) * Nat.centralBinom m
        ≤ 4 * (m + 1) * Nat.centralBinom m := Nat.mul_le_mul_right _ h2
      _ = (m + 1) * (4 * Nat.centralBinom m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

private lemma centralBinom_four_pow_antitone {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Nat.centralBinom m₂ * 4 ^ m₁ ≤ Nat.centralBinom m₁ * 4 ^ m₂ := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  induction d with
  | zero => simp
  | succ d ih =>
    calc Nat.centralBinom (m₁ + (d + 1)) * 4 ^ m₁
        ≤ 4 * Nat.centralBinom (m₁ + d) * 4 ^ m₁ :=
          Nat.mul_le_mul_right _ (centralBinom_le_four_mul _)
      _ = Nat.centralBinom (m₁ + d) * 4 ^ m₁ * 4 := by ring
      _ ≤ Nat.centralBinom m₁ * 4 ^ (m₁ + d) * 4 :=
          Nat.mul_le_mul_right _ (ih (Nat.le_add_right m₁ d))
      _ = Nat.centralBinom m₁ * 4 ^ (m₁ + (d + 1)) := by
          rw [show m₁ + (d + 1) = (m₁ + d) + 1 from by omega, pow_succ]; ring

set_option maxRecDepth 2000 in
private lemma centralBinom_128_bound : Nat.centralBinom 128 * 16 ≤ 4 ^ 128 := by
  decide

private lemma centralBinom_div_four_pow_le (m : ℕ) (hm : 128 ≤ m) :
    (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m ≤ 1 / 16 := by
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (4:ℝ) ^ m) (by norm_num : (0:ℝ) < 16)]
  simp only [one_mul]
  have h1 : (Nat.centralBinom m : ℝ) * (4:ℝ)^128 ≤
      (Nat.centralBinom 128 : ℝ) * (4:ℝ)^m := by
    exact_mod_cast centralBinom_four_pow_antitone hm
  have h2 : (Nat.centralBinom 128 : ℝ) * 16 ≤ (4:ℝ)^128 := by
    exact_mod_cast centralBinom_128_bound
  have h4_128_pos : (0:ℝ) < (4:ℝ)^128 := by positivity
  have key : (Nat.centralBinom m : ℝ) * 16 * (4:ℝ)^128 ≤ (4:ℝ)^m * (4:ℝ)^128 := by
    calc (Nat.centralBinom m : ℝ) * 16 * (4:ℝ)^128
        = (Nat.centralBinom m : ℝ) * (4:ℝ)^128 * 16 := by ring
      _ ≤ (Nat.centralBinom 128 : ℝ) * (4:ℝ)^m * 16 :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = (Nat.centralBinom 128 : ℝ) * 16 * (4:ℝ)^m := by ring
      _ ≤ (4:ℝ)^128 * (4:ℝ)^m :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (4:ℝ)^m * (4:ℝ)^128 := by ring
  exact le_of_mul_le_mul_right key h4_128_pos

private lemma centralBinom_succ_eq (m : ℕ) :
    Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 from by omega]
  rw [Nat.choose_succ_succ]
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    conv_lhs => rw [show m + 1 = (2 * m + 1) - m from by omega]
    exact Nat.choose_symm (by omega)
  linarith [hsymm]

private lemma choose_middle_div_two_pow_le (n : ℕ) (hn : 256 ≤ n) :
    (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n ≤ 1 / 16 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 128 ≤ m := by omega
    rw [show (m + m) / 2 = m from by omega]
    rw [show (m + m).choose m = Nat.centralBinom m from by
      rw [Nat.centralBinom_eq_two_mul_choose]; congr 1; omega]
    rw [show (2 : ℝ) ^ (m + m) = (4 : ℝ) ^ m from by
      rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, ← pow_mul]; congr 1; omega]
    exact centralBinom_div_four_pow_le m hm
  · have hm1 : 128 ≤ m + 1 := by omega
    rw [show (2 * m + 1) / 2 = m from by omega]
    have hid : (Nat.centralBinom (m + 1) : ℝ) = 2 * ((2 * m + 1).choose m : ℝ) :=
      by exact_mod_cast centralBinom_succ_eq m
    have h2n : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num, ← pow_mul]; ring
    calc ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1)
        = ((2 * m + 1).choose m : ℝ) / (2 * (4 : ℝ) ^ m) := by rw [h2n]
      _ = (Nat.centralBinom (m + 1) : ℝ) / (4 * (4 : ℝ) ^ m) := by
          rw [hid]; ring_nf
      _ = (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
          congr 1; rw [pow_succ]; ring
      _ ≤ 1 / 16 := centralBinom_div_four_pow_le (m + 1) hm1

open Classical in
theorem weighted_sign_interval_prob_le_inv_sqrt
    (n : ℕ) (b : Fin n → ℝ) (a : ℝ) (I : Set ℝ)
    (hb : ∀ i, a ≤ b i) (ha : 0 < a)
    (hI : ∀ x y, x ∈ I → y ∈ I → |x - y| < 2 * a)
    (hlarge : 256 ≤ n) :
    ((Finset.univ.filter (fun ε : Fin n → Bool =>
        weightedSignSum b ε ∈ I)).card : ℝ) / (2 : ℝ) ^ n ≤ 1 / 16 := by
  calc ((Finset.univ.filter (fun ε : Fin n → Bool =>
          weightedSignSum b ε ∈ I)).card : ℝ) / (2 : ℝ) ^ n
      ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast weighted_sign_interval_antichain n b a hb ha I hI
    _ ≤ 1 / 16 := choose_middle_div_two_pow_le n hlarge

end QuantitativePR
