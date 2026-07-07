import QuantitativePR.Core.Defs

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuantitativePR

def M (A : ℝ) : ℕ := Nat.ceil ((2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ))

def etaBlock (A s : ℝ) : ℝ := s / (4 * M A)

def lambda0 (A s : ℝ) : ℝ := A * Real.sqrt s / 2048

def r0 (A s : ℝ) : ℝ := A ^ (2 : ℕ) * Real.sqrt s / 65536

private lemma etaBlock_eq (A s : ℝ) : etaBlock A s = s / (4 * M A) := rfl

theorem four_etaBlock_M
    (A s : ℝ) (hA : 0 < A) :
    4 * (M A : ℝ) * etaBlock A s = s := by
  rw [etaBlock_eq]
  have hM : (M A : ℝ) ≠ 0 := by
    have hPos : 0 < (M A : ℝ) := by
      rw [M]
      have hDiv : 0 < (2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ) := by
        positivity
      exact_mod_cast Nat.ceil_pos.mpr (by linarith)
    linarith
  field_simp [hM]

private lemma exists_subset_sum_in_range
    {ι : Type*} (U : Finset ι) (w : ι → ℝ) (η : ℝ)
    (hη : 0 < η)
    (hw_nn : ∀ i ∈ U, 0 ≤ w i)
    (hw_small : ∀ i ∈ U, w i ≤ η)
    (h_total : η ≤ ∑ i ∈ U, w i) :
    ∃ S : Finset ι, S ⊆ U ∧ η ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i < 2 * η := by
  open Classical in
  have h_nonempty : (U.powerset.filter (fun S => η ≤ ∑ i ∈ S, w i)).Nonempty :=
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, h_total⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image _ (fun S => ∑ i ∈ S, w i) h_nonempty
  rw [Finset.mem_filter] at hS_mem
  have hS_sub : S ⊆ U := Finset.mem_powerset.mp hS_mem.1
  refine ⟨S, hS_sub, hS_mem.2, ?_⟩
  by_contra h_ge_2eta; push_neg at h_ge_2eta
  have h_all_zero : ∀ j ∈ S, w j = 0 := by
    intro j hj
    have h_erase_ge : η ≤ ∑ i ∈ S.erase j, w i := by
      linarith [Finset.add_sum_erase S w hj, hw_small j (hS_sub hj)]
    have h_erase_qualifies : S.erase j ∈ U.powerset.filter (fun T => η ≤ ∑ i ∈ T, w i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((S.erase_subset j).trans hS_sub),
        h_erase_ge⟩
    linarith [hS_min (S.erase j) h_erase_qualifies, Finset.add_sum_erase S w hj,
      hw_nn j (hS_sub hj)]
  linarith [hS_mem.2, Finset.sum_eq_zero h_all_zero]

theorem exists_block_partition_with_bounds
    {n : ℕ} (A s : ℝ) (a : Fin n → ℝ)
    (hA : 0 < A) (hs_pos : 0 < s)
    (hs : s ≤ ∑ i, a i ^ (2 : ℕ))
    (hmax : ∀ i, a i ^ (2 : ℕ) ≤ etaBlock A s) :
    ∃ G : Fin (M A) → Finset (Fin n),
      (Pairwise fun j k => Disjoint (G j) (G k)) ∧
      (∀ j, etaBlock A s ≤ ∑ i ∈ G j, a i ^ (2 : ℕ)) ∧
      (∀ j, ∑ i ∈ G j, a i ^ (2 : ℕ) ≤ 2 * etaBlock A s) := by
  set η := etaBlock A s
  have hM_pos : (0 : ℝ) < M A := by
    have : 0 < (2 : ℝ) ^ (18 : ℕ) / A ^ (2 : ℕ) := by positivity
    exact_mod_cast Nat.ceil_pos.mpr (by linarith)
  have hη_pos : 0 < η := by
    change 0 < etaBlock A s; unfold etaBlock
    exact div_pos hs_pos
      (mul_pos (by norm_num) (by exact_mod_cast Nat.ceil_pos.mpr (by positivity)))
  suffices h : ∀ (m : ℕ) (U : Finset (Fin n)), 2 * (m : ℝ) * η ≤ ∑ i ∈ U, a i ^ (2 : ℕ) →
      ∃ G : Fin m → Finset (Fin n),
        (∀ j, G j ⊆ U) ∧ (Pairwise fun j k => Disjoint (G j) (G k)) ∧
        (∀ j, η ≤ ∑ i ∈ G j, a i ^ (2 : ℕ)) ∧
        (∀ j, ∑ i ∈ G j, a i ^ (2 : ℕ) < 2 * η) by
    have h_univ : ∑ i ∈ (Finset.univ : Finset (Fin n)), a i ^ (2 : ℕ) = ∑ i, a i ^ (2 : ℕ) := by
      simp
    obtain ⟨G, _, hd, hg, hl⟩ := h (M A) Finset.univ (by
      rw [h_univ]
      calc 2 * (M A : ℝ) * η ≤ 4 * (M A : ℝ) * η := by nlinarith
        _ = s := four_etaBlock_M A s hA
        _ ≤ _ := hs)
    exact ⟨G, hd, hg, fun j => le_of_lt (hl j)⟩
  intro m
  induction m with
  | zero => intro U _; exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j k _ => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro U hU_total
    have hU_ge : η ≤ ∑ i ∈ U, a i ^ (2 : ℕ) := by
      have hm1 : (1 : ℝ) ≤ 2 * (↑(m + 1) : ℝ) := by
        have : (1 : ℝ) ≤ (↑(m + 1) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
        linarith
      calc η = 1 * η := (one_mul η).symm
        _ ≤ 2 * (↑(m + 1) : ℝ) * η := by exact mul_le_mul_of_nonneg_right hm1 hη_pos.le
        _ ≤ _ := hU_total
    obtain ⟨S, hS_sub, hS_ge, hS_lt⟩ := exists_subset_sum_in_range U _ η hη_pos
      (fun i _ => sq_nonneg _) (fun i _ => hmax i) hU_ge
    have hR : 2 * (m : ℝ) * η ≤ ∑ i ∈ U \ S, a i ^ (2 : ℕ) := by
      have hsplit := (Finset.sum_sdiff hS_sub (f := fun i => a i ^ (2 : ℕ))).symm
      have : 2 * (↑(m + 1) : ℝ) * η = 2 * η + 2 * (m : ℝ) * η := by push_cast; ring
      nlinarith
    obtain ⟨G', hG'_sub, hG'_disj, hG'_ge, hG'_lt⟩ := ih (U \ S) hR
    let G : Fin (m + 1) → Finset (Fin n) := fun j =>
      if h : j.val = 0 then S else G' ⟨j.val - 1, by omega⟩
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro j; simp only [G]; split_ifs with h
      · exact hS_sub
      · exact (hG'_sub _).trans Finset.sdiff_subset
    · intro j k hjk; simp only [G]
      split_ifs with hj hk hk
      · exact absurd (by exact Fin.ext (by omega)) hjk
      · exact (Finset.sdiff_disjoint.mono_left (hG'_sub _)).symm
      · exact Finset.sdiff_disjoint.mono_left (hG'_sub _)
      · have : (⟨j.val - 1, by omega⟩ : Fin m) ≠ ⟨k.val - 1, by omega⟩ := by
          intro h; exact hjk (Fin.ext (by simp [Fin.ext_iff] at h; omega))
        exact hG'_disj this
    · intro j; simp only [G]; split_ifs <;> [exact hS_ge; exact hG'_ge _]
    · intro j; simp only [G]; split_ifs <;> [exact hS_lt; exact hG'_lt _]

end QuantitativePR
