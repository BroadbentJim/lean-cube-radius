module

public import CubeRadius.Union

@[expose] public section
noncomputable section
open Matrix

namespace CubeRadius.Union

variable {Row Index : Type*} [Fintype Row]

theorem extend_projection {proj : Matrix Row Row ℝ} (hsymm : projᵀ = proj)
    (hidem : proj * proj = proj) (vec : Row → ℝ) :
    ∃ next : Matrix Row Row ℝ, nextᵀ = next ∧ next * next = next ∧ next * proj = proj ∧
      next *ᵥ vec = vec ∧ next.trace ≤ proj.trace + 1 := by
  by_cases hfix : proj *ᵥ vec = vec
  · exact ⟨proj, hsymm, hidem, hidem, hfix, le_add_of_nonneg_right zero_le_one⟩
  let diff := vec - proj *ᵥ vec
  have hne : diff ≠ 0 := sub_ne_zero.mpr (Ne.symm hfix)
  have hnorm : diff ⬝ᵥ diff ≠ 0 := mt dotProduct_self_eq_zero.mp hne
  have hker : proj *ᵥ diff = 0 := by
    rw [show diff = vec - proj *ᵥ vec from rfl, mulVec_sub, mulVec_mulVec, hidem, sub_self]
  have hleft : diff ᵥ* proj = 0 := by
    rw [← hsymm, vecMul_transpose, hker]
  let next := proj + (diff ⬝ᵥ diff)⁻¹ • vecMulVec diff diff
  have hsym : nextᵀ = next := by
    unfold next
    rw [transpose_add, transpose_smul, transpose_vecMulVec, hsymm]
  have hkeep : next * proj = proj := by
    unfold next
    rw [Matrix.add_mul, hidem, Matrix.smul_mul, vecMulVec_mul, hleft,
      vecMulVec_zero, smul_zero, add_zero]
  have hnew : next *ᵥ diff = diff := by
    rw [← vecMul_transpose, hsym]
    unfold next
    rw [vecMul_add, hleft, zero_add, vecMul_smul, vecMul_vecMulVec, smul_smul,
      inv_mul_cancel₀ hnorm, one_smul]
  refine ⟨next, hsym, ?_, hkeep, ?_, ?_⟩
  · change next * (proj + (diff ⬝ᵥ diff)⁻¹ • vecMulVec diff diff) = next
    rw [Matrix.mul_add, hkeep, Matrix.mul_smul, mul_vecMulVec, hnew]
  · have hdecomp : diff + proj *ᵥ vec = vec := sub_add_cancel _ _
    calc
      _ = next *ᵥ (diff + proj *ᵥ vec) := by rw [hdecomp]
      _ = _ := by rw [mulVec_add, hnew, mulVec_mulVec, hkeep, hdecomp]
  · unfold next
    rw [trace_add, trace_smul, trace_vecMulVec, smul_eq_mul, inv_mul_cancel₀ hnorm]

theorem exists_family_projection (vectors : Index → Row → ℝ) (indices : Finset Index) :
    ∃ proj : Matrix Row Row ℝ, projᵀ = proj ∧ proj * proj = proj ∧
      (∀ idx ∈ indices, proj *ᵥ vectors idx = vectors idx) ∧ proj.trace ≤ indices.card := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert idx indices hidx ih =>
    obtain ⟨proj, hs, hi, hfix, htr⟩ := ih
    obtain ⟨next, hsym, hidem, hkeep, hnew, htrace⟩ := extend_projection hs hi (vectors idx)
    refine ⟨next, hsym, hidem, ?_, ?_⟩
    · intro member hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact hnew
      calc
        _ = next *ᵥ (proj *ᵥ vectors member) := by rw [hfix member hmem]
        _ = _ := by rw [mulVec_mulVec, hkeep, hfix member hmem]
    · rw [Finset.card_insert_of_notMem hidx, Nat.cast_add, Nat.cast_one]
      exact htrace.trans (add_le_add_left htr _)

theorem exists_record_projection {n : ℕ} (coeff : Coeff n) (chosen : Finset (Fin (2 * n))) :
    ∃ proj : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      projᵀ = proj ∧ proj * proj = proj ∧ proj * coeff = coeff ∧
      (∀ idx ∈ chosen, proj *ᵥ Pi.single idx 1 = Pi.single idx 1) ∧
      proj.trace ≤ (n : ℝ) + chosen.card := by
  let vectors : (Fin n ⊕ ↥chosen) → Fin (2 * n) → ℝ :=
    Sum.elim coeff.col (fun idx => Pi.single idx.val 1)
  obtain ⟨proj, hs, hi, hfix, htr⟩ := exists_family_projection vectors Finset.univ
  refine ⟨proj, hs, hi, ?_, ?_, ?_⟩
  · apply Matrix.ext_col
    intro col
    rw [col_mul_eq_mulVec_col]
    exact hfix (Sum.inl col) (Finset.mem_univ _)
  · intro idx hidx
    exact hfix (Sum.inr ⟨idx, hidx⟩) (Finset.mem_univ _)
  · simpa using htr

def recordProjection {n : ℕ} (coeff : Coeff n) (chosen : Finset (Fin (2 * n))) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (exists_record_projection coeff chosen).choose

theorem recordProjection_spec {n : ℕ} (coeff : Coeff n) (chosen : Finset (Fin (2 * n))) :
    let proj := recordProjection coeff chosen
    projᵀ = proj ∧ proj * proj = proj ∧ proj * coeff = coeff ∧
      (∀ idx ∈ chosen, proj *ᵥ Pi.single idx 1 = Pi.single idx 1) ∧
      proj.trace ≤ (n : ℝ) + chosen.card :=
  (exists_record_projection coeff chosen).choose_spec

end CubeRadius.Union
end
