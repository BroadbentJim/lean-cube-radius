module

public import CubeRadius.Normalize

@[expose] public section
noncomputable section
open Matrix
open scoped MatrixOrder

namespace CubeRadius.Upper

variable {n : ℕ}

theorem reflection_step {source target : Vec n}
    (heq : source ⬝ᵥ source = target ⬝ᵥ target) :
    ∃ rot : Square n, rotᵀ * rot = 1 ∧ rot *ᵥ source = target ∧
      ∀ vec, source ⬝ᵥ vec = target ⬝ᵥ vec → rot *ᵥ vec = vec := by
  by_cases hsame : source = target
  · subst target
    exact ⟨1, by simp⟩
  let diff := source - target
  have hd : diff ⬝ᵥ diff ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hsame)
  let factor := 2 / (diff ⬝ᵥ diff)
  let rot : Square n := 1 - factor • vecMulVec diff diff
  have hsym : rotᵀ = rot := by
    unfold rot
    rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have hact (vec : Vec n) : rot *ᵥ vec = vec - (factor * (diff ⬝ᵥ vec)) • diff := by
    rw [← vecMul_transpose, hsym]
    unfold rot
    rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul,
      dotProduct_comm vec diff]
  have hflip : rot *ᵥ diff = -diff := by
    rw [hact, show factor * (diff ⬝ᵥ diff) = 2 from div_mul_cancel₀ _ hd, two_smul,
      ← sub_sub, sub_self, zero_sub]
  refine ⟨rot, ?_, ?_, ?_⟩
  · rw [hsym]
    change rot * (1 - factor • vecMulVec diff diff) = 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hflip, neg_vecMulVec,
      smul_neg, sub_neg_eq_add]
    exact sub_add_cancel _ _
  · have hdot : 2 * (diff ⬝ᵥ source) = diff ⬝ᵥ diff := by
      unfold diff
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm target source, heq]
      ring
    have hcoef : factor * (diff ⬝ᵥ source) = 1 := by
      rw [show factor = 2 / (diff ⬝ᵥ diff) from rfl, div_mul_eq_mul_div, hdot, div_self hd]
    rw [hact, hcoef, one_smul]
    exact sub_sub_cancel _ _
  · intro vec hdot
    have hzero : diff ⬝ᵥ vec = 0 := by rw [show diff = source - target from rfl,
      sub_dotProduct, hdot, sub_self]
    rw [hact, hzero, mul_zero, zero_smul, sub_zero]

theorem exists_orthogonal_of_gram_eq {Index : Type*} {source target : Matrix (Fin n) Index ℝ}
    (hgram : sourceᵀ * source = targetᵀ * target) [Fintype Index] :
    ∃ rot : Square n, rotᵀ * rot = 1 ∧ rot * source = target := by
  classical
  have partial_match (indices : Finset Index) :
      ∃ rot : Square n, rotᵀ * rot = 1 ∧
        ∀ idx ∈ indices, (rot * source).col idx = target.col idx := by
    induction indices using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert idx indices _ ih =>
      obtain ⟨rot, hrot, hfix⟩ := ih
      have hnew : (rot * source)ᵀ * (rot * source) = targetᵀ * target := by
        rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc sourceᵀ, hrot,
          Matrix.mul_one, hgram]
      have hdot (other : Index) : (rot * source).col idx ⬝ᵥ (rot * source).col other =
          target.col idx ⬝ᵥ target.col other := congrArg (fun mat => mat idx other) hnew
      obtain ⟨step, hstep, hmatch, hkeep⟩ := reflection_step (hdot idx)
      refine ⟨step * rot, ?_, ?_⟩
      · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc rotᵀ, hstep, Matrix.mul_one,
          hrot]
      · intro other hother
        rw [Matrix.mul_assoc, col_mul_eq_mulVec_col]
        rcases Finset.mem_insert.mp hother with rfl | hmem
        · exact hmatch
        have hprev := hfix other hmem
        have hcross := hdot other
        rw [hprev] at hcross ⊢
        exact hkeep _ hcross
  obtain ⟨rot, hrot, hfix⟩ := partial_match Finset.univ
  exact ⟨rot, hrot, Matrix.ext_col fun idx => hfix idx (Finset.mem_univ _)⟩

theorem exists_polar (mat : Square n) :
    ∃ rot : Square n, rotᵀ * rot = 1 ∧ (rot * mat).PosSemidef := by
  have hgram : (matᵀ * mat).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self mat
  let root := CFC.sqrt (matᵀ * mat)
  have hroot : root.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have heq : matᵀ * mat = rootᵀ * root := by
    have hsym : rootᵀ = root := by simpa using hroot.isHermitian.eq
    rw [hsym, ← sq]
    exact (CFC.sq_sqrt _ hgram.nonneg).symm
  obtain ⟨rot, hrot, hmatch⟩ := exists_orthogonal_of_gram_eq heq
  exact ⟨rot, hrot, hmatch.symm ▸ hroot⟩

theorem exists_normalized_psd [NeZero n] {p : Vec n → ℝ} {weight : ℝ}
    (hp : Admissible p) (hw : 0 < weight) :
    ∃ change basis point : Square n, IsUnit change ∧
      Optimal (change.mulVec '' dualBall p) weight basis point ∧
      total weight basis point = 1 ∧ basis.PosSemidef := by
  obtain ⟨change, basis, point, hu, opt, htotal⟩ := exists_normalized hp hw
  obtain ⟨rot, hrot, hpsd⟩ := exists_polar basis
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hrot
  have hr : IsUnit rot := ⟨⟨rot, rotᵀ, hright, hrot⟩, rfl⟩
  refine ⟨rot * change, rot * basis, rot * point * rotᵀ, hr.mul hu, ?_, ?_, hpsd⟩
  · have hopt := opt.map hr
    rw [Set.image_image] at hopt
    simpa only [Function.comp_def, mulVec_mulVec] using hopt
  · rw [total_map, htotal, Matrix.mul_one, hright]

end CubeRadius.Upper
end
