module
public import CubeRadius.Defect

@[expose] public section
noncomputable section
open Matrix
open scoped MatrixOrder

namespace CubeRadius.Upper
variable {n : ℕ} {ι : Type} [Fintype ι] {basis : Square n} {block : Matrix (Fin n) ι ℝ}

def correction (basis : Square n) (block : Matrix (Fin n) ι ℝ) :=
  blockᵀ * (1 + basis)⁻¹

theorem correction_eq (hp : basis.PosSemidef) (ht : basis * basisᵀ + block * blockᵀ = 1) :
    basis + block * correction basis block = 1 := by
  have hs : basisᵀ = basis := by simpa using hp.isHermitian.eq
  have hpd := Matrix.PosDef.one.add_posSemidef hp
  have he : block * blockᵀ = (1 - basis) * (1 + basis) := by
    rw [hs] at ht
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      add_comm basis (basis * basis), add_sub_add_right_eq_sub]
    exact eq_sub_of_add_eq' ht
  rw [correction, ← Matrix.mul_assoc, he, Matrix.mul_assoc, posDef_mul_inv hpd, Matrix.mul_one,
    add_sub_cancel]

theorem correction_gram (hp : basis.PosSemidef) (ht : basis * basisᵀ + block * blockᵀ = 1) :
    let corr := correction basis block
    corrᵀ * corr ≤ block * blockᵀ := by
  intro corr
  have hs : basisᵀ = basis := by simpa using hp.isHermitian.eq
  have hpd := Matrix.PosDef.one.add_posSemidef hp
  have hcancel : corr * (1 + basis) = blockᵀ := by
    rw [show corr = blockᵀ * (1 + basis)⁻¹ from rfl, Matrix.mul_assoc, posDef_inv_mul hpd,
      Matrix.mul_one]
  have he : block * corr = 1 - basis := eq_sub_of_add_eq' (correction_eq hp ht)
  let gram := corrᵀ * corr
  have hright : gram * (1 + basis) = 1 - basis := by
    rw [show gram = corrᵀ * corr from rfl, Matrix.mul_assoc, hcancel, ← transpose_mul, he,
      transpose_sub, transpose_one, hs]
  have hleft : (1 + basis) * gram = 1 - basis := by
    have h := congrArg Matrix.transpose hright
    simpa [gram, transpose_add, hs] using h
  have hg : 0 ≤ gram := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    simpa using Matrix.posSemidef_conjTranspose_mul_self corr
  have hcomm : Commute basis gram := by
    have hc := hleft.trans hright.symm
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at hc
    exact add_left_cancel hc
  have hstep : gram ≤ 1 - basis := by
    rw [← hleft, Matrix.add_mul, Matrix.one_mul]
    exact le_add_of_nonneg_right (hcomm.mul_nonneg hp.nonneg hg)
  have hh : Commute basis (1 - basis) := (Commute.one_right _).sub_right (Commute.refl _)
  have hb := hh.mul_nonneg hp.nonneg (hg.trans hstep)
  rw [Matrix.mul_sub, Matrix.mul_one] at hb
  rw [hs] at ht
  exact hstep.trans (by rw [eq_sub_of_add_eq' ht]; exact sub_le_sub_left (sub_nonneg.mp hb) _)

theorem correction_estimates (hp : basis.PosSemidef)
    (ht : basis * basisᵀ + block * blockᵀ = 1) :
    let corr := correction basis block
    fsq corr ≤ (block * blockᵀ).trace ∧
    (∀ i, (corrᵀ * corr) i i ≤ 1 - euclidean (basis.col i) ^ 2) ∧
    (∀ x, ∑ j, (corr *ᵥ x) j ^ 2 ≤ ∑ i, x i ^ 2) := by
  intro corr
  have hle : corrᵀ * corr ≤ block * blockᵀ := correction_gram hp ht
  have hdef := Matrix.le_iff.mp hle
  refine ⟨?_, ?_, ?_⟩
  · rw [fsq_eq_trace_transpose_mul, ← sub_nonneg, ← trace_sub]
    exact hdef.trace_nonneg
  · intro i
    have hdiag := hdef.diag_nonneg (i := i)
    rw [Matrix.sub_apply, eq_sub_of_add_eq' ht, Matrix.sub_apply, Matrix.one_apply_eq] at hdiag
    have hs : basisᵀ = basis := by simpa using hp.isHermitian.eq
    have he : (basis * basisᵀ) i i = euclidean (basis.col i) ^ 2 := by
      rw [euclidean_sq_dot, col_def]
      conv_rhs => rw [hs]
      rfl
    rw [he] at hdiag
    exact sub_nonneg.mp hdiag
  · intro x
    have hbase : 0 ≤ basis * basisᵀ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
    have hcon : corrᵀ * corr ≤ 1 :=
      hle.trans ((le_add_of_nonneg_left hbase).trans_eq ht)
    have h := (Matrix.le_iff.mp hcon).dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_mulVec x corrᵀ, vecMul_transpose, sub_nonneg] at h
    simpa [dotProduct, sq] using h

end CubeRadius.Upper
end
