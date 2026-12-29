module

public import CubeRadius.Normalize
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

open Matrix
open scoped MatrixOrder

namespace CubeRadius.Upper

section Minors

variable {Axis Gen : Type*} [Fintype Axis] [DecidableEq Axis] [Fintype Gen] [DecidableEq Gen]

def minorSum (mat : Matrix Axis Axis ℝ) (size : ℕ) : ℝ :=
  ∑ subset ∈ (Finset.univ : Finset Axis).powersetCard size,
    (mat.submatrix (Subtype.val : subset → Axis) Subtype.val).det

theorem minorSum_top (mat : Matrix Axis Axis ℝ) :
    minorSum mat (Fintype.card Axis) = mat.det := by
  rw [minorSum, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]
  let equiv : (Finset.univ : Finset Axis) ≃ Axis :=
    ⟨Subtype.val, fun idx => ⟨idx, Finset.mem_univ idx⟩, fun _ => rfl, fun _ => rfl⟩
  exact Matrix.det_submatrix_equiv_self equiv mat

theorem minorSum_mul_comm (left : Matrix Axis Gen ℝ) (right : Matrix Gen Axis ℝ) (size : ℕ) :
    minorSum (left * right) size = minorSum (right * left) size := by
  rw [minorSum, minorSum, ← Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    ← Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Matrix.map_mul, Matrix.map_mul,
    ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

theorem minorSum_complement_comm (mat : Matrix Axis Axis ℝ) {size : ℕ}
    (hsize : size ≤ Fintype.card Axis) :
    minorSum (1 - matᵀ * mat) size = minorSum (1 - mat * matᵀ) size := by
  have hshift (base : Matrix Axis Axis ℝ) :
      (1 - base).charpoly = (-base).charpoly.comp (Polynomial.X + Polynomial.C (-1)) := by
    rw [← Matrix.charpoly_sub_scalar, map_neg, map_one, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  have heq : (1 - matᵀ * mat).charpoly = (1 - mat * matᵀ).charpoly := by
    rw [hshift, hshift, ← Matrix.neg_mul, Matrix.charpoly_mul_comm, Matrix.mul_neg]
  have hcoeff := congrArg (fun poly : Polynomial ℝ => poly.coeff (Fintype.card Axis - size)) heq
  rw [Matrix.charpoly_coeff_eq_sum_minors _ size hsize,
    Matrix.charpoly_coeff_eq_sum_minors _ size hsize] at hcoeff
  exact mul_left_cancel₀ (by simp : (-1 : ℝ) ^ size ≠ 0) hcoeff

theorem one_le_det_add_psd {mat : Matrix Axis Axis ℝ} (hmat : mat.PosSemidef) :
    1 ≤ (1 + mat).det := by
  have hexp : (mat + 1).det = ∑ subset : Finset Axis,
      (mat.submatrix (Subtype.val : subset → Axis) Subtype.val).det := by
    simp_rw [← Matrix.det_piecewise_one_eq_submatrix_det]
    exact Matrix.detRowAlternating.map_add_univ mat (1 : Matrix Axis Axis ℝ)
  rw [add_comm, hexp]
  have hle := Finset.single_le_sum
    (f := fun subset : Finset Axis => (mat.submatrix (Subtype.val : subset → Axis) Subtype.val).det)
    (fun _ _ => (hmat.submatrix _).det_nonneg) (Finset.mem_univ ∅)
  simpa using hle

theorem det_mono_psd {small large : Matrix Axis Axis ℝ}
    (hsmall : small.PosSemidef) (hdiff : (large - small).PosSemidef) :
    small.det ≤ large.det := by
  have hlarge := hdiff.add hsmall
  rw [sub_add_cancel] at hlarge
  by_cases hzero : small.det = 0
  · rw [hzero]
    exact hlarge.det_nonneg
  let root := CFC.sqrt (large - small)
  have hs : rootᵀ = root := by
    simpa using (CFC.sqrt_nonneg (large - small)).posSemidef.isHermitian.eq
  have heq : large = small + root * rootᵀ := by
    rw [hs, ← sq, show root ^ 2 = large - small from CFC.sq_sqrt _ hdiff.nonneg,
      add_sub_cancel]
  have hpos := hsmall.inv.conjTranspose_mul_mul_same root
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpos
  rw [heq, Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr hzero)]
  exact le_mul_of_one_le_right hsmall.det_nonneg (one_le_det_add_psd hpos)

theorem minorSum_mono_psd {small large : Matrix Axis Axis ℝ}
    (hsmall : small.PosSemidef) (hdiff : (large - small).PosSemidef) (size : ℕ) :
    minorSum small size ≤ minorSum large size := by
  refine Finset.sum_le_sum fun subset _ => det_mono_psd (hsmall.submatrix _) ?_
  exact hdiff.submatrix (Subtype.val : subset → Axis)

theorem gram_det_le_minorSum {mat : Matrix Axis Gen ℝ} {large : Matrix Axis Axis ℝ}
    (hdiff : (large - mat * matᵀ).PosSemidef) :
    (matᵀ * mat).det ≤ minorSum large (Fintype.card Gen) := by
  rw [← minorSum_top, minorSum_mul_comm]
  refine minorSum_mono_psd ?_ hdiff _
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

end Minors

section Deletion

variable {dim : ℕ} {Gen : Type*} [Fintype Gen] [DecidableEq Gen]

def selectedColumns (basis : Square dim) (subset : Finset (Fin dim)) :
    Matrix (Fin dim) subset ℝ :=
  basis.submatrix id Subtype.val

theorem whitened_gram_det (change : Square dim) (inserted : Matrix (Fin dim) Gen ℝ)
    (hchange : change * (1 + inserted * insertedᵀ) * changeᵀ = 1) :
    ((change * inserted)ᵀ * (change * inserted)).det =
      change.det ^ 2 * (insertedᵀ * inserted).det := by
  have hleft : changeᵀ * change * (1 + inserted * insertedᵀ) = 1 := by
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hchange
  have hpush : inserted * (1 + insertedᵀ * inserted) =
      (1 + inserted * insertedᵀ) * inserted := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have heq : (change * inserted)ᵀ * (change * inserted) * (1 + insertedᵀ * inserted) =
      insertedᵀ * inserted := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc change inserted, hpush,
      Matrix.mul_assoc, ← Matrix.mul_assoc changeᵀ, ← Matrix.mul_assoc (changeᵀ * change),
      hleft, Matrix.one_mul]
  have hdet := congrArg Matrix.det hchange
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
    Matrix.det_one_add_mul_comm] at hdet
  have hcancel : change.det ^ 2 * (1 + insertedᵀ * inserted).det = 1 := by
    rw [sq, mul_right_comm, hdet]
  calc
    _ = change.det ^ 2 * ((change * inserted)ᵀ * (change * inserted)).det *
        (1 + insertedᵀ * inserted).det := by rw [mul_right_comm, hcancel, one_mul]
    _ = _ := by rw [mul_assoc, ← Matrix.det_mul, heq]

omit [DecidableEq Gen] in
theorem whitened_gram_le (change basis : Square dim) (inserted : Matrix (Fin dim) Gen ℝ)
    (hchange : change * (1 + inserted * insertedᵀ) * changeᵀ = 1)
    (hbase : (1 - basis * basisᵀ).PosSemidef) :
    (1 - change * basis * (change * basis)ᵀ -
      change * inserted * (change * inserted)ᵀ).PosSemidef := by
  have hpos := hbase.mul_mul_conjTranspose_same change
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpos
  have hexpand : change * changeᵀ + change * inserted * (change * inserted)ᵀ = 1 := by
    rw [← hchange, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hexpand, add_sub_right_comm, add_sub_cancel_right, Matrix.transpose_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at hpos
  simpa only [Matrix.mul_assoc] using hpos

omit [DecidableEq Gen] in
theorem deleted_minor (change basis : Square dim) (inserted : Matrix (Fin dim) Gen ℝ)
    (hchange : change * (1 + inserted * insertedᵀ) * changeᵀ = 1)
    (subset : Finset (Fin dim)) :
    ((1 - (change * basis)ᵀ * (change * basis)).submatrix
      (Subtype.val : subset → Fin dim) Subtype.val).det =
      change.det ^ 2 * (1 + inserted * insertedᵀ -
        selectedColumns basis subset * (selectedColumns basis subset)ᵀ).det := by
  let block := selectedColumns basis subset
  change ((1 : Square dim).submatrix (Subtype.val : subset → Fin dim) Subtype.val -
    (change * block)ᵀ * (change * block)).det = _
  rw [Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one_sub_mul_comm]
  conv_lhs => rw [← hchange]
  have hfactor : change * (1 + inserted * insertedᵀ) * changeᵀ -
      change * block * (change * block)ᵀ =
      change * (1 + inserted * insertedᵀ - block * blockᵀ) * changeᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq, mul_right_comm]

theorem deletion_estimate (basis : Square dim) (inserted : Matrix (Fin dim) Gen ℝ)
    (hbase : (1 - basis * basisᵀ).PosSemidef) :
    (insertedᵀ * inserted).det ≤
      ∑ subset ∈ (Finset.univ : Finset (Fin dim)).powersetCard (Fintype.card Gen),
        (1 + inserted * insertedᵀ -
          selectedColumns basis subset * (selectedColumns basis subset)ᵀ).det := by
  have hpos : (1 + inserted * insertedᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)
  obtain ⟨change, hunit, hchange⟩ := whitening hpos
  have hdet : 0 < change.det ^ 2 :=
    sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
  have hbound := gram_det_le_minorSum (whitened_gram_le change basis inserted hchange hbase)
  rw [whitened_gram_det change inserted hchange] at hbound
  apply le_of_mul_le_mul_left _ hdet
  refine hbound.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  by_cases hsize : Fintype.card Gen ≤ Fintype.card (Fin dim)
  · rw [← minorSum_complement_comm _ hsize]
    exact Finset.sum_congr rfl fun subset _ => deleted_minor change basis inserted hchange subset
  · have hempty : (Finset.univ : Finset (Fin dim)).powersetCard (Fintype.card Gen) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; exact lt_of_not_ge hsize)
    rw [minorSum, hempty, Finset.sum_empty, Finset.sum_empty]

end Deletion

section Replacement

variable {dim : ℕ} {Gen : Type*}

def replaceColumns (basis : Square dim) (inserted : Matrix (Fin dim) Gen ℝ)
    (subset : Finset (Fin dim)) (order : subset ≃ Gen) : Square dim :=
  Matrix.of fun row col =>
    if hmem : col ∈ subset then inserted row (order ⟨col, hmem⟩) else basis row col

theorem retained_gram (mat : Square dim) (subset : Finset (Fin dim)) (row col : Fin dim) :
    (mat * matᵀ - selectedColumns mat subset * (selectedColumns mat subset)ᵀ) row col =
      ∑ idx ∈ subsetᶜ, mat row idx * mat col idx := by
  have hsub : (selectedColumns mat subset * (selectedColumns mat subset)ᵀ) row col =
      ∑ idx ∈ subset, mat row idx * mat col idx := by
    rw [Finset.sum_subtype subset (fun _ => Iff.rfl)]
    rfl
  rw [Matrix.sub_apply, hsub, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [← Finset.sum_add_sum_compl subset, add_sub_cancel_left]

variable [Fintype Gen]

theorem replaceColumns_gram (basis : Square dim) (inserted : Matrix (Fin dim) Gen ℝ)
    (subset : Finset (Fin dim)) (order : subset ≃ Gen) :
    let other := replaceColumns basis inserted subset order
    other * otherᵀ = basis * basisᵀ -
      selectedColumns basis subset * (selectedColumns basis subset)ᵀ + inserted * insertedᵀ := by
  intro other
  have hnew : selectedColumns other subset * (selectedColumns other subset)ᵀ =
      inserted * insertedᵀ := by
    ext row col
    rw [Matrix.mul_apply, Matrix.mul_apply, ← order.sum_comp]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp [selectedColumns, other, replaceColumns, idx.property]
  rw [← hnew, ← sub_eq_iff_eq_add]
  ext row col
  rw [retained_gram, retained_gram]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  simp [other, replaceColumns, Finset.mem_compl.mp hidx]

variable {basis point : Square dim} {body : Set (Vec dim)} {weight : ℝ}

omit [Fintype Gen] in
theorem Optimal.replaceColumns_mem (opt : Optimal body weight basis point)
    (inserted : Matrix (Fin dim) Gen ℝ)
    (hcols : ∀ idx, Real.sqrt dim • inserted.col idx ∈ body)
    (subset : Finset (Fin dim)) (order : subset ≃ Gen) :
    replaceColumns basis inserted subset order ∈ columns body := by
  intro idx
  by_cases hmem : idx ∈ subset
  · have heq : (replaceColumns basis inserted subset order).col idx =
        inserted.col (order ⟨idx, hmem⟩) := by
      funext row
      simp [Matrix.col, replaceColumns, hmem]
    rw [heq]
    exact hcols _
  · have heq : (replaceColumns basis inserted subset order).col idx = basis.col idx := by
      funext row
      simp [Matrix.col, replaceColumns, hmem]
    rw [heq]
    exact opt.cols idx

theorem Optimal.deleted_det_le (opt : Optimal body weight basis point)
    (hnorm : total weight basis point = 1)
    (inserted : Matrix (Fin dim) Gen ℝ)
    (hcols : ∀ idx, Real.sqrt dim • inserted.col idx ∈ body)
    (subset : Finset (Fin dim)) (hsize : subset.card = Fintype.card Gen) :
    (1 + inserted * insertedᵀ - selectedColumns basis subset *
      (selectedColumns basis subset)ᵀ).det ≤ 1 := by
  let order : subset ≃ Gen := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsize])
  have hmax := opt.maximal _ (opt.replaceColumns_mem inserted hcols subset order) _ opt.member
  rw [hnorm, Matrix.det_one, total, replaceColumns_gram] at hmax
  rw [← hnorm, total]
  refine le_trans (le_of_eq ?_) hmax
  congr 1
  abel

variable [DecidableEq Gen]

theorem Optimal.scaled_gram_det_le (opt : Optimal body weight basis point)
    (hw : 0 ≤ weight) (hnorm : total weight basis point = 1)
    (inserted : Matrix (Fin dim) Gen ℝ)
    (hcols : ∀ idx, Real.sqrt dim • inserted.col idx ∈ body) :
    (insertedᵀ * inserted).det ≤ (dim.choose (Fintype.card Gen) : ℝ) := by
  have hbase : (1 - basis * basisᵀ).PosSemidef := by
    rw [← hnorm, total, add_sub_cancel_left]
    exact (contacts_psd opt.member).smul hw
  refine (deletion_estimate basis inserted hbase).trans ?_
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin dim)).powersetCard
    (Fintype.card Gen)) (fun subset hsub =>
      opt.deleted_det_le hnorm inserted hcols subset (Finset.mem_powersetCard.mp hsub).2)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] using hle

theorem Optimal.gram_det_le_choose [NeZero dim] (opt : Optimal body weight basis point)
    (hw : 0 ≤ weight) (hnorm : total weight basis point = 1)
    (points : Matrix (Fin dim) Gen ℝ) (hcols : ∀ idx, points.col idx ∈ body) :
    (pointsᵀ * points).det ≤ (dim : ℝ) ^ Fintype.card Gen * dim.choose (Fintype.card Gen) := by
  have hdim : 0 < dim := Nat.pos_of_ne_zero (NeZero.ne dim)
  have hs : Real.sqrt dim ≠ 0 := by positivity
  let inserted := (Real.sqrt dim)⁻¹ • points
  have hscaled : Real.sqrt dim • inserted = points := smul_inv_smul₀ hs _
  have hmem : ∀ idx, Real.sqrt dim • inserted.col idx ∈ body := by
    intro idx
    change (Real.sqrt dim • inserted).col idx ∈ body
    rw [hscaled]
    exact hcols _
  have hle := opt.scaled_gram_det_le hw hnorm inserted hmem
  rw [← hscaled, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Matrix.det_smul]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end Replacement

theorem choose_width_bound (dim size : ℕ) :
    (dim : ℝ) ^ size * dim.choose size ≤ (Real.exp 1 * (dim : ℝ) ^ 2 / size) ^ size := by
  rcases Nat.eq_zero_or_pos size with heq | hpos
  · simp [heq]
  have hexp : (size : ℝ) ^ size / size.factorial ≤ Real.exp 1 ^ size := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp size (Nat.cast_nonneg _) size
  calc
    _ ≤ (dim : ℝ) ^ size * ((dim : ℝ) ^ size / size.factorial) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div size dim) (by positivity)
    _ = ((size : ℝ) ^ size / size.factorial) * ((dim : ℝ) ^ 2 / size) ^ size := by
      rw [div_pow, ← pow_mul, mul_comm 2, pow_mul]
      field_simp
    _ ≤ Real.exp 1 ^ size * ((dim : ℝ) ^ 2 / size) ^ size :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = _ := by rw [← mul_pow, mul_div_assoc]

theorem Optimal.gram_det_le {dim size : ℕ} [NeZero dim] {basis point : Square dim}
    {body : Set (Vec dim)} {weight : ℝ} (opt : Optimal body weight basis point)
    (hw : 0 ≤ weight) (hnorm : total weight basis point = 1)
    (points : Matrix (Fin dim) (Fin size) ℝ) (hcols : ∀ idx, points.col idx ∈ body) :
    (pointsᵀ * points).det ≤ (dim : ℝ) ^ size * dim.choose size ∧
      (dim : ℝ) ^ size * dim.choose size ≤ (Real.exp 1 * (dim : ℝ) ^ 2 / size) ^ size := by
  refine ⟨?_, choose_width_bound dim size⟩
  simpa only [Fintype.card_fin] using opt.gram_det_le_choose hw hnorm points hcols

theorem Optimal.gram_det_le_exp {dim : ℕ} [NeZero dim]
    {Gen : Type*} [Fintype Gen] [DecidableEq Gen] {basis point : Square dim}
    {body : Set (Vec dim)} {weight : ℝ} (opt : Optimal body weight basis point)
    (hw : 0 ≤ weight) (hnorm : total weight basis point = 1)
    (points : Matrix (Fin dim) Gen ℝ) (hcols : ∀ idx, points.col idx ∈ body) :
    (pointsᵀ * points).det ≤ (Real.exp 1 * (dim : ℝ) ^ 2 / Fintype.card Gen) ^
      Fintype.card Gen :=
  (opt.gram_det_le_choose hw hnorm points hcols).trans (choose_width_bound _ _)

end CubeRadius.Upper
end
