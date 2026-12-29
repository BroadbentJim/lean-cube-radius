module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Matrix

namespace CubeRadius

variable {Rows Cols Inner : Type*} [Fintype Rows] [Fintype Cols] [Fintype Inner]

section Frobenius

def fsq (mat : Matrix Rows Cols ℝ) : ℝ :=
  ∑ row, ∑ col, mat row col ^ 2

theorem fsq_nonneg (mat : Matrix Rows Cols ℝ) : 0 ≤ fsq mat :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem fsq_zero : fsq (0 : Matrix Rows Cols ℝ) = 0 := by
  simp [fsq]

@[simp] theorem fsq_transpose (mat : Matrix Rows Cols ℝ) : fsq matᵀ = fsq mat :=
  Finset.sum_comm

theorem fsq_eq_trace (mat : Matrix Rows Cols ℝ) :
    fsq mat = (mat * matᵀ).trace := by
  simp [fsq, Matrix.trace, Matrix.mul_apply, pow_two]

theorem fsq_eq_trace_transpose_mul (mat : Matrix Rows Cols ℝ) :
    fsq mat = (matᵀ * mat).trace := by
  rw [fsq_eq_trace, Matrix.trace_mul_comm]

theorem fsq_smul (scalar : ℝ) (mat : Matrix Rows Cols ℝ) :
    fsq (scalar • mat) = scalar ^ 2 * fsq mat := by
  simp only [fsq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem fsq_vecMulVec (left : Rows → ℝ) (right : Cols → ℝ) :
    fsq (vecMulVec left right) = (∑ row, left row ^ 2) * ∑ col, right col ^ 2 := by
  rw [Finset.sum_mul]
  simp only [fsq, vecMulVec_apply, mul_pow, Finset.mul_sum]

theorem trace_mul_transpose_swap (left right : Matrix Rows Cols ℝ) :
    (left * rightᵀ).trace = (right * leftᵀ).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem fsq_sub (left right : Matrix Rows Cols ℝ) :
    fsq (left - right) = fsq left + fsq right - 2 * (left * rightᵀ).trace := by
  simp only [fsq_eq_trace, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, trace_mul_transpose_swap right left]
  ring

theorem fsq_add (left right : Matrix Rows Cols ℝ) :
    fsq (left + right) = fsq left + fsq right + 2 * (left * rightᵀ).trace := by
  simp only [fsq_eq_trace, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, trace_mul_transpose_swap right left]
  ring

theorem trace_mul_transpose_sq_le (left right : Matrix Rows Cols ℝ) :
    (left * rightᵀ).trace ^ 2 ≤ fsq left * fsq right := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    fsq, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun pair : Rows × Cols => left pair.1 pair.2) (fun pair => right pair.1 pair.2)

theorem fsq_mul_le (left : Matrix Rows Inner ℝ) (right : Matrix Inner Cols ℝ) :
    fsq (left * right) ≤ fsq left * fsq right := by
  rw [← fsq_transpose right, fsq, fsq, fsq, Finset.sum_mul]
  refine Finset.sum_le_sum fun row _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun col _ =>
    Finset.sum_mul_sq_le_sq_mul_sq _ (left row) (fun mid => right mid col)

theorem fsq_submatrix_le {Subset : Type*} [Fintype Subset]
    (mat : Matrix Rows Cols ℝ) {rows : Inner → Rows} {cols : Subset → Cols}
    (hrows : Function.Injective rows) (hcols : Function.Injective cols) :
    fsq (mat.submatrix rows cols) ≤ fsq mat := by
  classical
  refine Finset.sum_le_sum_of_injOn rows hrows.injOn (Finset.subset_univ _) (fun row _ => ?_)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact Finset.sum_le_sum_of_injOn cols hcols.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)

theorem fsq_le_of_sub (orig current : Matrix Rows Cols ℝ) :
    fsq orig ≤ 3 / 2 * fsq current + 3 * fsq (current - orig) := by
  simp only [fsq, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun col _ => ?_
  linarith only [sq_nonneg (2 * orig row col - 3 * current row col)]

theorem fsq_block_lower (orig current : Matrix Rows Cols ℝ) {cols : Inner → Cols}
    (hcols : Function.Injective cols)
    (hclose : fsq (current - orig) ≤ fsq (orig.submatrix id cols) / 64) :
    fsq (orig.submatrix id cols) / 2 ≤ fsq (current.submatrix id cols) := by
  have hsub : fsq (current.submatrix id cols - orig.submatrix id cols) ≤
      fsq (current - orig) := fsq_submatrix_le (current - orig) Function.injective_id hcols
  linarith only [fsq_le_of_sub (orig.submatrix id cols) (current.submatrix id cols),
    hsub, hclose, fsq_nonneg (orig.submatrix id cols)]

theorem fsq_mul_of_mul_transpose_eq_one [DecidableEq Cols]
    (mat : Matrix Rows Cols ℝ) {iso : Matrix Cols Inner ℝ} (hiso : iso * isoᵀ = 1) :
    fsq (mat * iso) = fsq mat := by
  rw [fsq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc iso,
    hiso, Matrix.one_mul, ← fsq_eq_trace]

theorem fsq_mul_of_transpose_mul_eq_one [DecidableEq Cols]
    {iso : Matrix Rows Cols ℝ} (hiso : isoᵀ * iso = 1) (mat : Matrix Cols Inner ℝ) :
    fsq (iso * mat) = fsq mat := by
  rw [fsq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc isoᵀ, hiso, Matrix.one_mul, ← fsq_eq_trace_transpose_mul]

end Frobenius

section Shears

variable [DecidableEq Rows]

theorem shear_mul_inverse {step : Matrix Rows Rows ℝ} (hsq : step * step = 0) :
    (1 - step) * (1 + step) = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq, add_zero,
    add_sub_cancel_right]

theorem shear_inverse {step : Matrix Rows Rows ℝ} (hsq : step * step = 0) :
    (1 - step)⁻¹ = 1 + step :=
  Matrix.inv_eq_right_inv (shear_mul_inverse hsq)

omit [DecidableEq Rows] in
theorem shear_sq_zero {embed : Matrix Rows Cols ℝ} {weights : Matrix Cols Rows ℝ}
    (hzero : weights * embed = 0) : embed * weights * (embed * weights) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc weights, hzero, Matrix.zero_mul, Matrix.mul_zero]

theorem shear_basis [DecidableEq Cols]
    {base : Matrix Rows Rows ℝ} {block : Matrix Rows Inner ℝ} {coeff : Matrix Inner Rows ℝ}
    {embed : Matrix Rows Cols ℝ} {weights : Matrix Cols Rows ℝ} (correction : Matrix Inner Cols ℝ)
    (hbase : base + block * coeff = 1) (hiso : embedᵀ * embed = 1)
    (hzero : weights * embed = 0) :
    (base * (1 - embed * weights) + block * correction * embedᵀ) * (1 - embed * weights)⁻¹ =
      1 + block * (correction * (weights + embedᵀ) - coeff) := by
  have hsq := shear_sq_zero hzero
  have hrow : embedᵀ * (1 + embed * weights) = weights + embedᵀ := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hiso, Matrix.one_mul, add_comm]
  rw [shear_inverse hsq, Matrix.add_mul, Matrix.mul_assoc, shear_mul_inverse hsq,
    Matrix.mul_one, Matrix.mul_assoc _ embedᵀ, hrow, Matrix.mul_assoc,
    Matrix.mul_sub, ← hbase]
  abel

theorem update_step_sq_zero (idx : Rows) {shift : Rows → ℝ} (hzero : shift idx = 0) :
    vecMulVec shift (Pi.single idx 1) * vecMulVec shift (Pi.single idx 1) = 0 := by
  rw [vecMulVec_mul_vecMulVec, single_dotProduct, hzero, mul_zero, zero_smul, vecMulVec_zero]

theorem fsq_update_step_mul (idx : Rows) (shift : Rows → ℝ) (mat : Matrix Rows Cols ℝ) :
    fsq (vecMulVec shift (Pi.single idx 1) * mat) =
      (∑ row, shift row ^ 2) * ∑ col, mat idx col ^ 2 := by
  rw [vecMulVec_mul, single_one_vecMul, fsq_vecMulVec]
  rfl

variable [DecidableEq Cols]

theorem residual_mul_lift {frame : Matrix Cols Rows ℝ} {lift : Matrix Rows Cols ℝ}
    (hright : frame * lift = 1) : (1 - lift * frame) * lift = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hright, Matrix.mul_one, sub_self]

theorem frame_update_col {frame : Matrix Cols Rows ℝ} {lift : Matrix Rows Cols ℝ}
    (hright : frame * lift = 1) (idx : Rows) (delta : Cols → ℝ) :
    frame.updateCol idx (frame.col idx + delta) =
      frame * (1 + vecMulVec (lift *ᵥ delta) (Pi.single idx 1)) := by
  rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_mulVec, hright, one_mulVec]
  ext row col
  by_cases heq : col = idx
  · subst col
    simp [vecMulVec_apply, Matrix.col]
  · simp [updateCol_ne heq, vecMulVec_apply, Pi.single_eq_of_ne heq]

theorem frame_shear {frame : Matrix Cols Rows ℝ} {lift : Matrix Rows Cols ℝ}
    (hright : frame * lift = 1) {step : Matrix Rows Rows ℝ}
    (hsq : step * step = 0) (hres : (1 - lift * frame) * step = 0) :
    frame * (1 + step) * ((1 - step) * lift) = 1 ∧
    1 - (1 - step) * lift * (frame * (1 + step)) = (1 - step) * (1 - lift * frame) := by
  have hcancel := shear_mul_inverse hsq
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 + step), mul_eq_one_comm.mp hcancel,
      Matrix.one_mul, hright]
  · have hfix : (1 - lift * frame) * (1 + step) = 1 - lift * frame := by
      rw [Matrix.mul_add, Matrix.mul_one, hres, add_zero]
    calc
      _ = (1 - step) * ((1 - lift * frame) * (1 + step)) := by
        rw [Matrix.sub_mul 1 (lift * frame), Matrix.one_mul, Matrix.mul_sub, hcancel]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hfix]

theorem frame_update {frame : Matrix Cols Rows ℝ} {lift : Matrix Rows Cols ℝ}
    (hright : frame * lift = 1) (idx : Rows) (delta : Cols → ℝ)
    (hzero : (lift *ᵥ delta) idx = 0) :
    let step := vecMulVec (lift *ᵥ delta) (Pi.single idx 1)
    let updated := frame.updateCol idx (frame.col idx + delta)
    updated * ((1 - step) * lift) = 1 ∧
    1 - (1 - step) * lift * updated = (1 - step) * (1 - lift * frame) := by
  dsimp only
  rw [frame_update_col hright]
  apply frame_shear hright (update_step_sq_zero idx hzero)
  rw [mul_vecMulVec, mulVec_mulVec, residual_mul_lift hright, zero_mulVec, zero_vecMulVec]

end Shears

section Projections

structure IsOrthogonalProjection (proj : Matrix Rows Rows ℝ) : Prop where
  symmetric : projᵀ = proj
  idempotent : proj * proj = proj

namespace IsOrthogonalProjection

variable {proj orig : Matrix Rows Rows ℝ}

theorem fsq_eq (hproj : IsOrthogonalProjection proj) : fsq proj = proj.trace := by
  rw [fsq_eq_trace, hproj.symmetric, hproj.idempotent]

theorem column_mass (hproj : IsOrthogonalProjection proj) (idx : Rows) :
    ∑ row, proj row idx ^ 2 = proj idx idx := by
  have hgram : projᵀ * proj = proj := by rw [hproj.symmetric, hproj.idempotent]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
    congrArg (fun mat : Matrix Rows Rows ℝ => mat idx idx) hgram

theorem row_mass (hproj : IsOrthogonalProjection proj) (idx : Rows) :
    ∑ col, proj idx col ^ 2 = proj idx idx := by
  have hgram : proj * projᵀ = proj := by rw [hproj.symmetric, hproj.idempotent]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
    congrArg (fun mat : Matrix Rows Rows ℝ => mat idx idx) hgram

theorem diag_nonneg (hproj : IsOrthogonalProjection proj) (idx : Rows) :
    0 ≤ proj idx idx := by
  rw [← hproj.column_mass]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem block_mass (hproj : IsOrthogonalProjection proj) (cols : Cols → Rows) :
    fsq (proj.submatrix id cols) = ∑ col, proj (cols col) (cols col) := by
  rw [fsq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun col _ => hproj.column_mass (cols col)

theorem fsq_mul (hproj : IsOrthogonalProjection proj) (mat : Matrix Cols Rows ℝ) :
    fsq (mat * proj) = (mat * proj * matᵀ).trace := by
  rw [fsq_eq_trace, Matrix.transpose_mul, hproj.symmetric, Matrix.mul_assoc,
    ← Matrix.mul_assoc proj, hproj.idempotent, ← Matrix.mul_assoc]

variable [DecidableEq Rows]

theorem complement (hproj : IsOrthogonalProjection proj) :
    IsOrthogonalProjection (1 - proj) := by
  constructor
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hproj.symmetric]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hproj.idempotent,
      sub_self, sub_zero]

theorem diag_le_one (hproj : IsOrthogonalProjection proj) (idx : Rows) :
    proj idx idx ≤ 1 := by
  simpa using hproj.complement.diag_nonneg idx

theorem fsq_mul_complement (hproj : IsOrthogonalProjection proj) (mat : Matrix Cols Rows ℝ) :
    fsq (mat * (1 - proj)) = fsq mat - fsq (mat * proj) := by
  rw [hproj.complement.fsq_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub,
    ← fsq_eq_trace, hproj.fsq_mul]

theorem fsq_mul_complement_le (hproj : IsOrthogonalProjection proj) (mat : Matrix Cols Rows ℝ) :
    fsq (mat * (1 - proj)) ≤ fsq mat := by
  rw [hproj.fsq_mul_complement]
  exact sub_le_self _ (fsq_nonneg _)

theorem fsq_mul_le (hproj : IsOrthogonalProjection proj) (mat : Matrix Cols Rows ℝ) :
    fsq (mat * proj) ≤ fsq mat := by
  exact sub_nonneg.mp (hproj.fsq_mul_complement mat ▸ fsq_nonneg (mat * (1 - proj)))

theorem fsq_sub_eq (hproj : IsOrthogonalProjection proj) (horig : IsOrthogonalProjection orig)
    (hequal : proj.trace = orig.trace) :
    fsq (proj - orig) = 2 * fsq (orig * (1 - proj)) := by
  rw [fsq_sub, hproj.fsq_mul_complement, hproj.fsq_mul, horig.symmetric,
    Matrix.trace_mul_cycle orig proj orig, horig.idempotent, Matrix.trace_mul_comm orig proj,
    hproj.fsq_eq, horig.fsq_eq, hequal]
  ring

theorem fsq_sub_le (hproj : IsOrthogonalProjection proj) (horig : IsOrthogonalProjection orig)
    (hequal : proj.trace = orig.trace) {res : Matrix Rows Rows ℝ}
    (hkill : (1 - res) * (1 - proj) = 0) :
    fsq (proj - orig) ≤ 2 * fsq (res - (1 - orig)) := by
  have hid : (res - (1 - orig)) * (1 - proj) = orig * (1 - proj) := by
    rw [show res - (1 - orig) = orig - (1 - res) by abel, Matrix.sub_mul, hkill, sub_zero]
  rw [hproj.fsq_sub_eq horig hequal, ← hid]
  exact mul_le_mul_of_nonneg_left (hproj.fsq_mul_complement_le _) (by norm_num)

end IsOrthogonalProjection

end Projections

section Frames

variable [DecidableEq Rows]

theorem gram_posDef_of_rightInverse {frame : Matrix Rows Cols ℝ} {lift : Matrix Cols Rows ℝ}
    (hright : frame * lift = 1) : (frame * frameᵀ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply Matrix.PosDef.mul_conjTranspose_self
  have hleft : Function.LeftInverse lift.vecMul frame.vecMul := by
    intro vec
    change vec ᵥ* frame ᵥ* lift = vec
    rw [Matrix.vecMul_vecMul, hright, Matrix.vecMul_one]
  exact hleft.injective

theorem posDef_mul_inv {mat : Matrix Rows Rows ℝ} (hpos : mat.PosDef) : mat * mat⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)

theorem posDef_inv_mul {mat : Matrix Rows Rows ℝ} (hpos : mat.PosDef) : mat⁻¹ * mat = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)

def dualFrame (frame : Matrix Rows Cols ℝ) : Matrix Cols Rows ℝ :=
  frameᵀ * (frame * frameᵀ)⁻¹

def rowProjection (frame : Matrix Rows Cols ℝ) : Matrix Cols Cols ℝ :=
  dualFrame frame * frame

variable {frame : Matrix Rows Cols ℝ} {lift : Matrix Cols Rows ℝ}

theorem mul_dualFrame (hright : frame * lift = 1) : frame * dualFrame frame = 1 := by
  rw [dualFrame, ← Matrix.mul_assoc, posDef_mul_inv (gram_posDef_of_rightInverse hright)]

theorem dualFrame_gram (hright : frame * lift = 1) :
    (dualFrame frame)ᵀ * dualFrame frame = (frame * frameᵀ)⁻¹ := by
  have hsym := (gram_posDef_of_rightInverse hright).inv.isHermitian.eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
  rw [show (dualFrame frame)ᵀ = (frame * frameᵀ)⁻¹ * frame by
        rw [dualFrame, Matrix.transpose_mul, hsym, Matrix.transpose_transpose],
    Matrix.mul_assoc, mul_dualFrame hright, Matrix.mul_one]

theorem rowProjection_orthogonal (hright : frame * lift = 1) :
    IsOrthogonalProjection (rowProjection frame) := by
  constructor
  · have hsym := (gram_posDef_of_rightInverse hright).inv.isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
    rw [rowProjection, dualFrame, Matrix.transpose_mul, Matrix.transpose_mul, hsym,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [rowProjection, Matrix.mul_assoc, ← Matrix.mul_assoc frame, mul_dualFrame hright,
      Matrix.one_mul]

theorem rowProjection_trace (hright : frame * lift = 1) :
    (rowProjection frame).trace = Fintype.card Rows := by
  rw [rowProjection, Matrix.trace_mul_comm, mul_dualFrame hright, Matrix.trace_one]

theorem rowProjection_diag (frame : Matrix Rows Cols ℝ) (idx : Cols) :
    rowProjection frame idx idx =
      frame.col idx ⬝ᵥ ((frame * frameᵀ)⁻¹ *ᵥ frame.col idx) := by
  rw [rowProjection, dualFrame, Matrix.mul_mul_apply]
  rfl

theorem rowProjection_diag_weighted {idx : Cols} {weight : ℝ} (hweight : 0 ≤ weight)
    {vec : Rows → ℝ} (hcol : frame.col idx = √weight • vec) :
    rowProjection frame idx idx =
      weight * (vec ⬝ᵥ ((frame * frameᵀ)⁻¹ *ᵥ vec)) := by
  rw [rowProjection_diag, hcol, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hweight]

theorem rowProjection_weighted_le_one (hright : frame * lift = 1)
    {idx : Cols} {weight : ℝ} (hweight : 0 ≤ weight)
    {vec : Rows → ℝ} (hcol : frame.col idx = √weight • vec) :
    weight * (vec ⬝ᵥ ((frame * frameᵀ)⁻¹ *ᵥ vec)) ≤ 1 := by
  classical
  rw [← rowProjection_diag_weighted hweight hcol]
  exact (rowProjection_orthogonal hright).diag_le_one idx

variable [DecidableEq Cols]

theorem frame_mul_complement (hright : frame * lift = 1) :
    frame * (1 - rowProjection frame) = 0 := by
  rw [rowProjection, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_dualFrame hright,
    Matrix.one_mul, sub_self]

theorem rowProjection_fsq_sub {initial : Matrix Rows Cols ℝ} {startLift : Matrix Cols Rows ℝ}
    (hstart : initial * startLift = 1) (hright : frame * lift = 1) :
    fsq (rowProjection frame - rowProjection initial) =
      2 * fsq (rowProjection initial * (1 - rowProjection frame)) ∧
    fsq (rowProjection frame - rowProjection initial) ≤
      2 * fsq ((1 - lift * frame) - (1 - rowProjection initial)) := by
  have hequal := (rowProjection_trace hright).trans (rowProjection_trace hstart).symm
  have hproj := rowProjection_orthogonal hright
  have horig := rowProjection_orthogonal hstart
  refine ⟨hproj.fsq_sub_eq horig hequal, hproj.fsq_sub_le horig hequal ?_⟩
  rw [sub_sub_cancel, Matrix.mul_assoc, frame_mul_complement hright, Matrix.mul_zero]

theorem rowProjection_fsq_sub_le {initial : Matrix Rows Cols ℝ} {startLift : Matrix Cols Rows ℝ}
    (hstart : initial * startLift = 1) (hright : frame * lift = 1)
    {limit mass : ℝ} (hlarge : limit ≤ mass)
    (hres : fsq ((1 - lift * frame) - (1 - rowProjection initial)) ≤
      3 / 1023 * (limit + mass)) :
    fsq (rowProjection frame - rowProjection initial) ≤ mass / 64 := by
  linarith only [(rowProjection_fsq_sub hstart hright).2, hlarge, hres,
    fsq_nonneg (rowProjection frame - rowProjection initial)]

theorem rowProjection_block_lower {initial : Matrix Rows Cols ℝ} {startLift : Matrix Cols Rows ℝ}
    (hstart : initial * startLift = 1) (hright : frame * lift = 1)
    {cols : Inner → Cols} (hcols : Function.Injective cols)
    {limit mass : ℝ} (hlarge : limit ≤ mass)
    (hmass : ∑ col, rowProjection initial (cols col) (cols col) = mass)
    (hres : fsq ((1 - lift * frame) - (1 - rowProjection initial)) ≤
      3 / 1023 * (limit + mass)) :
    mass / 2 ≤ ∑ col, rowProjection frame (cols col) (cols col) := by
  have horig := ((rowProjection_orthogonal hstart).block_mass cols).trans hmass
  rw [← (rowProjection_orthogonal hright).block_mass, ← horig]
  apply fsq_block_lower _ _ hcols
  rw [horig]
  exact rowProjection_fsq_sub_le hstart hright hlarge hres

end Frames

section Ridge

variable [DecidableEq Rows]

omit [Fintype Rows] in
theorem ridge_posDef (design : Matrix Rows Cols ℝ) {reg : ℝ} (hreg : 0 < reg) :
    (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ)).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose design)
    (Matrix.PosDef.one.smul hreg)

def ridgeSolution (design : Matrix Rows Cols ℝ) (reg : ℝ) : Matrix Cols Rows ℝ :=
  designᵀ * (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ))⁻¹

section Rectangular

variable [DecidableEq Cols]

theorem ridge_normal (design : Matrix Rows Cols ℝ) {reg : ℝ} (hreg : 0 < reg) :
    (1 - ridgeSolution design reg * design) * designᵀ = reg • ridgeSolution design reg := by
  have heq : ridgeSolution design reg * (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ)) =
      designᵀ := by
    rw [ridgeSolution, Matrix.mul_assoc, posDef_inv_mul (ridge_posDef design hreg), Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at heq
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_iff_eq_add, add_comm]
  exact heq.symm

theorem ridge_solution_cost (design : Matrix Rows Cols ℝ) {reg : ℝ} (hreg : 0 < reg) :
    fsq (1 - ridgeSolution design reg * design) + reg * fsq (ridgeSolution design reg) =
      (1 - ridgeSolution design reg * design).trace := by
  rw [fsq_eq_trace, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ridge_normal design hreg,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← fsq_eq_trace,
    sub_add_cancel]

theorem ridge_cost_expand (design : Matrix Rows Cols ℝ) {reg : ℝ} (hreg : 0 < reg)
    (err : Matrix Cols Rows ℝ) :
    fsq (1 - (ridgeSolution design reg + err) * design) +
        reg * fsq (ridgeSolution design reg + err) =
      (1 - ridgeSolution design reg * design).trace + fsq (err * design) + reg * fsq err := by
  rw [Matrix.add_mul, ← sub_sub, fsq_sub, fsq_add, Matrix.transpose_mul, ← Matrix.mul_assoc,
    ridge_normal design hreg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← ridge_solution_cost design hreg]
  ring

theorem ridge_complete_square (design : Matrix Rows Cols ℝ) {reg : ℝ} (hreg : 0 < reg)
    (trial : Matrix Cols Rows ℝ) :
    fsq (1 - trial * design) + reg * fsq trial =
      (1 - ridgeSolution design reg * design).trace +
        fsq ((trial - ridgeSolution design reg) * design) +
        reg * fsq (trial - ridgeSolution design reg) := by
  simpa only [add_sub_cancel] using
    ridge_cost_expand design hreg (trial - ridgeSolution design reg)

end Rectangular

variable (design : Matrix Rows Rows ℝ) {reg : ℝ}

theorem ridge_residual (hreg : 0 < reg) :
    1 - design * ridgeSolution design reg =
      reg • (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ))⁻¹ := by
  have heq := posDef_mul_inv (ridge_posDef design hreg)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at heq
  rw [ridgeSolution, ← Matrix.mul_assoc, sub_eq_iff_eq_add, add_comm]
  exact heq.symm

theorem ridge_trace_eq (hreg : 0 < reg) :
    (reg • (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ))⁻¹).trace =
      fsq (1 - ridgeSolution design reg * design) + reg * fsq (ridgeSolution design reg) := by
  rw [ridge_solution_cost design hreg, ← ridge_residual design hreg, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_mul_comm]

theorem ridge_trace_le (hreg : 0 < reg) (trial : Matrix Rows Rows ℝ) :
    (reg • (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ))⁻¹).trace ≤
      fsq (1 - trial * design) + reg * fsq trial := by
  rw [ridge_trace_eq design hreg, ridge_solution_cost design hreg,
    ridge_complete_square design hreg trial]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (fsq_nonneg _))
    (mul_nonneg hreg.le (fsq_nonneg _))

theorem ridge_trace_isLeast (hreg : 0 < reg) :
    IsLeast (Set.range fun trial : Matrix Rows Rows ℝ =>
      fsq (1 - trial * design) + reg * fsq trial)
      (reg • (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ))⁻¹).trace := by
  refine ⟨⟨ridgeSolution design reg, (ridge_trace_eq design hreg).symm⟩, ?_⟩
  rintro _ ⟨trial, rfl⟩
  exact ridge_trace_le design hreg trial

theorem ridge_trace_le_fifteen (hreg : 0 < reg) {trial : Matrix Rows Rows ℝ}
    {radius budget : ℝ} (herror : fsq (1 - trial * design) ≤ 9 * radius)
    (hnorm : fsq trial ≤ 6 * budget) (hbudget : reg * budget ≤ radius) :
    (reg • (design * designᵀ + reg • (1 : Matrix Rows Rows ℝ))⁻¹).trace ≤ 15 * radius := by
  refine (ridge_trace_le design hreg trial).trans ?_
  linarith only [herror, mul_le_mul_of_nonneg_left hnorm hreg.le, hbudget]

end Ridge

end CubeRadius
end
