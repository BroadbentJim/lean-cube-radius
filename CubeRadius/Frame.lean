module

public import CubeRadius.MatrixBasics
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Matrix

namespace CubeRadius

variable {Axis Gen : Type*} [Fintype Axis] [Fintype Gen]

section Inverse

variable [DecidableEq Axis]

theorem posDef_inv_antitone {small large : Matrix Axis Axis ℝ}
    (hsmall : small.PosDef) (hlarge : large.PosDef) (horder : (large - small).PosSemidef) :
    (small⁻¹ - large⁻¹).PosSemidef := by
  have hfirst := horder.conjTranspose_mul_mul_same large⁻¹
  have hsecond := hsmall.posSemidef.conjTranspose_mul_mul_same (small⁻¹ - large⁻¹)
  rw [hlarge.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
    posDef_inv_mul hlarge, Matrix.one_mul] at hfirst
  rw [Matrix.conjTranspose_sub, hsmall.inv.isHermitian.eq, hlarge.inv.isHermitian.eq,
    Matrix.sub_mul, posDef_inv_mul hsmall, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_assoc large⁻¹ small small⁻¹, posDef_mul_inv hsmall,
    Matrix.mul_one] at hsecond
  have hsum := hfirst.add hsecond
  rw [add_sub_cancel] at hsum
  exact hsum

theorem gram_inv_le_of_posSemidef_add {design : Matrix Axis Axis ℝ}
    (hunit : IsUnit design) {extra : Matrix Axis Axis ℝ} (hextra : extra.PosSemidef) :
    ((design * designᵀ)⁻¹ - (design * designᵀ + extra)⁻¹).PosSemidef := by
  have hgram := gram_posDef_of_rightInverse
    (Matrix.mul_nonsing_inv design ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
  exact posDef_inv_antitone hgram (hgram.add_posSemidef hextra) (by
    rw [add_sub_cancel_left]
    exact hextra)

theorem trace_gram_inv_le_fsq {design : Matrix Axis Axis ℝ}
    (hunit : IsUnit design) {extra : Matrix Axis Axis ℝ} (hextra : extra.PosSemidef) :
    (design * designᵀ + extra)⁻¹.trace ≤ fsq design⁻¹ := by
  have htrace := (gram_inv_le_of_posSemidef_add hunit hextra).trace_nonneg
  rw [Matrix.trace_sub, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← fsq_eq_trace_transpose_mul] at htrace
  exact sub_nonneg.mp htrace

end Inverse

theorem fsq_mulVec_le (mat : Matrix Axis Gen ℝ) (vec : Gen → ℝ) :
    (∑ row, (mat *ᵥ vec) row ^ 2) ≤ fsq mat * ∑ gen, vec gen ^ 2 := by
  rw [fsq, Finset.sum_mul]
  exact Finset.sum_le_sum fun row _ => Finset.sum_mul_sq_le_sq_mul_sq _ (mat row) vec

theorem twice_gram_le_of_fsq [DecidableEq Axis] (mat : Matrix Axis Gen ℝ) {reg : ℝ}
    (hsmall : 2 * fsq mat ≤ reg) :
    (reg • (1 : Matrix Axis Axis ℝ) - (mat * matᵀ + mat * matᵀ)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  intro vec
  have hgram : vec ⬝ᵥ ((mat * matᵀ) *ᵥ vec) = ∑ gen, (matᵀ *ᵥ vec) gen ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, pow_two]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add, hgram]
  have hbound := fsq_mulVec_le matᵀ vec
  rw [fsq_transpose] at hbound
  have hvec : vec ⬝ᵥ vec = ∑ idx, vec idx ^ 2 := by simp only [dotProduct, pow_two]
  rw [hvec]
  linarith only [hbound, mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ ∑ idx, vec idx ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)]

omit [Fintype Axis] in
theorem gram_sum_le_twice (left right : Matrix Axis Gen ℝ) :
    (left * leftᵀ + left * leftᵀ + (right * rightᵀ + right * rightᵀ) -
      (left + right) * (left + right)ᵀ).PosSemidef := by
  have hgram := posSemidef_self_mul_conjTranspose (left - right)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
  convert hgram using 1
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  abel

theorem posDef_twice_inv [DecidableEq Axis] {mat : Matrix Axis Axis ℝ} (hpos : mat.PosDef) :
    (mat + mat)⁻¹ = (1 / 2 : ℝ) • mat⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.add_mul, posDef_mul_inv hpos, ← two_smul ℝ, smul_smul]
  norm_num

namespace Frame

section Weights

def cost (coeff : Matrix Gen Axis ℝ) (idx : Axis) : ℝ := ∑ gen, |coeff gen idx|

def prob (coeff : Matrix Gen Axis ℝ) (idx : Axis) (gen : Gen) : ℝ :=
  |coeff gen idx| / cost coeff idx

def sign (coeff : Matrix Gen Axis ℝ) (idx : Axis) (gen : Gen) : ℝ :=
  if 0 ≤ coeff gen idx then 1 else -1

def sampleWeight (coeff : Matrix Gen Axis ℝ) (gen : Gen) : ℝ :=
  ∑ idx, cost coeff idx ^ 2 * prob coeff idx gen

def weights (coeff : Matrix Gen Axis ℝ) (limit factor budget : ℝ) (gen : Gen) : ℝ :=
  limit * sampleWeight coeff gen / (factor * budget ^ 2)

variable (coeff : Matrix Gen Axis ℝ)

omit [Fintype Axis] in
theorem cost_nonneg (idx : Axis) : 0 ≤ cost coeff idx :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype Axis] in
theorem prob_nonneg (idx : Axis) (gen : Gen) : 0 ≤ prob coeff idx gen :=
  div_nonneg (abs_nonneg _) (cost_nonneg coeff idx)

omit [Fintype Axis] [Fintype Gen] in
theorem sign_abs (idx : Axis) (gen : Gen) : |sign coeff idx gen| = 1 := by
  unfold sign
  split <;> simp

theorem sampleWeight_nonneg (gen : Gen) : 0 ≤ sampleWeight coeff gen :=
  Finset.sum_nonneg fun idx _ => mul_nonneg (sq_nonneg _) (prob_nonneg coeff idx gen)

theorem weights_nonneg {limit factor budget : ℝ} (hlimit : 0 ≤ limit) (hfactor : 0 ≤ factor)
    (gen : Gen) : 0 ≤ weights coeff limit factor budget gen :=
  div_nonneg (mul_nonneg hlimit (sampleWeight_nonneg coeff gen))
    (mul_nonneg hfactor (sq_nonneg _))

variable [DecidableEq Axis] {coeff} {generators : Matrix Axis Gen ℝ}

theorem cost_pos (hunit : IsUnit (generators * coeff)) (idx : Axis) : 0 < cost coeff idx := by
  by_contra! hle
  have hz : ∀ gen, coeff gen idx = 0 := by
    intro gen
    have hsingle : |coeff gen idx| ≤ cost coeff idx :=
      Finset.single_le_sum (f := fun gen => |coeff gen idx|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ gen)
    exact abs_nonpos_iff.mp (hsingle.trans hle)
  have hid := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  rw [← Matrix.mul_assoc] at hid
  have hdiag := congrArg (fun mat : Matrix Axis Axis ℝ => mat idx idx) hid
  simp [Matrix.mul_apply, hz] at hdiag

theorem prob_sum (hunit : IsUnit (generators * coeff)) (idx : Axis) :
    ∑ gen, prob coeff idx gen = 1 := by
  simp only [prob, ← Finset.sum_div]
  exact div_self (cost_pos hunit idx).ne'

theorem column_eq (hunit : IsUnit (generators * coeff)) (idx : Axis) :
    coeff.col idx = fun gen => cost coeff idx * prob coeff idx gen * sign coeff idx gen := by
  funext gen
  rw [prob, mul_div_cancel₀ _ (cost_pos hunit idx).ne']
  change coeff gen idx = _
  unfold sign
  split
  · rename_i hpos
    rw [abs_of_nonneg hpos, mul_one]
  · rename_i hneg
    rw [abs_of_neg (lt_of_not_ge hneg), mul_neg_one, neg_neg]

theorem sampleWeight_sum (hunit : IsUnit (generators * coeff)) :
    ∑ gen, sampleWeight coeff gen = ∑ idx, cost coeff idx ^ 2 := by
  unfold sampleWeight
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, prob_sum hunit, mul_one]

variable [DecidableEq Gen]

theorem trace_weights_le (hunit : IsUnit (generators * coeff)) {limit factor budget : ℝ}
    (hcost : (∑ idx, (∑ gen, |coeff gen idx|) ^ 2) ≤ budget)
    (hlimit : 0 ≤ limit) (hfactor : 0 < factor) (hbudget : 0 < budget) :
    (diagonal (weights coeff limit factor budget)).trace ≤ limit / (factor * budget) := by
  rw [Matrix.trace_diagonal]
  simp only [weights, ← Finset.sum_div, ← Finset.mul_sum, sampleWeight_sum hunit]
  calc
    _ ≤ limit * budget / (factor * budget ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hlimit) (by positivity)
    _ = _ := by field_simp

end Weights

section Enlarged

abbrev Index (Axis Gen : Type*) := Axis ⊕ (Axis ⊕ Gen)

variable [DecidableEq Axis] [DecidableEq Gen]

def weighted (generators : Matrix Axis Gen ℝ) (weight : Gen → ℝ) : Matrix Axis Gen ℝ :=
  generators * diagonal (fun gen => √(weight gen))

def enlarged (design : Matrix Axis Axis ℝ) (generators : Matrix Axis Gen ℝ)
    (reg : ℝ) (weight : Gen → ℝ) : Matrix Axis (Index Axis Gen) ℝ :=
  fromCols design (fromCols (√reg • (1 : Matrix Axis Axis ℝ)) (weighted generators weight))

def inverseGram (design : Matrix Axis Axis ℝ) (generators : Matrix Axis Gen ℝ)
    (reg : ℝ) (weight : Gen → ℝ) : Matrix Axis Axis ℝ :=
  let frame := enlarged design generators reg weight
  (frame * frameᵀ)⁻¹

def mass (design : Matrix Axis Axis ℝ) (generators : Matrix Axis Gen ℝ)
    (reg : ℝ) (weight : Gen → ℝ) : ℝ :=
  (inverseGram design generators reg weight * generators * diagonal weight * generatorsᵀ).trace

variable (design : Matrix Axis Axis ℝ) (generators : Matrix Axis Gen ℝ)
    {reg : ℝ} (weight : Gen → ℝ)

omit [Fintype Axis] [DecidableEq Axis] in
theorem weighted_gram (hweight : ∀ gen, 0 ≤ weight gen) :
    weighted generators weight * (weighted generators weight)ᵀ =
      generators * diagonal weight * generatorsᵀ := by
  rw [weighted, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc generators, Matrix.diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (hweight _)]

theorem enlarged_gram (hreg : 0 ≤ reg) :
    enlarged design generators reg weight * (enlarged design generators reg weight)ᵀ =
      design * designᵀ + (reg • (1 : Matrix Axis Axis ℝ) +
        weighted generators weight * (weighted generators weight)ᵀ) := by
  rw [enlarged, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hreg]

omit [Fintype Axis] in
theorem extra_psd (hreg : 0 ≤ reg) :
    (reg • (1 : Matrix Axis Axis ℝ) +
      weighted generators weight * (weighted generators weight)ᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.one.smul hreg).add (posSemidef_self_mul_conjTranspose _)

theorem enlarged_posDef (hreg : 0 < reg) :
    (enlarged design generators reg weight * (enlarged design generators reg weight)ᵀ).PosDef := by
  rw [enlarged_gram design generators weight hreg.le, ← add_assoc,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (weighted generators weight)]
  exact (ridge_posDef design hreg).add_posSemidef (posSemidef_self_mul_conjTranspose _)

theorem enlarged_dual (hreg : 0 < reg) :
    enlarged design generators reg weight * dualFrame (enlarged design generators reg weight) = 1 := by
  rw [dualFrame, ← Matrix.mul_assoc, posDef_mul_inv (enlarged_posDef design generators weight hreg)]

theorem inverseGram_le (hreg : 0 ≤ reg) (hunit : IsUnit design) :
    ((design * designᵀ)⁻¹ - inverseGram design generators reg weight).PosSemidef := by
  unfold inverseGram
  dsimp only
  rw [enlarged_gram design generators weight hreg]
  exact gram_inv_le_of_posSemidef_add hunit (extra_psd generators weight hreg)

theorem trace_inverseGram_le (hreg : 0 ≤ reg) (hunit : IsUnit design)
    {budget : ℝ} (hnorm : fsq design⁻¹ ≤ budget) :
    (inverseGram design generators reg weight).trace ≤ budget := by
  unfold inverseGram
  dsimp only
  rw [enlarged_gram design generators weight hreg]
  exact (trace_gram_inv_le_fsq hunit (extra_psd generators weight hreg)).trans hnorm

theorem dualFrame_fsq_le (hreg : 0 < reg) (hunit : IsUnit design)
    {budget : ℝ} (hnorm : fsq design⁻¹ ≤ budget) :
    fsq (dualFrame (enlarged design generators reg weight)) ≤ budget := by
  rw [fsq_eq_trace_transpose_mul, dualFrame_gram (enlarged_dual design generators weight hreg)]
  exact trace_inverseGram_le design generators weight hreg.le hunit hnorm

theorem mass_eq_sum (reg : ℝ) :
    mass design generators reg weight =
      ∑ gen, weight gen * (generators.col gen ⬝ᵥ
        (inverseGram design generators reg weight *ᵥ generators.col gen)) := by
  rw [mass, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_congr rfl fun gen _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm, Matrix.mul_mul_apply]
  rfl

theorem mass_eq_lift {Width : Type*} [Fintype Width] {lift : Matrix Width Axis ℝ}
    (hlift : liftᵀ * lift = inverseGram design generators reg weight) :
    mass design generators reg weight =
      ∑ gen, weight gen * ∑ row, (lift * generators) row gen ^ 2 := by
  rw [mass_eq_sum, ← hlift]
  refine Finset.sum_congr rfl fun gen _ => congrArg (weight gen * ·) ?_
  symm
  calc
    _ = ((lift * generators)ᵀ * (lift * generators)) gen gen := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    _ = _ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc generatorsᵀ,
        Matrix.mul_mul_apply]
      rfl

theorem mass_nonneg (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen) :
    0 ≤ mass design generators reg weight := by
  rw [mass_eq_lift design generators weight
    (dualFrame_gram (enlarged_dual design generators weight hreg))]
  exact Finset.sum_nonneg fun gen _ =>
    mul_nonneg (hweight gen) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sampleWeight_energy {Width : Type*} [Fintype Width] {lift : Matrix Width Axis ℝ}
    (coeff : Matrix Gen Axis ℝ) {limit factor budget : ℝ}
    (hlimit : 0 < limit) (hfactor : 0 < factor) (hbudget : 0 < budget)
    (hlift : liftᵀ * lift =
      inverseGram design generators reg (weights coeff limit factor budget)) :
    (∑ gen, sampleWeight coeff gen * ∑ row, (lift * generators) row gen ^ 2) =
      factor * budget ^ 2 * mass design generators reg (weights coeff limit factor budget) /
        limit := by
  rw [mass_eq_lift design generators _ hlift]
  simp only [weights, div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp

theorem sampling_energy (coeff : Matrix Gen Axis ℝ) {limit factor budget : ℝ}
    (hreg : 0 < reg) (hlimit : 0 < limit) (hfactor : 0 < factor) (hbudget : 0 < budget) :
    let diagonalWeights := weights coeff limit factor budget
    let lift := dualFrame (enlarged design generators reg diagonalWeights)
    (∑ idx, cost coeff idx ^ 2 *
      ∑ gen, prob coeff idx gen * ∑ row, (lift * generators) row gen ^ 2) =
        factor * budget ^ 2 * mass design generators reg diagonalWeights / limit := by
  dsimp only
  rw [← sampleWeight_energy design generators coeff hlimit hfactor hbudget
    (dualFrame_gram (enlarged_dual design generators _ hreg))]
  simp only [sampleWeight, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def last (gen : Gen) : Index Axis Gen := Sum.inr (Sum.inr gen)

omit [Fintype Axis] [Fintype Gen] [DecidableEq Axis] [DecidableEq Gen] in
theorem last_injective : Function.Injective (last (Axis := Axis) (Gen := Gen)) :=
  fun _ _ heq => Sum.inr.inj (Sum.inr.inj heq)

omit [Fintype Axis] in
theorem enlarged_last_col (reg : ℝ) (gen : Gen) :
    (enlarged design generators reg weight).col (last gen) =
      √(weight gen) • generators.col gen := by
  funext row
  simp only [Matrix.col, Matrix.transpose_apply, enlarged, last, Matrix.fromCols_apply_inr, weighted,
    Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem projection_last_diag (reg : ℝ) (hweight : ∀ gen, 0 ≤ weight gen) (gen : Gen) :
    rowProjection (enlarged design generators reg weight) (last gen) (last gen) =
      weight gen * (generators.col gen ⬝ᵥ
        (inverseGram design generators reg weight *ᵥ generators.col gen)) :=
  rowProjection_diag_weighted (hweight gen) (enlarged_last_col design generators weight reg gen)

theorem projection_last_mass (reg : ℝ) (hweight : ∀ gen, 0 ≤ weight gen) :
    ∑ gen, rowProjection (enlarged design generators reg weight) (last gen) (last gen) =
      mass design generators reg weight := by
  rw [mass_eq_sum]
  exact Finset.sum_congr rfl fun gen _ =>
    projection_last_diag design generators weight reg hweight gen

theorem projection_middle_diag (hreg : 0 ≤ reg) (idx : Axis) :
    rowProjection (enlarged design generators reg weight) (Sum.inr (Sum.inl idx))
        (Sum.inr (Sum.inl idx)) = reg * inverseGram design generators reg weight idx idx := by
  have hcol : (enlarged design generators reg weight).col (Sum.inr (Sum.inl idx)) =
      √reg • Pi.single idx (1 : ℝ) := by
    funext row
    simp [Matrix.col, enlarged, Matrix.one_apply, Pi.single_apply]
  rw [rowProjection_diag_weighted hreg hcol, single_one_dotProduct, Matrix.mulVec_single_one]
  rfl

theorem projection_mass_split (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen) :
    (∑ idx, rowProjection (enlarged design generators reg weight) (Sum.inl idx) (Sum.inl idx)) +
      (reg * (inverseGram design generators reg weight).trace + mass design generators reg weight) =
        Fintype.card Axis := by
  have htrace := rowProjection_trace (enlarged_dual design generators weight hreg)
  rw [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_sum_type] at htrace
  simp only [Matrix.diag_apply, projection_middle_diag design generators weight hreg.le,
    ← Finset.mul_sum] at htrace
  rw [← projection_last_mass design generators weight reg hweight]
  exact htrace

theorem mass_le_card (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen) :
    mass design generators reg weight ≤ Fintype.card Axis := by
  have hfirst : 0 ≤ ∑ idx, rowProjection (enlarged design generators reg weight)
      (Sum.inl idx) (Sum.inl idx) :=
    Finset.sum_nonneg fun _ _ =>
      (rowProjection_orthogonal (enlarged_dual design generators weight hreg)).diag_nonneg _
  have hmiddle : 0 ≤ reg * (inverseGram design generators reg weight).trace :=
    mul_nonneg hreg.le (enlarged_posDef design generators weight hreg).inv.posSemidef.trace_nonneg
  linarith only [projection_mass_split design generators weight hreg hweight, hfirst, hmiddle]

theorem residual_row_mass (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen) :
    (∑ idx : Axis, ∑ col,
      (1 - rowProjection (enlarged design generators reg weight)) (Sum.inl idx) col ^ 2) =
      reg * (inverseGram design generators reg weight).trace + mass design generators reg weight := by
  have hproj := rowProjection_orthogonal (enlarged_dual design generators weight hreg)
  simp only [hproj.complement.row_mass]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith only [projection_mass_split design generators weight hreg hweight]

theorem residual_row_mass_le (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen)
    (hunit : IsUnit design) {budget limit : ℝ} (hnorm : fsq design⁻¹ ≤ budget)
    (hscale : reg * budget ≤ limit) :
    (∑ idx : Axis, ∑ col,
      (1 - rowProjection (enlarged design generators reg weight)) (Sum.inl idx) col ^ 2) ≤
      limit + mass design generators reg weight := by
  rw [residual_row_mass design generators weight hreg hweight]
  exact add_le_add_left
    ((mul_le_mul_of_nonneg_left
      (trace_inverseGram_le design generators weight hreg.le hunit hnorm) hreg.le).trans hscale) _

theorem mass_lower_of_residual (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen)
    {rounded : Matrix Axis Axis ℝ} {lift : Matrix (Index Axis Gen) Axis ℝ}
    (hright : enlarged rounded generators reg weight * lift = 1)
    {limit : ℝ} (hlarge : limit ≤ mass design generators reg weight)
    (hres : fsq ((1 - lift * enlarged rounded generators reg weight) -
      (1 - rowProjection (enlarged design generators reg weight))) ≤
      3 / 1023 * (limit + mass design generators reg weight)) :
    mass design generators reg weight / 2 ≤ mass rounded generators reg weight := by
  rw [← projection_last_mass rounded generators weight reg hweight]
  exact rowProjection_block_lower (enlarged_dual design generators weight hreg) hright
    last_injective hlarge (projection_last_mass design generators weight reg hweight) hres

theorem first_residual (reg : ℝ) (lift : Matrix (Index Axis Gen) Axis ℝ) :
    (1 - lift * enlarged design generators reg weight).submatrix Sum.inl Sum.inl =
      1 - lift.toRows₁ * design := by
  change (1 : Matrix (Index Axis Gen) (Index Axis Gen) ℝ).submatrix Sum.inl Sum.inl -
    lift.toRows₁ * design = _
  rw [Matrix.submatrix_one _ Sum.inl_injective]

theorem first_residual_le (hreg : 0 < reg) (hweight : ∀ gen, 0 ≤ weight gen)
    (hunit : IsUnit design) {budget limit radius : ℝ}
    (hnorm : fsq design⁻¹ ≤ budget) (hscale : reg * budget ≤ limit)
    (hradius : limit + mass design generators reg weight ≤ radius)
    (rounded : Matrix Axis Axis ℝ) (lift : Matrix (Index Axis Gen) Axis ℝ)
    (hres : fsq ((1 - lift * enlarged rounded generators reg weight) -
      (1 - rowProjection (enlarged design generators reg weight))) ≤
      3 / 1023 * (limit + mass design generators reg weight)) :
    fsq (1 - lift.toRows₁ * rounded) ≤ 4 * radius := by
  let before := 1 - rowProjection (enlarged design generators reg weight)
  let after := 1 - lift * enlarged rounded generators reg weight
  let first : Axis → Index Axis Gen := Sum.inl
  have hinj : Function.Injective first := Sum.inl_injective
  have hinit : fsq (before.submatrix first first) ≤ radius := by
    have hfirst := fsq_submatrix_le (before.submatrix first id) Function.injective_id hinj
    exact hfirst.trans ((residual_row_mass_le design generators weight hreg hweight
      hunit hnorm hscale).trans hradius)
  have hdiff : fsq (before.submatrix first first - after.submatrix first first) ≤
      3 / 1023 * (limit + mass design generators reg weight) := by
    have hswap : fsq (before - after) = fsq (after - before) := by
      rw [fsq_sub before after, fsq_sub after before, trace_mul_transpose_swap before after, add_comm]
    exact (fsq_submatrix_le (before - after) hinj hinj).trans (hswap.le.trans hres)
  rw [← first_residual rounded generators weight reg lift]
  refine (fsq_le_of_sub (after.submatrix first first) (before.submatrix first first)).trans ?_
  linarith only [hinit, hdiff, hradius, fsq_nonneg (before.submatrix first first)]

omit [DecidableEq Axis] [DecidableEq Gen] in
theorem first_lift_le (lift : Matrix (Index Axis Gen) Axis ℝ) :
    fsq lift.toRows₁ ≤ fsq lift :=
  fsq_submatrix_le lift Sum.inl_injective Function.injective_id

omit [Fintype Gen] [DecidableEq Gen] in
theorem ridge_trace_of_perturbation (hreg : 0 < reg) {budget limit radius : ℝ}
    (trial grid : Matrix Axis Axis ℝ) (htrial : fsq trial ≤ 6 * budget)
    (hres : fsq (1 - trial * design) ≤ 4 * radius)
    (hnear : 6 * budget * fsq (grid - design) ≤ radius)
    (hscale : reg * budget ≤ limit) (hlimit : limit ≤ radius) :
    (reg • (grid * gridᵀ + reg • (1 : Matrix Axis Axis ℝ))⁻¹).trace ≤ 15 * radius := by
  apply ridge_trace_le_fifteen grid hreg _ htrial (hscale.trans hlimit)
  refine (fsq_le_of_sub _ (1 - trial * design)).trans ?_
  rw [show 1 - trial * design - (1 - trial * grid) = trial * (grid - design) by
    rw [Matrix.mul_sub]; abel]
  have hdiff := (fsq_mul_le trial (grid - design)).trans
    ((mul_le_mul_of_nonneg_right htrial (fsq_nonneg _)).trans hnear)
  linarith only [hres, hdiff]

theorem grid_gram_le (grid : Matrix Axis Axis ℝ) (hreg : 0 < reg)
    (hnear : 2 * fsq (grid - design) ≤ reg) :
    let frame := enlarged design generators reg weight
    (frame * frameᵀ + frame * frameᵀ -
      (grid * gridᵀ + reg • (1 : Matrix Axis Axis ℝ))).PosSemidef := by
  have hsum := gram_sum_le_twice design (grid - design)
  rw [add_sub_cancel] at hsum
  have hsmall := twice_gram_le_of_fsq (grid - design) hnear
  have hextra := posSemidef_self_mul_conjTranspose (weighted generators weight)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hextra
  dsimp only
  rw [enlarged_gram design generators weight hreg.le]
  convert (hsum.add hsmall).add (hextra.add hextra) using 1
  abel

theorem ridge_inverse_comparison (grid : Matrix Axis Axis ℝ) (hreg : 0 < reg)
    (hnear : 2 * fsq (grid - design) ≤ reg) :
    (reg • (grid * gridᵀ + reg • (1 : Matrix Axis Axis ℝ))⁻¹ -
      (reg / 2) • inverseGram design generators reg weight).PosSemidef := by
  have hgram := enlarged_posDef design generators weight hreg
  have hcomp := posDef_inv_antitone (ridge_posDef grid hreg) (hgram.add hgram)
    (grid_gram_le design generators weight grid hreg hnear)
  rw [posDef_twice_inv hgram] at hcomp
  have hscaled := hcomp.smul hreg.le
  rw [smul_sub, smul_smul, mul_one_div] at hscaled
  exact hscaled

end Enlarged

end Frame
end CubeRadius
end
