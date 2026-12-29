module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace CubeRadius.Field

variable {Row Col Aux : Type} [Fintype Row] [Fintype Col] [Fintype Aux]

section Trace

variable [DecidableEq Row] [DecidableEq Col]

def coordTrace (op : Matrix Row Col ℝ → Matrix Row Col ℝ) : ℝ :=
  ∑ row, ∑ col, op (single row col 1) row col

theorem trace_eq_coordTrace (op : Module.End ℝ (Matrix Row Col ℝ)) :
    LinearMap.trace ℝ _ op = coordTrace op := by
  have repr_entry (mat : Matrix Row Col ℝ) (row : Row) (col : Col) :
      (stdBasis ℝ Row Col).repr mat (row, col) = mat row col := by
    simp [stdBasis]
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ Row Col)]
  simp only [trace, diag_apply, Fintype.sum_prod_type, LinearMap.toMatrix_apply, repr_entry,
    stdBasis_eq_single, coordTrace]

theorem coordTrace_mul (left : Matrix Row Row ℝ) (right : Matrix Col Col ℝ) :
    coordTrace (fun delta : Matrix Row Col ℝ => left * delta * right) =
      left.trace * right.trace := by
  simp [coordTrace, trace, Matrix.mul_apply, single, ite_and, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem coordTrace_transpose (left right : Matrix Row Col ℝ) :
    coordTrace (fun delta => left * deltaᵀ * right) = (left * rightᵀ).trace := by
  simp [coordTrace, trace, Matrix.mul_apply, single, ite_and]

omit [DecidableEq Row] [DecidableEq Col] in
theorem trace_mul_transpose (left right : Matrix Row Col ℝ) :
    (left * rightᵀ).trace = ∑ row, ∑ col, left row col * right row col := by
  simp [trace, Matrix.mul_apply]

def divergence (field : Matrix Row Col ℝ → Matrix Row Col ℝ) (point : Matrix Row Col ℝ) : ℝ :=
  coordTrace (fderiv ℝ field point)

theorem divergence_eq_trace (field : Matrix Row Col ℝ → Matrix Row Col ℝ)
    (point : Matrix Row Col ℝ) :
    divergence field point = LinearMap.trace ℝ _ (fderiv ℝ field point).toLinearMap :=
  (trace_eq_coordTrace _).symm

end Trace

section Calculus

variable {Domain Range : Type} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
    [NormedAddCommGroup Range] [NormedSpace ℝ Range]
    {point direction : Domain} {func : Domain → Range} {value : Range}

def HasVariation (func : Domain → Range) (point direction : Domain) (value : Range) : Prop :=
  ∃ deriv : Domain →L[ℝ] Range, HasFDerivAt func deriv point ∧ deriv direction = value

namespace HasVariation

theorem fderiv_apply (hyp : HasVariation func point direction value) :
    fderiv ℝ func point direction = value := by
  obtain ⟨deriv, hd, hval⟩ := hyp
  rw [hd.fderiv, hval]

theorem differentiableAt (hyp : HasVariation func point direction value) :
    DifferentiableAt ℝ func point := by
  obtain ⟨_, hd, _⟩ := hyp
  exact hd.differentiableAt

theorem ident (point direction : Domain) :
    HasVariation (fun input => input) point direction direction :=
  ⟨_, hasFDerivAt_id _, rfl⟩

theorem const (point direction : Domain) (fixed : Range) :
    HasVariation (fun _ => fixed) point direction 0 :=
  ⟨_, hasFDerivAt_const _ _, rfl⟩

theorem add {other : Domain → Range} {second : Range}
    (first : HasVariation func point direction value)
    (next : HasVariation other point direction second) :
    HasVariation (fun input => func input + other input) point direction (value + second) := by
  obtain ⟨_, hf, rfl⟩ := first
  obtain ⟨_, hg, rfl⟩ := next
  exact ⟨_, hf.add hg, rfl⟩

theorem scale (hyp : HasVariation func point direction value) (scalar : ℝ) :
    HasVariation (fun input => scalar • func input) point direction (scalar • value) := by
  obtain ⟨_, hd, rfl⟩ := hyp
  exact ⟨_, hd.const_smul scalar, rfl⟩

theorem mul {first second : Domain → ℝ} {df dg : ℝ}
    (hf : HasVariation first point direction df)
    (hg : HasVariation second point direction dg) :
    HasVariation (fun input => first input * second input) point direction
      (first point * dg + second point * df) := by
  obtain ⟨_, hdf, rfl⟩ := hf
  obtain ⟨_, hdg, rfl⟩ := hg
  exact ⟨_, hdf.mul hdg, rfl⟩

theorem mmul {left : Domain → Matrix Row Col ℝ} {right : Domain → Matrix Col Aux ℝ}
    {dl : Matrix Row Col ℝ} {dr : Matrix Col Aux ℝ}
    (hl : HasVariation left point direction dl) (hr : HasVariation right point direction dr) :
    HasVariation (fun input => left input * right input) point direction
      (left point * dr + dl * right point) := by
  have bilin : IsBoundedBilinearMap ℝ
      (fun pair : Matrix Row Col ℝ × Matrix Col Aux ℝ => pair.1 * pair.2) :=
    ⟨Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, fun scalar mat => Matrix.mul_smul mat scalar,
      1, one_pos, fun left right => by simpa using frobenius_norm_mul left right⟩
  obtain ⟨_, hdl, rfl⟩ := hl
  obtain ⟨_, hdr, rfl⟩ := hr
  exact ⟨_, (bilin.hasFDerivAt _).comp point (hdl.prodMk hdr), rfl⟩

theorem linear {Out : Type} [NormedAddCommGroup Out] [NormedSpace ℝ Out]
    [FiniteDimensional ℝ Range] (hyp : HasVariation func point direction value)
    (op : Range →ₗ[ℝ] Out) :
    HasVariation (fun input => op (func input)) point direction (op value) := by
  obtain ⟨_, hd, rfl⟩ := hyp
  exact ⟨_, op.toContinuousLinearMap.hasFDerivAt.comp point hd, rfl⟩

theorem transpose {mat : Domain → Matrix Row Col ℝ} {delta : Matrix Row Col ℝ}
    (hyp : HasVariation mat point direction delta) :
    HasVariation (fun input => (mat input)ᵀ) point direction deltaᵀ :=
  hyp.linear (transposeLinearEquiv Row Col ℝ ℝ).toLinearMap

theorem tr {mat : Domain → Matrix Row Row ℝ} {delta : Matrix Row Row ℝ}
    (hyp : HasVariation mat point direction delta) :
    HasVariation (fun input => (mat input).trace) point direction delta.trace :=
  hyp.linear (traceLinearMap Row ℝ ℝ)

theorem inv [DecidableEq Row] {mat : Domain → Matrix Row Row ℝ} {delta : Matrix Row Row ℝ}
    (hyp : HasVariation mat point direction delta) (unit : IsUnit (mat point)) :
    HasVariation (fun input => (mat input)⁻¹) point direction
      (-((mat point)⁻¹ * delta * (mat point)⁻¹)) := by
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) unit.unit
  rw [← Ring.inverse_unit, unit.unit_spec] at hinv
  obtain ⟨_, hd, rfl⟩ := hyp
  simp only [nonsing_inv_eq_ringInverse]
  exact ⟨_, hinv.comp point hd, rfl⟩

end HasVariation

end Calculus

variable (coeff : Matrix Col Aux ℝ)

def covariance := coeff * coeffᵀ

def gram (point : Matrix Row Col ℝ) := point * covariance coeff * pointᵀ

omit [Fintype Row] in
theorem gram_eq (point : Matrix Row Col ℝ) :
    gram coeff point = (point * coeff) * (point * coeff)ᵀ := by
  simp only [gram, covariance, transpose_mul, Matrix.mul_assoc]

omit [Fintype Row] in
theorem gram_posSemidef (point : Matrix Row Col ℝ) : (gram coeff point).PosSemidef := by
  rw [gram_eq, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

variable [DecidableEq Row] (ridge : ℝ)

def regularized (point : Matrix Row Col ℝ) := gram coeff point + ridge • (1 : Matrix Row Row ℝ)

def A (point : Matrix Row Col ℝ) := ridge • (regularized coeff ridge point)⁻¹

def u (point : Matrix Row Col ℝ) := (A coeff ridge point).trace

def budget (slack : ℝ) (point : Matrix Row Col ℝ) :=
  u coeff ridge point ^ 2 + slack * u coeff ridge point

def V (proj : Matrix Col Col ℝ) (point : Matrix Row Col ℝ) :=
  A coeff ridge point * point * proj

def energy (proj : Matrix Col Col ℝ) (point : Matrix Row Col ℝ) :=
  (V coeff ridge proj point * pointᵀ).trace

theorem energy_eq_sum (proj : Matrix Col Col ℝ) (point : Matrix Row Col ℝ) :
    energy coeff ridge proj point =
      ∑ row, ∑ col, point row col * V coeff ridge proj point row col := by
  rw [energy, trace_mul_transpose]
  simp only [mul_comm]

variable {ridge : ℝ} (hridge : 0 < ridge)
include hridge

omit [Fintype Row] in
theorem regularized_posDef (point : Matrix Row Col ℝ) :
    (regularized coeff ridge point).PosDef :=
  PosDef.posSemidef_add (gram_posSemidef coeff point) (PosDef.one.smul hridge)

theorem A_posDef (point : Matrix Row Col ℝ) : (A coeff ridge point).PosDef :=
  (regularized_posDef coeff hridge point).inv.smul hridge

theorem A_transpose (point : Matrix Row Col ℝ) :
    (A coeff ridge point)ᵀ = A coeff ridge point := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (A_posDef coeff hridge point).isHermitian.eq

theorem u_nonneg (point : Matrix Row Col ℝ) : 0 ≤ u coeff ridge point :=
  (A_posDef coeff hridge point).posSemidef.trace_nonneg

theorem A_mul_gram (point : Matrix Row Col ℝ) :
    A coeff ridge point * gram coeff point = ridge • (1 - A coeff ridge point) := by
  have unit := (isUnit_iff_isUnit_det _).mp (regularized_posDef coeff hridge point).isUnit
  have cancel : A coeff ridge point * regularized coeff ridge point =
      ridge • (1 : Matrix Row Row ℝ) := by
    rw [A, Matrix.smul_mul, nonsing_inv_mul _ unit]
  rw [regularized, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at cancel
  rw [smul_sub, ← cancel, add_sub_cancel_right]

theorem gram_mul_A (point : Matrix Row Col ℝ) :
    gram coeff point * A coeff ridge point = ridge • (1 - A coeff ridge point) := by
  have hgram : (gram coeff point)ᵀ = gram coeff point := by
    rw [gram_eq, transpose_mul, transpose_transpose]
  simpa only [transpose_mul, hgram, A_transpose coeff hridge, transpose_smul,
    transpose_sub, transpose_one] using congrArg Matrix.transpose (A_mul_gram coeff hridge point)

theorem variation_A (point delta : Matrix Row Col ℝ) :
    HasVariation (A coeff ridge) point delta
      (-(ridge⁻¹) • (A coeff ridge point *
        (delta * covariance coeff * pointᵀ + point * covariance coeff * deltaᵀ) *
        A coeff ridge point)) := by
  have hid := HasVariation.ident point delta
  have hprod := (hid.mmul (.const point delta (covariance coeff))).mmul hid.transpose
  have hreg : HasVariation (regularized coeff ridge) point delta
      (delta * covariance coeff * pointᵀ + point * covariance coeff * deltaᵀ) := by
    have hsum := hprod.add (.const point delta (ridge • (1 : Matrix Row Row ℝ)))
    simp only [Matrix.mul_zero, zero_add, add_zero] at hsum
    rw [add_comm]
    exact hsum
  have hinv := (hreg.inv (regularized_posDef coeff hridge point).isUnit).scale ridge
  unfold A
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, ← mul_smul,
    neg_mul, inv_mul_cancel₀ hridge.ne', neg_one_mul, neg_smul, ← smul_neg]
  exact hinv

theorem variation_V (proj : Matrix Col Col ℝ) (point delta : Matrix Row Col ℝ) :
    HasVariation (V coeff ridge proj) point delta
      (A coeff ridge point * delta * proj +
        (fderiv ℝ (A coeff ridge) point delta) * point * proj) := by
  have hA := variation_A coeff hridge point delta
  have hfield := (hA.mmul (.ident point delta)).mmul (.const point delta proj)
  simp only [Matrix.mul_zero, zero_add, Matrix.add_mul] at hfield
  erw [hA.fderiv_apply]
  exact hfield

theorem fderiv_A (point delta : Matrix Row Col ℝ) :
    fderiv ℝ (A coeff ridge) point delta =
      -(ridge⁻¹) • (A coeff ridge point *
        (delta * covariance coeff * pointᵀ + point * covariance coeff * deltaᵀ) *
        A coeff ridge point) :=
  (variation_A coeff hridge point delta).fderiv_apply

theorem fderiv_V (proj : Matrix Col Col ℝ) (point delta : Matrix Row Col ℝ) :
    fderiv ℝ (V coeff ridge proj) point delta =
      A coeff ridge point * delta * proj -
      ridge⁻¹ • (A coeff ridge point * delta *
        (covariance coeff * pointᵀ * A coeff ridge point * point * proj) +
        (A coeff ridge point * point * covariance coeff) * deltaᵀ *
          V coeff ridge proj point) := by
  have hv : fderiv ℝ (V coeff ridge proj) point delta =
      A coeff ridge point * delta * proj +
        fderiv ℝ (A coeff ridge) point delta * point * proj :=
    (variation_V coeff hridge proj point delta).fderiv_apply
  rw [hv, fderiv_A coeff hridge]
  simp only [V, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, neg_smul,
    Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]

omit hridge [DecidableEq Row] in
theorem proj_covariance {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff) :
    proj * covariance coeff = covariance coeff := by
  rw [covariance, ← Matrix.mul_assoc, fixes]

omit hridge [DecidableEq Row] in
theorem covariance_proj_transpose {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff) :
    covariance coeff * projᵀ = covariance coeff := by
  rw [covariance, Matrix.mul_assoc, ← transpose_mul, fixes]

theorem trace_correction {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    (covariance coeff * pointᵀ * A coeff ridge point * point * proj).trace =
      ridge * (Fintype.card Row - u coeff ridge point) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    proj_covariance coeff fixes, Matrix.mul_assoc _ (A coeff ridge point) point,
    trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_assoc (A coeff ridge point) point, Matrix.mul_assoc (A coeff ridge point),
    ← gram, A_mul_gram coeff hridge, trace_smul, smul_eq_mul, trace_sub, trace_one, u]

theorem trace_correction_transpose {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    (A coeff ridge point * point * covariance coeff * (V coeff ridge proj point)ᵀ).trace =
      ridge * (A coeff ridge point - A coeff ridge point ^ 2).trace := by
  rw [V, transpose_mul, transpose_mul, A_transpose coeff hridge, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (covariance coeff), covariance_proj_transpose coeff fixes,
    ← Matrix.mul_assoc, Matrix.mul_assoc (A coeff ridge point) point,
    Matrix.mul_assoc (A coeff ridge point), ← gram, A_mul_gram coeff hridge,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, sq, trace_smul, smul_eq_mul]

section Divergence

variable [DecidableEq Col]

theorem divergence_V_raw (proj : Matrix Col Col ℝ) (point : Matrix Row Col ℝ) :
    divergence (V coeff ridge proj) point =
      u coeff ridge point * proj.trace - ridge⁻¹ *
        (u coeff ridge point * (covariance coeff * pointᵀ * A coeff ridge point *
            point * proj).trace +
          (A coeff ridge point * point * covariance coeff * (V coeff ridge proj point)ᵀ).trace) := by
  rw [u, ← coordTrace_mul, ← coordTrace_mul, ← coordTrace_transpose]
  simp only [divergence, coordTrace, fderiv_V coeff hridge, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add]

theorem divergence_V {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    divergence (V coeff ridge proj) point =
      (proj.trace - Fintype.card Row) * u coeff ridge point + u coeff ridge point ^ 2 -
        (A coeff ridge point - A coeff ridge point ^ 2).trace := by
  rw [divergence_V_raw coeff hridge, trace_correction coeff hridge fixes,
    trace_correction_transpose coeff hridge fixes]
  rw [mul_left_comm (u coeff ridge point) ridge, ← mul_add, inv_mul_cancel_left₀ hridge.ne']
  ring

theorem divergence_V_one (point : Matrix Row Col ℝ) :
    divergence (V coeff ridge 1) point =
      ((Fintype.card Col : ℝ) - Fintype.card Row) * u coeff ridge point +
        u coeff ridge point ^ 2 - (A coeff ridge point - A coeff ridge point ^ 2).trace := by
  rw [divergence_V coeff hridge (Matrix.one_mul coeff), trace_one]

end Divergence

theorem A_sub_sq_posSemidef (point : Matrix Row Col ℝ) :
    (A coeff ridge point - A coeff ridge point ^ 2).PosSemidef := by
  have hpos := ((gram_posSemidef coeff point).mul_mul_conjTranspose_same
    (A coeff ridge point)).smul (inv_nonneg.mpr hridge.le)
  rw [conjTranspose_eq_transpose_of_trivial, A_transpose coeff hridge, A_mul_gram coeff hridge,
    Matrix.smul_mul, inv_smul_smul₀ hridge.ne', Matrix.sub_mul, Matrix.one_mul, ← sq] at hpos
  exact hpos

theorem one_sub_A_posSemidef (point : Matrix Row Col ℝ) :
    (1 - A coeff ridge point).PosSemidef := by
  have hpos := (posSemidef_self_mul_conjTranspose (1 - A coeff ridge point)).add
    (A_sub_sq_posSemidef coeff hridge point)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, A_transpose coeff hridge,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, sq, sub_add_cancel] at hpos
  exact hpos

theorem A_sub_cube_posSemidef (point : Matrix Row Col ℝ) :
    (A coeff ridge point - A coeff ridge point ^ 3).PosSemidef := by
  have hpos := (one_sub_A_posSemidef coeff hridge point).mul_mul_conjTranspose_same
    (A coeff ridge point)
  rw [conjTranspose_eq_transpose_of_trivial, A_transpose coeff hridge, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, ← sq, ← pow_succ] at hpos
  simpa only [sub_add_sub_cancel] using (A_sub_sq_posSemidef coeff hridge point).add hpos

theorem divergence_V_le [DecidableEq Col] {proj : Matrix Col Col ℝ}
    (fixes : proj * coeff = coeff) {slack : ℝ}
    (width : proj.trace ≤ Fintype.card Row + slack) (point : Matrix Row Col ℝ) :
    divergence (V coeff ridge proj) point ≤ budget coeff ridge slack point := by
  rw [divergence_V coeff hridge fixes, budget]
  have hdim : proj.trace - Fintype.card Row ≤ slack := by linarith
  linarith only [(A_sub_sq_posSemidef coeff hridge point).trace_nonneg,
    mul_le_mul_of_nonneg_right hdim (u_nonneg coeff hridge point)]

theorem divergence_V_one_le [DecidableEq Col] {slack : ℝ}
    (width : (Fintype.card Col : ℝ) ≤ Fintype.card Row + slack) (point : Matrix Row Col ℝ) :
    divergence (V coeff ridge 1) point ≤ budget coeff ridge slack point :=
  divergence_V_le coeff hridge (Matrix.one_mul coeff) (by rwa [trace_one]) point

theorem fderiv_A_along_V {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    fderiv ℝ (A coeff ridge) point (V coeff ridge proj point) =
      (-2 : ℝ) • (A coeff ridge point ^ 2 * (1 - A coeff ridge point)) := by
  have first : V coeff ridge proj point * covariance coeff * pointᵀ =
      ridge • (1 - A coeff ridge point) := by
    rw [V, Matrix.mul_assoc _ proj, proj_covariance coeff fixes,
      Matrix.mul_assoc (A coeff ridge point) point, Matrix.mul_assoc, ← gram,
      A_mul_gram coeff hridge]
  have second : point * covariance coeff * (V coeff ridge proj point)ᵀ =
      ridge • (1 - A coeff ridge point) := by
    rw [V, transpose_mul, transpose_mul, A_transpose coeff hridge, ← Matrix.mul_assoc,
      Matrix.mul_assoc point, covariance_proj_transpose coeff fixes, ← Matrix.mul_assoc,
      ← gram, gram_mul_A coeff hridge]
  rw [fderiv_A coeff hridge, first, second, ← smul_add, Matrix.mul_smul, Matrix.smul_mul,
    neg_smul, inv_smul_smul₀ hridge.ne', Matrix.mul_add, Matrix.add_mul, ← two_smul ℝ,
    neg_smul]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sq]

theorem variation_u (point delta : Matrix Row Col ℝ) :
    HasVariation (u coeff ridge) point delta (fderiv ℝ (A coeff ridge) point delta).trace := by
  rw [fderiv_A coeff hridge]
  exact (variation_A coeff hridge point delta).tr

theorem fderiv_u_along_V {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    fderiv ℝ (u coeff ridge) point (V coeff ridge proj point) =
      -2 * (A coeff ridge point ^ 2 - A coeff ridge point ^ 3).trace := by
  have hu : fderiv ℝ (u coeff ridge) point (V coeff ridge proj point) =
      (fderiv ℝ (A coeff ridge) point (V coeff ridge proj point)).trace :=
    (variation_u coeff hridge point _).fderiv_apply
  rw [hu, fderiv_A_along_V coeff hridge fixes, Matrix.mul_sub, Matrix.mul_one,
    ← pow_succ, trace_smul, smul_eq_mul]

theorem fderiv_u_along_V_ge {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    -2 * u coeff ridge point ≤ fderiv ℝ (u coeff ridge) point (V coeff ridge proj point) := by
  rw [fderiv_u_along_V coeff hridge fixes, trace_sub, u]
  have hs := (A_sub_sq_posSemidef coeff hridge point).trace_nonneg
  rw [trace_sub] at hs
  linarith only [hs, ((A_posDef coeff hridge point).posSemidef.pow 3).trace_nonneg]

theorem variation_budget (slack : ℝ) (point delta : Matrix Row Col ℝ) :
    HasVariation (budget coeff ridge slack) point delta
      ((2 * u coeff ridge point + slack) * fderiv ℝ (u coeff ridge) point delta) := by
  have hu : HasVariation (u coeff ridge) point delta (fderiv ℝ (u coeff ridge) point delta) :=
    ⟨_, (variation_u coeff hridge point delta).differentiableAt.hasFDerivAt, rfl⟩
  have hb := (hu.mul hu).add ((HasVariation.const point delta slack).mul hu)
  simp only [mul_zero, add_zero, ← two_mul, ← mul_assoc, ← add_mul] at hb
  unfold budget
  simp only [sq, ← add_mul]
  exact hb

theorem fderiv_budget_along_V_ge {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    {slack : ℝ} (hslack : 0 ≤ slack) (point : Matrix Row Col ℝ) :
    -4 * budget coeff ridge slack point ≤
      fderiv ℝ (budget coeff ridge slack) point (V coeff ridge proj point) := by
  have hn := u_nonneg coeff hridge point
  have hfactor : 0 ≤ 2 * u coeff ridge point + slack := by linarith
  erw [(variation_budget coeff hridge slack point (V coeff ridge proj point)).fderiv_apply]
  rw [budget]
  linarith only [mul_le_mul_of_nonneg_left (fderiv_u_along_V_ge coeff hridge fixes point) hfactor,
    mul_nonneg hslack hn]

theorem variation_energy (proj : Matrix Col Col ℝ) (point delta : Matrix Row Col ℝ) :
    HasVariation (energy coeff ridge proj) point delta
      (V coeff ridge proj point * deltaᵀ +
        (A coeff ridge point * delta * proj +
          fderiv ℝ (A coeff ridge) point delta * point * proj) * pointᵀ).trace :=
  ((variation_V coeff hridge proj point delta).mmul
    (HasVariation.ident point delta).transpose).tr

theorem trace_V_mul_transpose {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    (V coeff ridge proj point * (V coeff ridge proj point)ᵀ).trace =
      (A coeff ridge point ^ 2 * point * proj * pointᵀ).trace := by
  rw [V, transpose_mul, symm, ← Matrix.mul_assoc, Matrix.mul_assoc _ proj proj, idem,
    transpose_mul, A_transpose coeff hridge, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sq]

theorem fderiv_energy_along_V {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    fderiv ℝ (energy coeff ridge proj) point (V coeff ridge proj point) =
      2 * (A coeff ridge point ^ 3 * point * proj * pointᵀ).trace := by
  have prod : A coeff ridge point * V coeff ridge proj point * proj =
      A coeff ridge point ^ 2 * point * proj := by
    rw [V, ← Matrix.mul_assoc, Matrix.mul_assoc _ proj, idem, ← Matrix.mul_assoc, sq]
  erw [(variation_energy coeff hridge proj point (V coeff ridge proj point)).fderiv_apply]
  rw [trace_add, trace_V_mul_transpose coeff hridge symm idem, prod,
    fderiv_A_along_V coeff hridge fixes, Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, trace_add, trace_smul, trace_sub,
    smul_eq_mul]
  ring

omit hridge [DecidableEq Row] in
theorem trace_projected_nonneg {weight : Matrix Row Row ℝ} (hweight : weight.PosSemidef)
    {proj : Matrix Col Col ℝ} (symm : projᵀ = proj) (idem : proj * proj = proj)
    (point : Matrix Row Col ℝ) : 0 ≤ (weight * point * proj * pointᵀ).trace := by
  have hpos := (hweight.conjTranspose_mul_mul_same (point * proj)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm,
    transpose_mul, symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ proj proj, idem] at hpos
  exact hpos

theorem energy_nonneg {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    0 ≤ energy coeff ridge proj point :=
  trace_projected_nonneg (A_posDef coeff hridge point).posSemidef symm idem point

theorem fderiv_energy_along_V_le {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    fderiv ℝ (energy coeff ridge proj) point (V coeff ridge proj point) ≤
      2 * energy coeff ridge proj point := by
  rw [fderiv_energy_along_V coeff hridge fixes symm idem, energy, V]
  have hpos := trace_projected_nonneg (A_sub_cube_posSemidef coeff hridge point) symm idem point
  simp only [Matrix.sub_mul, trace_sub] at hpos
  linarith only [hpos]

theorem energy_le_projected {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    energy coeff ridge proj point ≤ (point * proj * pointᵀ).trace := by
  have hpos := trace_projected_nonneg (one_sub_A_posSemidef coeff hridge point) symm idem point
  simp only [Matrix.sub_mul, Matrix.one_mul, trace_sub] at hpos
  exact sub_nonneg.mp hpos

theorem energy_le_sum_sq [DecidableEq Col] {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    energy coeff ridge proj point ≤ ∑ row, ∑ col, point row col ^ 2 := by
  have hsymm : (1 - proj)ᵀ = 1 - proj := by rw [transpose_sub, transpose_one, symm]
  have hidem : (1 - proj) * (1 - proj) = 1 - proj := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, idem, sub_self, sub_zero]
  have hpos := trace_projected_nonneg (PosSemidef.one (n := Row)) hsymm hidem point
  rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub] at hpos
  refine (energy_le_projected coeff hridge symm idem point).trans ?_
  simpa only [trace_mul_transpose, sq] using sub_nonneg.mp hpos

omit hridge in
def gap (coeff : Matrix Col Aux ℝ) (ridge slack : ℝ) (proj : Matrix Col Col ℝ)
    (point : Matrix Row Col ℝ) :=
  energy coeff ridge proj point - 2 * budget coeff ridge slack point

theorem variation_gap (slack : ℝ) (proj : Matrix Col Col ℝ) (point delta : Matrix Row Col ℝ) :
    HasVariation (gap coeff ridge slack proj) point delta
      (fderiv ℝ (energy coeff ridge proj) point delta -
        2 * fderiv ℝ (budget coeff ridge slack) point delta) := by
  have he := (variation_energy coeff hridge proj point delta).differentiableAt.hasFDerivAt
  have hb := (variation_budget coeff hridge slack point delta).differentiableAt.hasFDerivAt
  exact ⟨_, he.sub (hb.const_smul (2 : ℝ)), rfl⟩

theorem fderiv_gap_along_V_le {slack : ℝ} (hslack : 0 ≤ slack)
    {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    fderiv ℝ (gap coeff ridge slack proj) point (V coeff ridge proj point) ≤
      2 * energy coeff ridge proj point + 8 * budget coeff ridge slack point := by
  erw [(variation_gap coeff hridge slack proj point (V coeff ridge proj point)).fderiv_apply]
  linarith only [fderiv_energy_along_V_le coeff hridge fixes symm idem point,
    fderiv_budget_along_V_ge coeff hridge fixes hslack point]

section Samples

def toMatrix : ((Row × Col) → ℝ) →L[ℝ] Matrix Row Col ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun sample => Matrix.of fun row col => sample (row, col)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable [DecidableEq Col]

def sampleField (coeff : Matrix Col Aux ℝ) (ridge : ℝ) (proj : Matrix Col Col ℝ)
    (sample : Row × Col → ℝ) (coord : Row × Col) :=
  V coeff ridge proj (toMatrix sample) coord.1 coord.2

def sampleDiagonal (coeff : Matrix Col Aux ℝ) (ridge : ℝ) (proj : Matrix Col Col ℝ)
    (sample : Row × Col → ℝ) (coord : Row × Col) :=
  fderiv ℝ (V coeff ridge proj) (toMatrix sample) (single coord.1 coord.2 1) coord.1 coord.2

omit hridge [DecidableEq Col] in
theorem energy_eq_sample_sum (ridge : ℝ) (proj : Matrix Col Col ℝ) (sample : Row × Col → ℝ) :
    energy coeff ridge proj (toMatrix sample) =
      ∑ coord, sample coord * sampleField coeff ridge proj sample coord := by
  rw [energy_eq_sum, Fintype.sum_prod_type]
  rfl

omit hridge in
theorem divergence_eq_sample_sum (ridge : ℝ) (proj : Matrix Col Col ℝ)
    (sample : Row × Col → ℝ) :
    divergence (V coeff ridge proj) (toMatrix sample) =
      ∑ coord, sampleDiagonal coeff ridge proj sample coord := by
  rw [Fintype.sum_prod_type]
  rfl

omit hridge in
theorem hasDerivAt_update_matrix (sample : Row × Col → ℝ) (coord : Row × Col) (val : ℝ) :
    HasDerivAt (fun arg => toMatrix (Function.update sample coord arg))
      (single coord.1 coord.2 1) val := by
  have heq : (fun arg => toMatrix (Function.update sample coord arg)) =
      fun arg : ℝ => toMatrix sample + (arg - sample coord) • single coord.1 coord.2 (1 : ℝ) := by
    ext arg row col
    change Function.update sample coord arg (row, col) =
      sample (row, col) + (arg - sample coord) * single coord.1 coord.2 (1 : ℝ) row col
    rcases coord with ⟨idx, jdx⟩
    by_cases hrow : idx = row
    · by_cases hcol : jdx = col
      · simp [hrow, hcol]
      · simp [single, hcol, Ne.symm hcol]
    · simp [single, hrow, Ne.symm hrow]
  rw [heq]
  simpa only [one_smul] using! (((hasDerivAt_id' val).sub_const (sample coord)).smul_const
    (single coord.1 coord.2 (1 : ℝ))).const_add (toMatrix sample)

theorem hasDerivAt_sampleField (proj : Matrix Col Col ℝ) (sample : Row × Col → ℝ)
    (coord : Row × Col) (val : ℝ) :
    HasDerivAt (fun arg => sampleField coeff ridge proj (Function.update sample coord arg) coord)
      (sampleDiagonal coeff ridge proj (Function.update sample coord val) coord) val := by
  have hpoint := hasDerivAt_update_matrix sample coord val
  have hfield := (variation_V coeff hridge proj (toMatrix (Function.update sample coord val))
    0).differentiableAt.hasFDerivAt
  exact (entryLinearMap ℝ ℝ coord.1 coord.2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    val (hfield.comp_hasDerivAt val hpoint)

end Samples

section Testing

def testMatrix (coeff : Matrix Col Aux ℝ) (ridge : ℝ) (proj : Matrix Col Col ℝ)
    (point : Matrix Row Col ℝ) :=
  (V coeff ridge proj point)ᵀ * (point * coeff)

theorem testMatrix_pairing {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (point : Matrix Row Col ℝ) :
    (testMatrix coeff ridge proj point * coeffᵀ).trace =
      ridge * (Fintype.card Row - u coeff ridge point) := by
  rw [← trace_transpose, testMatrix, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, V]
  simpa only [covariance, Matrix.mul_assoc, transpose_mul] using trace_correction coeff hridge fixes point

theorem testMatrix_mass {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    (testMatrix coeff ridge proj point * (testMatrix coeff ridge proj point)ᵀ).trace =
      ridge * (energy coeff ridge proj point -
        (V coeff ridge proj point * (V coeff ridge proj point)ᵀ).trace) := by
  have hgram : gram coeff point * V coeff ridge proj point =
      ridge • (point * proj - V coeff ridge proj point) := by
    rw [V, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gram_mul_A coeff hridge, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  have hpair : (V coeff ridge proj point * (point * proj)ᵀ).trace =
      energy coeff ridge proj point := by
    rw [energy, V, transpose_mul, symm, ← Matrix.mul_assoc, Matrix.mul_assoc _ proj proj, idem]
  rw [testMatrix, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (point * coeff), ← gram_eq, hgram, Matrix.mul_smul, Matrix.mul_sub,
    trace_smul, smul_eq_mul, trace_sub, ← trace_transpose ((V coeff ridge proj point)ᵀ * _),
    transpose_mul, transpose_transpose, trace_mul_comm _ (V coeff ridge proj point), hpair,
    trace_mul_comm _ (V coeff ridge proj point)]

theorem testMatrix_mass_le {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    (testMatrix coeff ridge proj point * (testMatrix coeff ridge proj point)ᵀ).trace ≤
      ridge * energy coeff ridge proj point := by
  rw [testMatrix_mass coeff hridge symm idem]
  apply mul_le_mul_of_nonneg_left _ hridge.le
  apply sub_le_self
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg

theorem small_r_trace_sq {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    (ridge * (Fintype.card Row - u coeff ridge point)) ^ 2 ≤
      ridge * energy coeff ridge proj point * (∑ row, ∑ col, coeff row col ^ 2) := by
  rw [← testMatrix_pairing coeff hridge fixes point]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (testMatrix_mass_le coeff hridge symm idem point)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [trace_mul_transpose, Fintype.sum_prod_type, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun pair : Col × Aux => testMatrix coeff ridge proj point pair.1 pair.2)
      (fun pair => coeff pair.1 pair.2)

theorem small_r_trace_cauchy {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ)
    {cost : ℝ} (hcost : (∑ row, ∑ col, coeff row col ^ 2) ≤ cost) :
    ridge * (Fintype.card Row - u coeff ridge point) ≤
      Real.sqrt (energy coeff ridge proj point) * Real.sqrt ridge * Real.sqrt cost := by
  have henergy := energy_nonneg coeff hridge symm idem point
  have hsq := (small_r_trace_sq coeff hridge fixes symm idem point).trans
    (mul_le_mul_of_nonneg_left hcost (mul_nonneg hridge.le henergy))
  refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hridge.le henergy), Real.sqrt_mul hridge.le,
    mul_comm (Real.sqrt ridge)]

theorem small_r_dimension_bound {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ)
    {cost level slack : ℝ} (hcost : (∑ row, ∑ col, coeff row col ^ 2) ≤ cost)
    (positive : 0 < cost) (reg : ridge = level / cost)
    (hslack : 0 ≤ slack) (small : slack ≤ 4 * level)
    (hcount : u coeff ridge point ≤ (Fintype.card Row : ℝ) / 2)
    (henergy : energy coeff ridge proj point ≤ 600 * slack ^ 2) :
    (Fintype.card Row : ℝ) ^ 2 ≤ 38400 * level * cost ^ 2 := by
  have he := energy_nonneg coeff hridge symm idem point
  have hsq := (small_r_trace_sq coeff hridge fixes symm idem point).trans
    (mul_le_mul_of_nonneg_left hcost (mul_nonneg hridge.le he))
  rw [mul_pow, sq ridge, mul_assoc, mul_assoc] at hsq
  have hcancel := (mul_le_mul_iff_right₀ hridge).mp hsq
  have hlevel : 0 < level := (div_pos_iff_of_pos_right positive).mp (reg ▸ hridge)
  have hdim : ((Fintype.card Row : ℝ) / 2) ^ 2 ≤
      (Fintype.card Row - u coeff ridge point) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hm := (mul_le_mul_of_nonneg_left hdim hridge.le).trans hcancel
  rw [reg, div_mul_eq_mul_div, div_le_iff₀ positive, ← reg] at hm
  have hbound := henergy.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hslack small 2) (by norm_num))
  apply (mul_le_mul_iff_right₀ hlevel).mp
  linarith only [hm, mul_le_mul_of_nonneg_right hbound (sq_nonneg cost)]

omit hridge in
theorem energy_eq_sum_cols {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) :
    energy coeff ridge proj point =
      ∑ idx, (point * proj).col idx ⬝ᵥ (A coeff ridge point *ᵥ (point * proj).col idx) := by
  have hprod : energy coeff ridge proj point =
      ((point * proj)ᵀ * (A coeff ridge point * (point * proj))).trace := by
    rw [trace_mul_comm, transpose_mul, symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ proj proj, idem, energy, V]
  rw [hprod]
  rfl

theorem large_r_energy_of_cols {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) (selected : Finset Col)
    (fixed : ∀ idx ∈ selected, (point * proj).col idx = point.col idx) :
    (∑ idx ∈ selected, point.col idx ⬝ᵥ (A coeff ridge point *ᵥ point.col idx)) ≤
      energy coeff ridge proj point := by
  rw [energy_eq_sum_cols coeff symm idem]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ selected) (fun idx _ _ =>
      (A_posDef coeff hridge point).posSemidef.dotProduct_mulVec_nonneg _))
  exact Finset.sum_congr rfl fun idx hidx => by rw [fixed idx hidx]

theorem large_r_energy [DecidableEq Col] {proj : Matrix Col Col ℝ} (symm : projᵀ = proj)
    (idem : proj * proj = proj) (point : Matrix Row Col ℝ) (selected : Finset Col)
    (fixed : ∀ idx ∈ selected, proj *ᵥ Pi.single idx 1 = Pi.single idx 1) :
    (∑ idx ∈ selected, point.col idx ⬝ᵥ (A coeff ridge point *ᵥ point.col idx)) ≤
      energy coeff ridge proj point := by
  apply large_r_energy_of_cols coeff hridge symm idem point selected
  intro idx hidx
  rw [← mulVec_single_one, ← mulVec_single_one, ← mulVec_mulVec, fixed idx hidx]

end Testing

section PolynomialTest

omit hridge in
theorem hasDerivAt_positivePower {degree : ℕ} (hdeg : 2 ≤ degree) (val : ℝ) :
    HasDerivAt (fun arg : ℝ => max arg 0 ^ degree)
      ((degree : ℝ) * max val 0 ^ (degree - 1)) val := by
  have hne : degree - 1 ≠ 0 := by omega
  have hpos : degree ≠ 0 := by omega
  rcases lt_trichotomy val 0 with hneg | rfl | hgt
  · rw [max_eq_right hneg.le, zero_pow hne, mul_zero]
    apply (hasDerivAt_const val (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hneg] with arg harg
    rw [max_eq_right (le_of_lt harg), zero_pow hpos]
  · have hleft : HasDerivWithinAt (fun arg : ℝ => max arg 0 ^ degree) 0 (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      intro arg harg
      rw [max_eq_right harg, zero_pow hpos]
    have hright : HasDerivWithinAt (fun arg : ℝ => max arg 0 ^ degree) 0 (Set.Ici 0) 0 := by
      have hp := hasDerivAt_pow degree (0 : ℝ)
      rw [zero_pow hne, mul_zero] at hp
      apply hp.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      intro arg harg
      rw [max_eq_left harg]
    simpa only [max_self, zero_pow hne, mul_zero, Set.Iic_union_Ici, hasDerivWithinAt_univ]
      using hleft.union hright
  · rw [max_eq_left hgt.le]
    apply (hasDerivAt_pow degree val).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hgt] with arg harg
    rw [max_eq_left (le_of_lt harg)]

variable (slack : ℝ) (proj : Matrix Col Col ℝ)

def weight (coeff : Matrix Col Aux ℝ) (ridge slack : ℝ) (proj : Matrix Col Col ℝ)
    (degree : ℕ) (sample : Row × Col → ℝ) :=
  max (gap coeff ridge slack proj (toMatrix sample)) 0 ^ degree

theorem variation_weight {degree : ℕ} (hdeg : 2 ≤ degree)
    (sample direction : Row × Col → ℝ) :
    HasVariation (weight coeff ridge slack proj degree) sample direction
      (degree * weight coeff ridge slack proj (degree - 1) sample *
        fderiv ℝ (gap coeff ridge slack proj) (toMatrix sample) (toMatrix direction)) := by
  have hgap := (variation_gap coeff hridge slack proj (toMatrix sample) 0).differentiableAt
  have hpow := hasDerivAt_positivePower hdeg (gap coeff ridge slack proj (toMatrix sample))
  have hcomp := hpow.hasFDerivAt.comp sample
    (hgap.hasFDerivAt.comp sample toMatrix.hasFDerivAt)
  refine ⟨_, hcomp, ?_⟩
  exact mul_comm _ _

theorem hasFDerivAt_weight {degree : ℕ} (hdeg : 2 ≤ degree) (sample : Row × Col → ℝ) :
    HasFDerivAt (weight coeff ridge slack proj degree)
      (fderiv ℝ (weight coeff ridge slack proj degree) sample) sample :=
  (variation_weight coeff hridge slack proj hdeg sample 0).differentiableAt.hasFDerivAt

variable {proj slack}

theorem polynomial_test_pointwise [DecidableEq Col] (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj)
    (hslack : 0 ≤ slack) (width : proj.trace ≤ Fintype.card Row + slack)
    {degree : ℕ} (hdeg : 2 ≤ degree) (sample : Row × Col → ℝ) :
    (∑ coord, sampleDiagonal coeff ridge proj sample coord) *
        weight coeff ridge slack proj degree sample +
      fderiv ℝ (weight coeff ridge slack proj degree) sample (sampleField coeff ridge proj sample) ≤
    budget coeff ridge slack (toMatrix sample) * weight coeff ridge slack proj degree sample +
      12 * degree * (energy coeff ridge proj (toMatrix sample) -
        budget coeff ridge slack (toMatrix sample)) *
          weight coeff ridge slack proj (degree - 1) sample := by
  rw [← divergence_eq_sample_sum]
  erw [(variation_weight coeff hridge slack proj hdeg sample
    (sampleField coeff ridge proj sample)).fderiv_apply]
  have heq : toMatrix (sampleField coeff ridge proj sample) =
      V coeff ridge proj (toMatrix sample) := rfl
  rw [heq]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right (divergence_V_le coeff hridge fixes width _)
    exact pow_nonneg (le_max_right _ _) _
  · by_cases hgap : gap coeff ridge slack proj (toMatrix sample) ≤ 0
    · have hz : weight coeff ridge slack proj (degree - 1) sample = 0 := by
        rw [weight, max_eq_right hgap, zero_pow (show degree - 1 ≠ 0 by omega)]
      rw [hz, mul_zero, zero_mul, mul_zero]
    · unfold gap at hgap
      have hbound : fderiv ℝ (gap coeff ridge slack proj) (toMatrix sample)
          (V coeff ridge proj (toMatrix sample)) ≤ 12 *
          (energy coeff ridge proj (toMatrix sample) - budget coeff ridge slack (toMatrix sample)) := by
        linarith only [hgap, fderiv_gap_along_V_le coeff hridge hslack fixes symm idem (toMatrix sample)]
      refine (mul_le_mul_of_nonneg_left hbound
        (mul_nonneg (Nat.cast_nonneg degree) (pow_nonneg (le_max_right _ _) _))).trans_eq ?_
      unfold weight
      ring

end PolynomialTest

omit hridge

section Growth

omit [DecidableEq Row]

variable {Domain Out : Type} [NormedAddCommGroup Domain] [NormedAddCommGroup Out]

def Controlled (func : Domain → Out) : Prop :=
  Continuous func ∧ ∃ bound : ℝ, 0 ≤ bound ∧ ∃ degree : ℕ,
    ∀ input, ‖func input‖ ≤ bound * (1 + ‖input‖) ^ degree

namespace Controlled

variable {func other : Domain → Out}

theorem continuous (hyp : Controlled func) : Continuous func := hyp.1

theorem abs_bound {scalar : Domain → ℝ} (hyp : Controlled scalar) :
    ∃ bound : ℝ, ∃ degree : ℕ, ∀ input, |scalar input| ≤ bound * (1 + ‖input‖ ^ degree) := by
  obtain ⟨_, bound, hb, degree, hbound⟩ := hyp
  refine ⟨bound * 2 ^ degree, degree, fun input => ?_⟩
  rw [← Real.norm_eq_abs, mul_assoc]
  refine (hbound input).trans (mul_le_mul_of_nonneg_left ?_ hb)
  by_cases hnorm : ‖input‖ ≤ 1
  · apply le_trans (b := (2 : ℝ) ^ degree)
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · exact le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg (norm_nonneg input)])
  · apply le_trans (b := (2 * ‖input‖) ^ degree)
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem const (fixed : Out) : Controlled (fun _ : Domain => fixed) :=
  ⟨continuous_const, ‖fixed‖, norm_nonneg _, 0, fun _ => by simp⟩

theorem ident : Controlled (fun input : Domain => input) :=
  ⟨continuous_id, 1, zero_le_one, 1, fun input => by simp⟩

theorem linear [NormedSpace ℝ Out] {Dest : Type} [NormedAddCommGroup Dest]
    [NormedSpace ℝ Dest] (hyp : Controlled func) (op : Out →L[ℝ] Dest) :
    Controlled (fun input => op (func input)) := by
  obtain ⟨hc, bound, hb, degree, hbound⟩ := hyp
  refine ⟨op.continuous.comp hc, ‖op‖ * bound, mul_nonneg (norm_nonneg _) hb, degree, ?_⟩
  intro input
  rw [mul_assoc]
  exact (op.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _))

theorem plusBound (hf : Controlled func) (hg : Controlled other)
    {result : Domain → Out} (cont : Continuous result)
    (le : ∀ input, ‖result input‖ ≤ ‖func input‖ + ‖other input‖) :
    Controlled result := by
  obtain ⟨_, first, hp, deg, hf⟩ := hf
  obtain ⟨_, second, hq, exp, hg⟩ := hg
  refine ⟨cont, first + second, add_nonneg hp hq, deg + exp, fun input => ?_⟩
  rw [add_mul]
  have hone : 1 ≤ 1 + ‖input‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact (le input).trans (add_le_add
    ((hf input).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega)) hp))
    ((hg input).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega)) hq)))

theorem add (hf : Controlled func) (hg : Controlled other) :
    Controlled (fun input => func input + other input) :=
  hf.plusBound hg (hf.continuous.add hg.continuous) (fun _ => norm_add_le _ _)

theorem sub (hf : Controlled func) (hg : Controlled other) :
    Controlled (fun input => func input - other input) :=
  hf.plusBound hg (hf.continuous.sub hg.continuous) (fun _ => norm_sub_le _ _)

theorem prodBound {Second Dest : Type} [NormedAddCommGroup Second] [NormedAddCommGroup Dest]
    {right : Domain → Second} {result : Domain → Dest} (hf : Controlled func)
    (hg : Controlled right) (cont : Continuous result)
    (le : ∀ input, ‖result input‖ ≤ ‖func input‖ * ‖right input‖) : Controlled result := by
  obtain ⟨_, first, hp, deg, hf⟩ := hf
  obtain ⟨_, second, hq, exp, hg⟩ := hg
  refine ⟨cont, first * second, mul_nonneg hp hq, deg + exp, fun input => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact (le input).trans (mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity))

theorem mul {first second : Domain → ℝ} (hf : Controlled first) (hg : Controlled second) :
    Controlled (fun input => first input * second input) :=
  hf.prodBound hg (hf.continuous.mul hg.continuous) (fun _ => (norm_mul _ _).le)

theorem pow {scalar : Domain → ℝ} (hyp : Controlled scalar) (degree : ℕ) :
    Controlled (fun input => scalar input ^ degree) := by
  induction degree with
  | zero => simpa only [pow_zero] using (const (Domain := Domain) (1 : ℝ))
  | succ degree ih => simpa only [pow_succ] using ih.mul hyp

theorem pos {scalar : Domain → ℝ} (hyp : Controlled scalar) :
    Controlled (fun input => max (scalar input) 0) := by
  obtain ⟨hc, bound, hb, degree, hbound⟩ := hyp
  refine ⟨hc.max continuous_const, bound, hb, degree, fun input => ?_⟩
  refine le_trans ?_ (hbound input)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem scale [NormedSpace ℝ Out] (hyp : Controlled func) (factor : ℝ) :
    Controlled (fun input => factor • func input) :=
  (const factor).prodBound hyp (continuous_const.smul hyp.continuous)
    (fun _ => (norm_smul _ _).le)

theorem mmul {left : Domain → Matrix Row Col ℝ} {right : Domain → Matrix Col Aux ℝ}
    (hl : Controlled left) (hr : Controlled right) :
    Controlled (fun input => left input * right input) :=
  hl.prodBound hr (hl.continuous.matrix_mul hr.continuous) (fun _ => frobenius_norm_mul _ _)

theorem transpose {mat : Domain → Matrix Row Col ℝ} (hyp : Controlled mat) :
    Controlled (fun input => (mat input)ᵀ) :=
  hyp.linear (transposeLinearEquiv Row Col ℝ ℝ).toLinearMap.toContinuousLinearMap

theorem tr {mat : Domain → Matrix Row Row ℝ} (hyp : Controlled mat) :
    Controlled (fun input => (mat input).trace) :=
  hyp.linear (traceLinearMap Row ℝ ℝ).toContinuousLinearMap

theorem entry {mat : Domain → Matrix Row Col ℝ} (hyp : Controlled mat) (row : Row) (col : Col) :
    Controlled (fun input => mat input row col) :=
  hyp.linear (entryLinearMap ℝ ℝ row col).toContinuousLinearMap

end Controlled

end Growth

omit [DecidableEq Row] in
theorem controlled_toMatrix :
    Controlled (toMatrix : (Row × Col → ℝ) → Matrix Row Col ℝ) :=
  (Controlled.ident (Domain := Row × Col → ℝ)).linear (toMatrix (Row := Row) (Col := Col))

include hridge

theorem u_le_card (point : Matrix Row Col ℝ) :
    u coeff ridge point ≤ Fintype.card Row := by
  have htr := (one_sub_A_posSemidef coeff hridge point).trace_nonneg
  rw [trace_sub, trace_one] at htr
  exact sub_nonneg.mp htr

theorem norm_A_le (point : Matrix Row Col ℝ) :
    ‖A coeff ridge point‖ ≤ Real.sqrt (Fintype.card Row) := by
  have htr := (A_sub_sq_posSemidef coeff hridge point).trace_nonneg
  rw [trace_sub, sq] at htr
  have hbound : (A coeff ridge point * (A coeff ridge point)ᵀ).trace ≤ Fintype.card Row := by
    rw [A_transpose coeff hridge]
    exact (sub_nonneg.mp htr).trans (u_le_card coeff hridge point)
  rw [trace_mul_transpose] at hbound
  simp only [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [sq]
  exact Real.sqrt_le_sqrt hbound

theorem controlled_A :
    Controlled (fun sample : Row × Col → ℝ => A coeff ridge (toMatrix sample)) := by
  have hd : Differentiable ℝ (A coeff ridge : Matrix Row Col ℝ → Matrix Row Row ℝ) :=
    fun point => (variation_A coeff hridge point 0).differentiableAt
  refine ⟨hd.continuous.comp toMatrix.continuous, Real.sqrt (Fintype.card Row),
    Real.sqrt_nonneg _, 0, fun sample => ?_⟩
  rw [pow_zero, mul_one]
  exact norm_A_le coeff hridge _

theorem controlled_V (proj : Matrix Col Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ => V coeff ridge proj (toMatrix sample)) :=
  ((controlled_A coeff hridge).mmul controlled_toMatrix).mmul (.const proj)

theorem controlled_energy (proj : Matrix Col Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ => energy coeff ridge proj (toMatrix sample)) :=
  ((controlled_V coeff hridge proj).mmul controlled_toMatrix.transpose).tr

theorem controlled_budget (slack : ℝ) :
    Controlled (fun sample : Row × Col → ℝ => budget coeff ridge slack (toMatrix sample)) := by
  have hu := (controlled_A (Row := Row) coeff hridge).tr
  exact (hu.pow 2).add ((Controlled.const slack).mul hu)

theorem controlled_gap (slack : ℝ) (proj : Matrix Col Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ => gap coeff ridge slack proj (toMatrix sample)) :=
  (controlled_energy coeff hridge proj).sub
    ((Controlled.const 2).mul (controlled_budget coeff hridge slack))

theorem controlled_weight (slack : ℝ) (proj : Matrix Col Col ℝ) (degree : ℕ) :
    Controlled (weight (Row := Row) coeff ridge slack proj degree) :=
  (controlled_gap coeff hridge slack proj).pos.pow degree

theorem controlled_fderiv_A (delta : Matrix Row Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ =>
      fderiv ℝ (A coeff ridge) (toMatrix sample) delta) := by
  simp_rw [fderiv_A coeff hridge]
  have hA := controlled_A (Row := Row) coeff hridge
  have hpoint := controlled_toMatrix (Row := Row) (Col := Col)
  have first := (Controlled.const (delta * covariance coeff)).mmul hpoint.transpose
  have second := (hpoint.mmul (.const (covariance coeff))).mmul (.const deltaᵀ)
  exact ((hA.mmul (first.add second)).mmul hA).scale _

theorem controlled_fderiv_V (proj : Matrix Col Col ℝ) (delta : Matrix Row Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ =>
      fderiv ℝ (V coeff ridge proj) (toMatrix sample) delta) := by
  have eq (point : Matrix Row Col ℝ) : fderiv ℝ (V coeff ridge proj) point delta =
      A coeff ridge point * delta * proj +
        fderiv ℝ (A coeff ridge) point delta * point * proj :=
    (variation_V coeff hridge proj point delta).fderiv_apply
  simp_rw [eq]
  exact (((controlled_A coeff hridge).mmul (.const delta)).mmul (.const proj)).add
    (((controlled_fderiv_A coeff hridge delta).mmul controlled_toMatrix).mmul (.const proj))

theorem controlled_fderiv_energy (proj : Matrix Col Col ℝ) (delta : Matrix Row Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ =>
      fderiv ℝ (energy coeff ridge proj) (toMatrix sample) delta) := by
  have eq (point : Matrix Row Col ℝ) : fderiv ℝ (energy coeff ridge proj) point delta =
      (V coeff ridge proj point * deltaᵀ +
        fderiv ℝ (V coeff ridge proj) point delta * pointᵀ).trace := by
    erw [(variation_V coeff hridge proj point delta).fderiv_apply]
    exact (variation_energy coeff hridge proj point delta).fderiv_apply
  simp_rw [eq]
  exact (((controlled_V coeff hridge proj).mmul (.const deltaᵀ)).add
    ((controlled_fderiv_V coeff hridge proj delta).mmul controlled_toMatrix.transpose)).tr

theorem controlled_fderiv_budget (slack : ℝ) (delta : Matrix Row Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ =>
      fderiv ℝ (budget coeff ridge slack) (toMatrix sample) delta) := by
  have eq (point : Matrix Row Col ℝ) : fderiv ℝ (budget coeff ridge slack) point delta =
      (2 * u coeff ridge point + slack) * (fderiv ℝ (A coeff ridge) point delta).trace := by
    erw [(variation_budget coeff hridge slack point delta).fderiv_apply,
      (variation_u coeff hridge point delta).fderiv_apply]
  simp_rw [eq]
  exact (((Controlled.const 2).mul (controlled_A coeff hridge).tr).add (.const slack)).mul
    (controlled_fderiv_A coeff hridge delta).tr

theorem controlled_fderiv_gap (slack : ℝ) (proj : Matrix Col Col ℝ) (delta : Matrix Row Col ℝ) :
    Controlled (fun sample : Row × Col → ℝ =>
      fderiv ℝ (gap coeff ridge slack proj) (toMatrix sample) delta) := by
  have eq (point : Matrix Row Col ℝ) : fderiv ℝ (gap coeff ridge slack proj) point delta =
      fderiv ℝ (energy coeff ridge proj) point delta -
        2 * fderiv ℝ (budget coeff ridge slack) point delta :=
    (variation_gap coeff hridge slack proj point delta).fderiv_apply
  simp_rw [eq]
  exact (controlled_fderiv_energy coeff hridge proj delta).sub
    ((Controlled.const 2).mul (controlled_fderiv_budget coeff hridge slack delta))

theorem controlled_fderiv_weight (slack : ℝ) (proj : Matrix Col Col ℝ) {degree : ℕ}
    (hdeg : 2 ≤ degree) (direction : Row × Col → ℝ) :
    Controlled (fun sample => fderiv ℝ (weight coeff ridge slack proj degree) sample direction) := by
  simp_rw [(variation_weight coeff hridge slack proj hdeg _ direction).fderiv_apply]
  exact ((Controlled.const _).mul (controlled_weight coeff hridge slack proj (degree - 1))).mul
    (controlled_fderiv_gap coeff hridge slack proj (toMatrix direction))

theorem controlled_sampleField (proj : Matrix Col Col ℝ) (coord : Row × Col) :
    Controlled (fun sample => sampleField coeff ridge proj sample coord) :=
  (controlled_V coeff hridge proj).entry coord.1 coord.2

theorem controlled_sampleDiagonal [DecidableEq Col] (proj : Matrix Col Col ℝ) (coord : Row × Col) :
    Controlled (fun sample => sampleDiagonal coeff ridge proj sample coord) :=
  (controlled_fderiv_V coeff hridge proj (single coord.1 coord.2 1)).entry coord.1 coord.2

theorem controlled_weightedField (slack : ℝ) (proj : Matrix Col Col ℝ) (degree : ℕ)
    (coord : Row × Col) :
    Controlled (fun sample => sampleField coeff ridge proj sample coord *
      weight coeff ridge slack proj degree sample) :=
  (controlled_sampleField coeff hridge proj coord).mul
    (controlled_weight coeff hridge slack proj degree)

theorem controlled_weightedDiagonal [DecidableEq Col] (slack : ℝ) (proj : Matrix Col Col ℝ)
    {degree : ℕ} (hdeg : 2 ≤ degree) (coord : Row × Col) :
    Controlled (fun sample =>
      sampleDiagonal coeff ridge proj sample coord * weight coeff ridge slack proj degree sample +
        sampleField coeff ridge proj sample coord *
          fderiv ℝ (weight coeff ridge slack proj degree) sample (Pi.single coord 1)) :=
  ((controlled_sampleDiagonal coeff hridge proj coord).mul
    (controlled_weight coeff hridge slack proj degree)).add
      ((controlled_sampleField coeff hridge proj coord).mul
        (controlled_fderiv_weight coeff hridge slack proj hdeg (Pi.single coord 1)))

theorem controlled_sample_mul_weightedField (slack : ℝ) (proj : Matrix Col Col ℝ) (degree : ℕ)
    (coord : Row × Col) :
    Controlled (fun sample : Row × Col → ℝ => sample coord *
      (sampleField coeff ridge proj sample coord * weight coeff ridge slack proj degree sample)) :=
  (controlled_toMatrix.entry coord.1 coord.2).mul
    (controlled_weightedField coeff hridge slack proj degree coord)

theorem controlled_moment (slack : ℝ) (proj : Matrix Col Col ℝ) (degree : ℕ) :
    Controlled (fun sample : Row × Col → ℝ =>
      (energy coeff ridge proj (toMatrix sample) - budget coeff ridge slack (toMatrix sample)) *
        weight coeff ridge slack proj degree sample) :=
  ((controlled_energy coeff hridge proj).sub (controlled_budget coeff hridge slack)).mul
    (controlled_weight coeff hridge slack proj degree)

theorem budget_nonneg {slack : ℝ} (hslack : 0 ≤ slack) (point : Matrix Row Col ℝ) :
    0 ≤ budget coeff ridge slack point :=
  add_nonneg (sq_nonneg _) (mul_nonneg hslack (u_nonneg coeff hridge point))

theorem moment_nonneg {slack : ℝ} (hslack : 0 ≤ slack) (proj : Matrix Col Col ℝ)
    {degree : ℕ} (hdeg : 0 < degree) (sample : Row × Col → ℝ) :
    0 ≤ (energy coeff ridge proj (toMatrix sample) - budget coeff ridge slack (toMatrix sample)) *
      weight coeff ridge slack proj degree sample := by
  rw [weight]
  by_cases hgap : gap coeff ridge slack proj (toMatrix sample) ≤ 0
  · rw [max_eq_right hgap, zero_pow hdeg.ne', mul_zero]
  · apply mul_nonneg _ (pow_nonneg (le_max_right _ _) _)
    unfold gap at hgap
    linarith only [hgap, budget_nonneg coeff hridge hslack (toMatrix sample)]

theorem moment_one_le [DecidableEq Col] {slack : ℝ} (hslack : 0 ≤ slack)
    {proj : Matrix Col Col ℝ} (symm : projᵀ = proj) (idem : proj * proj = proj)
    (sample : Row × Col → ℝ) :
    (energy coeff ridge proj (toMatrix sample) - budget coeff ridge slack (toMatrix sample)) *
        weight coeff ridge slack proj 1 sample ≤
      (∑ coord, sample coord ^ 2) ^ 2 := by
  have hb := budget_nonneg coeff hridge hslack (toMatrix sample)
  have he := energy_nonneg coeff hridge symm idem (toMatrix sample)
  have hbound := energy_le_sum_sq coeff hridge symm idem (toMatrix sample)
  rw [weight, pow_one, gap, Fintype.sum_prod_type, sq]
  apply mul_le_mul _ _ (le_max_right _ _) (he.trans hbound)
  · exact (sub_le_self _ hb).trans hbound
  · exact max_le ((sub_le_self _ (by positivity)).trans hbound) (he.trans hbound)

theorem record_energy_gt [DecidableEq Col] {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj) (point : Matrix Row Col ℝ)
    {cost level slack threshold : ℝ} (hcost : (∑ row, ∑ col, coeff row col ^ 2) ≤ cost)
    (positive : 0 < cost) (reg : ridge = level / cost) (hslack : 0 < slack)
    (hcount : u coeff ridge point ≤ 16 * slack)
    (hdim : 64 * level ≤ (Fintype.card Row : ℝ) / 2)
    (hsize : 38400 * level * cost ^ 2 < (Fintype.card Row : ℝ) ^ 2)
    (hthreshold : 256 * 600 < threshold)
    (large : 4 * level ≤ slack → ∃ selected : Finset Col,
      (∀ idx ∈ selected, proj *ᵥ Pi.single idx 1 = Pi.single idx 1) ∧
      threshold * slack ^ 2 / 256 ≤
        ∑ idx ∈ selected, point.col idx ⬝ᵥ (A coeff ridge point *ᵥ point.col idx)) :
    600 * slack ^ 2 < energy coeff ridge proj point := by
  rcases le_or_gt (4 * level) slack with hlarge | hsmall
  · obtain ⟨selected, hfixed, hmass⟩ := large hlarge
    refine lt_of_lt_of_le ?_ (hmass.trans
      (large_r_energy coeff hridge symm idem point selected hfixed))
    linarith only [mul_lt_mul_of_pos_right hthreshold (pow_pos hslack 2)]
  · by_contra! he
    exact hsize.not_ge (small_r_dimension_bound coeff hridge fixes symm idem point hcost positive
      reg hslack.le hsmall.le (by linarith only [hdim, hcount, hsmall]) he)

end CubeRadius.Field
end
