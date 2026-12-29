module

public import CubeRadius.Defect
public import CubeRadius.Frame
import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
noncomputable section
open Matrix
open scoped MatrixOrder

namespace CubeRadius.Upper

open Scales

variable {dim : ℕ}

def ellipsoidWeight (idx : Fin dim) : ℝ :=
  min 1 (k dim * L dim / ((idx.val : ℝ) + 1))

def ellipsoidPart (rot : Square dim) : Square dim :=
  rot * diagonal ellipsoidWeight * rotᵀ

theorem ellipsoidWeight_pos (hr : Regime dim) (idx : Fin dim) :
    0 < ellipsoidWeight idx := by
  have hk := k_pos hr.dim
  have hlog := L_pos hr.dim
  unfold ellipsoidWeight
  positivity

theorem ellipsoidWeight_le (idx : Fin dim) : ellipsoidWeight idx ≤ 1 :=
  min_le_left _ _

theorem ellipsoidWeight_inv_le (hr : Regime dim) (idx : Fin dim) :
    (ellipsoidWeight idx)⁻¹ ≤ 1 + ((idx.val : ℝ) + 1) / (k dim * L dim) := by
  have hk := k_pos hr.dim
  have hlog := L_pos hr.dim
  unfold ellipsoidWeight
  rcases le_total 1 (k dim * L dim / ((idx.val : ℝ) + 1)) with hle | hle
  · rw [min_eq_left hle, inv_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right hle, inv_div]
    exact le_add_of_nonneg_left zero_le_one

theorem ellipsoidWeight_sum (hr : Regime dim) :
    ∑ idx : Fin dim, ellipsoidWeight idx ≤ 2 * k dim * L dim ^ 2 := by
  have hk := k_pos hr.dim
  have hlog := L_pos hr.dim
  have hharm : ∑ idx : Fin dim, ((idx.val : ℝ) + 1)⁻¹ ≤ 1 + L dim := by
    rw [Fin.sum_univ_eq_sum_range (fun idx => ((idx : ℝ) + 1)⁻¹)]
    simpa [harmonic, L] using harmonic_le_one_add_log dim
  calc
    _ ≤ ∑ idx : Fin dim, k dim * L dim / ((idx.val : ℝ) + 1) :=
      Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ = k dim * L dim * ∑ idx : Fin dim, ((idx.val : ℝ) + 1)⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ k dim * L dim * (2 * L dim) :=
      mul_le_mul_of_nonneg_left (hharm.trans (by linarith only [hr.log])) (by positivity)
    _ = _ := by ring

variable {rot : Square dim}

theorem ellipsoidPart_posDef (hr : Regime dim) (hrot : rotᵀ * rot = 1) :
    (ellipsoidPart rot).PosDef := by
  have hinj : Function.LeftInverse rotᵀ.vecMul rot.vecMul := by
    intro vec
    change vec ᵥ* rot ᵥ* rotᵀ = vec
    rw [Matrix.vecMul_vecMul, mul_eq_one_comm.mp hrot, Matrix.vecMul_one]
  rw [ellipsoidPart, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.diagonal (ellipsoidWeight_pos hr)).mul_mul_conjTranspose_same
    hinj.injective

theorem ellipsoidPart_le_one (hrot : rotᵀ * rot = 1) :
    ellipsoidPart rot ≤ 1 := by
  have hdiag : (diagonal (fun idx : Fin dim => 1 - ellipsoidWeight idx)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun idx => sub_nonneg.mpr (ellipsoidWeight_le idx)
  have hpos := hdiag.mul_mul_conjTranspose_same rot
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.diagonal_sub,
    Matrix.diagonal_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    mul_eq_one_comm.mp hrot] at hpos
  exact Matrix.le_iff.mpr hpos

theorem ellipsoidPart_trace (hr : Regime dim) (hrot : rotᵀ * rot = 1) :
    (ellipsoidPart rot).trace ≤ 2 * k dim * L dim ^ 2 := by
  rw [ellipsoidPart, Matrix.trace_mul_cycle, hrot, Matrix.one_mul, Matrix.trace_diagonal]
  exact ellipsoidWeight_sum hr

theorem ellipsoidPart_inv (hr : Regime dim) (hrot : rotᵀ * rot = 1) :
    (ellipsoidPart rot)⁻¹ = rot * diagonal (fun idx => (ellipsoidWeight idx)⁻¹) * rotᵀ := by
  apply Matrix.inv_eq_right_inv
  have hdiag : diagonal (ellipsoidWeight (dim := dim)) *
      diagonal (fun idx => (ellipsoidWeight idx)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (ellipsoidWeight_pos hr _).ne', Matrix.diagonal_one]
  rw [ellipsoidPart, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ rotᵀ rot,
    hrot, Matrix.mul_one, Matrix.mul_assoc rot, hdiag, Matrix.mul_one, mul_eq_one_comm.mp hrot]

theorem ellipsoidPart_quad (hr : Regime dim) (hrot : rotᵀ * rot = 1) (vec : Vec dim) :
    vec ⬝ᵥ ((ellipsoidPart rot)⁻¹ *ᵥ vec) =
      ∑ idx, (ellipsoidWeight idx)⁻¹ * ((rotᵀ *ᵥ vec) idx) ^ 2 := by
  rw [ellipsoidPart_inv hr hrot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

theorem ellipsoidPart_quad_le (hr : Regime dim) (hrot : rotᵀ * rot = 1) (vec : Vec dim) :
    vec ⬝ᵥ ((ellipsoidPart rot)⁻¹ *ᵥ vec) ≤ euclidean vec ^ 2 +
      (∑ idx : Fin dim, ((idx.val : ℝ) + 1) * ((rotᵀ *ᵥ vec) idx) ^ 2) / (k dim * L dim) := by
  have hnorm : euclidean vec ^ 2 = ∑ idx, ((rotᵀ *ᵥ vec) idx) ^ 2 := by
    rw [← euclidean_sq, euclidean_sq_dot, euclidean_sq_dot, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp hrot, Matrix.one_mulVec]
  rw [ellipsoidPart_quad hr hrot, hnorm, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun idx _ =>
    (mul_le_mul_of_nonneg_right (ellipsoidWeight_inv_le hr idx) (sq_nonneg _)).trans ?_
  rw [add_mul, one_mul, div_mul_eq_mul_div]

theorem ellipsoidPart_radius (hr : Regime dim) (hrot : rotᵀ * rot = 1)
    {vec : Vec dim} (hnorm : euclidean vec ≤ R dim)
    (hwidth : ∑ idx : Fin dim, ((idx.val : ℝ) + 1) * ((rotᵀ *ᵥ vec) idx) ^ 2 ≤
      10 * (dim : ℝ) ^ 2 * Real.log dim) :
    vec ⬝ᵥ ((ellipsoidPart rot)⁻¹ *ᵥ vec) ≤ 11 * R dim ^ 2 := by
  have hk := k_pos hr.dim
  have hlog := L_pos hr.dim
  have hscale : k dim * R dim ^ 2 = (dim : ℝ) ^ 2 := by
    rw [R_eq_scale hr.dim, k_mul_scale_sq hr.dim]
  have hnormsq := pow_le_pow_left₀ ((admissible_euclidean dim).2.1 vec) hnorm 2
  have hweighted := div_le_div_of_nonneg_right hwidth (mul_pos hk hlog).le
  refine (ellipsoidPart_quad_le hr hrot vec).trans ?_
  refine (add_le_add hnormsq hweighted).trans (le_of_eq ?_)
  change R dim ^ 2 + 10 * (dim : ℝ) ^ 2 * L dim / (k dim * L dim) = _
  rw [← hscale]
  field_simp
  ring

theorem euclidean_inv_sq {root : Square dim} (hroot : root.PosDef) (vec : Vec dim) :
    euclidean (root⁻¹ *ᵥ vec) ^ 2 = vec ⬝ᵥ ((root * root)⁻¹ *ᵥ vec) := by
  have hsym : root⁻¹ᵀ = root⁻¹ := by simpa using hroot.inv.isHermitian.eq
  rw [euclidean_sq_dot, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec vec, ← Matrix.mulVec_transpose, hsym]

theorem euclidean_inv_sq_le {root part : Square dim} (hroot : root.PosDef)
    (hpart : part.PosDef) (hle : part ≤ root * root) (vec : Vec dim) :
    euclidean (root⁻¹ *ᵥ vec) ^ 2 ≤ vec ⬝ᵥ (part⁻¹ *ᵥ vec) := by
  have hsquare : (root * root).PosDef := by
    simpa only [hroot.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self root hroot.mulVec_injective
  have hquad := (posDef_inv_antitone hpart hsquare (Matrix.le_iff.mp hle)).dotProduct_mulVec_nonneg vec
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hquad
  rw [euclidean_inv_sq hroot]
  exact hquad

theorem exists_posDef_root {mat : Square dim} (hpos : mat.PosDef) :
    ∃ root : Square dim, root.PosDef ∧ root * root = mat := by
  have hsq : CFC.sqrt mat * CFC.sqrt mat = mat := by
    rw [← sq, CFC.sq_sqrt _ hpos.posSemidef.nonneg]
  refine ⟨CFC.sqrt mat, (CFC.sqrt_nonneg mat).posSemidef.posDef_iff_isUnit.mpr ?_, hsq⟩
  exact isUnit_of_mul_isUnit_left (hsq.symm ▸ hpos.isUnit :
    IsUnit (CFC.sqrt mat * CFC.sqrt mat))

variable {body : Set (Vec dim)}

theorem exists_ellipsoid_of_rot (hr : Regime dim)
    {defect : Square dim} (hpos : defect.PosSemidef) (hupper : defect ≤ 1)
    (htrace : defect.trace ≤ k dim)
    (hnorm : ∀ vec ∈ body, euclidean vec ≤ R dim)
    (hrot : rotᵀ * rot = 1)
    (hwidth : ∀ vec ∈ body, ∑ idx : Fin dim, ((idx.val : ℝ) + 1) * ((rotᵀ *ᵥ vec) idx) ^ 2 ≤
      10 * (dim : ℝ) ^ 2 * Real.log dim) :
    ∃ root : Square dim, root.PosDef ∧ root * root ≤ (2 : ℝ) • (1 : Square dim) ∧
      fsq root ≤ 10 * k dim * L dim ^ 2 ∧ defect ≤ root * root ∧
      ∀ vec ∈ body, euclidean (root⁻¹ *ᵥ vec) ≤ 4 * R dim := by
  have hpart := ellipsoidPart_posDef hr hrot
  obtain ⟨root, hroot, heq⟩ := exists_posDef_root (Matrix.PosDef.posSemidef_add hpos hpart)
  refine ⟨root, hroot, ?_, ?_, ?_, ?_⟩
  · rw [heq, two_smul]
    exact add_le_add hupper (ellipsoidPart_le_one hrot)
  · have hsym : rootᵀ = root := by simpa using hroot.isHermitian.eq
    rw [fsq_eq_trace, hsym, heq, Matrix.trace_add]
    have hmul : k dim ≤ k dim * L dim ^ 2 :=
      le_mul_of_one_le_right (k_pos hr.dim).le (one_le_pow₀ hr.log)
    linarith only [htrace, ellipsoidPart_trace hr hrot, hmul, k_pos hr.dim]
  · rw [heq]
    exact le_add_of_nonneg_right hpart.posSemidef.nonneg
  · intro vec hmem
    have hle : ellipsoidPart rot ≤ root * root := by
      rw [heq]
      exact le_add_of_nonneg_left hpos.nonneg
    have hrad : 0 < R dim := by rw [R_eq_scale hr.dim]; exact scale_positive hr.dim
    apply le_of_sq_le_sq _ (by positivity)
    refine (euclidean_inv_sq_le hroot hpart hle vec).trans
      ((ellipsoidPart_radius hr hrot (hnorm vec hmem) (hwidth vec hmem)).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem exists_ellipsoid {Gen : Type*} [Fintype Gen] (hr : Regime dim)
    {block : Matrix (Fin dim) Gen ℝ} (hupper : block * blockᵀ ≤ 1)
    (htrace : (block * blockᵀ).trace ≤ k dim)
    (hnorm : ∀ vec ∈ body, euclidean vec ≤ R dim)
    (hgreedy : ∃ rot : Square dim, rotᵀ * rot = 1 ∧
      ∀ vec ∈ body, ∑ idx : Fin dim, ((idx.val : ℝ) + 1) * ((rotᵀ *ᵥ vec) idx) ^ 2 ≤
        10 * (dim : ℝ) ^ 2 * Real.log dim) :
    ∃ root : Square dim, root.PosDef ∧ root * root ≤ (2 : ℝ) • (1 : Square dim) ∧
      fsq root ≤ 10 * k dim * L dim ^ 2 ∧ block * blockᵀ ≤ root * root ∧
      ∀ vec ∈ body, euclidean (root⁻¹ *ᵥ vec) ≤ 4 * R dim := by
  obtain ⟨rotation, hrot, hwidth⟩ := hgreedy
  have hpos : (block * blockᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _
  exact exists_ellipsoid_of_rot hr hpos hupper htrace hnorm hrot hwidth

end CubeRadius.Upper
end
