module

public import CubeRadius.Normalize
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace CubeRadius.Deletion

variable {Rows Cols Groups : Type*} [Fintype Rows] [Fintype Cols] [Fintype Groups]

theorem gram_form (mat : Matrix Rows Cols ℝ) (vec : Cols → ℝ) :
    vec ⬝ᵥ (matᵀ * mat) *ᵥ vec = ∑ idx, (mat *ᵥ vec) idx ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

variable [DecidableEq Cols]

theorem orthogonal_norm {rot : Matrix Rows Cols ℝ} (hrot : rotᵀ * rot = 1) (vec : Cols → ℝ) :
    (∑ idx, (rot *ᵥ vec) idx ^ 2) = ∑ idx, vec idx ^ 2 := by
  rw [← gram_form, hrot, one_mulVec]
  simp only [dotProduct, sq]

theorem projection_contracts {proj : Matrix Cols Cols ℝ} (hproj : IsOrthogonalProjection proj)
    (vec : Cols → ℝ) : (∑ idx, (proj *ᵥ vec) idx ^ 2) ≤ ∑ idx, vec idx ^ 2 := by
  have hpos := Finset.sum_nonneg
    (s := Finset.univ) (fun idx _ => sq_nonneg (((1 - proj) *ᵥ vec) idx))
  rw [← gram_form, hproj.complement.symmetric, hproj.complement.idempotent, sub_mulVec,
    one_mulVec, dotProduct_sub] at hpos
  rw [← gram_form, hproj.symmetric, hproj.idempotent]
  simpa only [dotProduct, sq] using sub_nonneg.mp hpos

theorem diagonalize_gram (mat : Matrix Rows Cols ℝ) :
    ∃ (rot : Matrix Cols Cols ℝ) (eig : Cols → ℝ),
      rotᵀ * rot = 1 ∧ rot * rotᵀ = 1 ∧
      rotᵀ * (matᵀ * mat) * rot = diagonal eig := by
  have hgram : (matᵀ * mat).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  refine ⟨hgram.eigenvectorUnitary, hgram.eigenvalues, ?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hgram.eigenvectorUnitary
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hgram.eigenvectorUnitary
  · have hdiag := hgram.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hdiag
    exact hdiag

omit [DecidableEq Cols] in
theorem quadratic_rotated (mat : Matrix Cols Cols ℝ) (rot : Matrix Cols Cols ℝ)
    (vec : Cols → ℝ) :
    vec ⬝ᵥ (rotᵀ * mat * rot) *ᵥ vec =
      (rot *ᵥ vec) ⬝ᵥ mat *ᵥ (rot *ᵥ vec) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

omit [DecidableEq Cols] in
theorem diagonal_entry (mat rot : Matrix Cols Cols ℝ) (idx : Cols) :
    (rotᵀ * mat * rot) idx idx = rot.col idx ⬝ᵥ mat *ᵥ rot.col idx := by
  rw [Matrix.mul_assoc]
  rfl

theorem orthogonal_col {rot : Matrix Cols Cols ℝ} (hrot : rotᵀ * rot = 1) (idx : Cols) :
    ∑ row, rot.col idx row ^ 2 = 1 := by
  simpa only [Matrix.mul_apply, transpose_apply, col_apply, sq, one_apply_eq] using
    congrArg (fun mat : Matrix Cols Cols ℝ => mat idx idx) hrot

def badSet (eig : Cols → ℝ) (cut : ℝ) : Finset Cols :=
  Finset.univ.filter fun idx => cut < eig idx

def keep (eig : Cols → ℝ) (cut : ℝ) : Cols → ℝ :=
  fun idx => if cut < eig idx then 0 else 1

theorem cutoff_projection {rot : Matrix Cols Cols ℝ} (hrot : rotᵀ * rot = 1)
    (eig : Cols → ℝ) (cut : ℝ) :
    IsOrthogonalProjection (rot * diagonal (keep eig cut) * rotᵀ) := by
  constructor
  · rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  · have hidem : diagonal (keep eig cut) * diagonal (keep eig cut) = diagonal (keep eig cut) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext idx
      simp [keep, apply_ite (fun val : ℝ => val * val)]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc rotᵀ, ← Matrix.mul_assoc rotᵀ, hrot,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc rot, hidem]

theorem cutoff_rank {rot : Matrix Cols Cols ℝ} (hrot : rot * rotᵀ = 1)
    (eig : Cols → ℝ) (cut : ℝ) :
    (1 - rot * diagonal (keep eig cut) * rotᵀ).rank ≤ (badSet eig cut).card := by
  have heq : 1 - rot * diagonal (keep eig cut) * rotᵀ =
      rot * diagonal (fun idx => 1 - keep eig cut idx) * rotᵀ := by
    rw [← diagonal_sub (fun _ => 1) (keep eig cut), diagonal_one, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul, hrot]
  rw [heq]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal, Fintype.card_subtype]
  apply Finset.card_le_card
  intro idx hidx
  by_contra hnot
  simp [badSet] at hnot
  replace hidx := (Finset.mem_filter.mp hidx).2
  simp [keep, not_lt.mpr hnot] at hidx

theorem cutoff_bound (mat : Matrix Rows Cols ℝ) {rot : Matrix Cols Cols ℝ}
    {eig : Cols → ℝ} (hrot : rotᵀ * rot = 1) (hdiag : rotᵀ * (matᵀ * mat) * rot = diagonal eig)
    (cut : ℝ) (vec : Cols → ℝ) :
    let proj := rot * diagonal (keep eig cut) * rotᵀ
    (∑ idx, (mat *ᵥ (proj *ᵥ vec)) idx ^ 2) ≤ cut * ∑ idx, (proj *ᵥ vec) idx ^ 2 := by
  dsimp only
  let coord := diagonal (keep eig cut) *ᵥ (rotᵀ *ᵥ vec)
  have hproj : (rot * diagonal (keep eig cut) * rotᵀ) *ᵥ vec = rot *ᵥ coord := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [hproj, ← gram_form, ← quadratic_rotated, hdiag, orthogonal_norm hrot,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ => ?_
  rw [mulVec_diagonal]
  by_cases hbad : cut < eig idx
  · have hz : coord idx = 0 := by
      simp only [coord, mulVec_diagonal, keep, ite_eq_left hbad, zero_mul]
    rw [hz, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · rw [mul_left_comm, ← sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hbad) (sq_nonneg _)

theorem cutoff_count_mass (mat : Matrix Rows Cols ℝ) {rot : Matrix Cols Cols ℝ}
    {eig : Cols → ℝ} (hrot : rot * rotᵀ = 1) (hdiag : rotᵀ * (matᵀ * mat) * rot = diagonal eig)
    (cut : ℝ) :
    ((badSet eig cut).card : ℝ) * cut ≤ fsq mat := by
  have heig (idx : Cols) : 0 ≤ eig idx := by
    rw [← diagonal_apply_eq eig idx, ← hdiag, diagonal_entry, gram_form]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : fsq mat = ∑ idx, eig idx := by
    rw [← fsq_mul_of_mul_transpose_eq_one mat hrot, fsq_eq_trace_transpose_mul, transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc matᵀ, ← Matrix.mul_assoc, hdiag, trace_diagonal]
  rw [hmass]
  calc
    _ = ∑ _idx ∈ badSet eig cut, cut := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ idx ∈ badSet eig cut, eig idx :=
      Finset.sum_le_sum fun _ hidx => (Finset.mem_filter.mp hidx).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun idx _ _ => heig idx

theorem cutoff_count_error (mat : Matrix Rows Cols ℝ) {rot : Matrix Cols Cols ℝ}
    {eig : Cols → ℝ} (hleft : rotᵀ * rot = 1) (hright : rot * rotᵀ = 1)
    (hdiag : rotᵀ * (matᵀ * mat) * rot = diagonal eig)
    {center : Matrix Cols Cols ℝ} {level gap : ℝ}
    (hcenter : ∀ vec : Cols → ℝ, vec ⬝ᵥ center *ᵥ vec ≤ level * ∑ idx, vec idx ^ 2)
    (hgap : 0 ≤ gap) :
    ((badSet eig (level + gap)).card : ℝ) * gap ^ 2 ≤ fsq (matᵀ * mat - center) := by
  let err := rotᵀ * (matᵀ * mat - center) * rot
  have hmass : fsq err = fsq (matᵀ * mat - center) := by
    have htr : rotᵀᵀ * rotᵀ = 1 := by rw [transpose_transpose, hright]
    unfold err
    rw [fsq_mul_of_mul_transpose_eq_one _ hright,
      fsq_mul_of_transpose_mul_eq_one htr]
  rw [← hmass, fsq]
  calc
    _ = ∑ _idx ∈ badSet eig (level + gap), gap ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ idx ∈ badSet eig (level + gap), err idx idx ^ 2 := by
      apply Finset.sum_le_sum
      intro idx hidx
      have hbad := (Finset.mem_filter.mp hidx).2
      have hc := hcenter (rot.col idx)
      rw [orthogonal_col hleft, mul_one] at hc
      apply pow_le_pow_left₀ hgap
      unfold err
      rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.sub_apply, diagonal_apply_eq, diagonal_entry]
      linarith only [hc, hbad]
    _ ≤ ∑ idx, err idx idx ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum fun idx _ =>
      Finset.single_le_sum (fun other _ => sq_nonneg (err idx other)) (Finset.mem_univ idx)

theorem singular_cut (mat : Matrix Rows Cols ℝ) (cut : ℝ) :
    ∃ proj : Matrix Cols Cols ℝ, IsOrthogonalProjection proj ∧
      ((1 - proj).rank : ℝ) * cut ≤ fsq mat ∧
      ∀ vec : Cols → ℝ, (∑ idx, (mat *ᵥ (proj *ᵥ vec)) idx ^ 2) ≤
        cut * ∑ idx, (proj *ᵥ vec) idx ^ 2 := by
  obtain ⟨rot, eig, hleft, hright, hdiag⟩ := diagonalize_gram mat
  refine ⟨_, cutoff_projection hleft eig cut, ?_, cutoff_bound mat hleft hdiag cut⟩
  rcases le_total 0 cut with hc | hc
  · exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (cutoff_rank hright eig cut)) hc).trans
      (cutoff_count_mass mat hright hdiag cut)
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hc).trans (fsq_nonneg _)

theorem singular_truncation (mat : Matrix Rows Cols ℝ) :
    ∃ kept : Matrix Rows Cols ℝ,
      (∀ vec : Cols → ℝ, (∑ idx, (kept *ᵥ vec) idx ^ 2) ≤ (1 / 4 : ℝ) * ∑ idx, vec idx ^ 2) ∧
      ((mat - kept).rank : ℝ) ≤ 4 * fsq mat := by
  obtain ⟨proj, hproj, hrank, hnorm⟩ := singular_cut mat (1 / 4)
  refine ⟨mat * proj, fun vec => ?_, ?_⟩
  · rw [← mulVec_mulVec]
    exact (hnorm vec).trans (mul_le_mul_of_nonneg_left (projection_contracts hproj vec)
      (by norm_num))
  · have hdiff : mat - mat * proj = mat * (1 - proj) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [hdiff]
    refine (Nat.cast_le.mpr (rank_mul_le_right _ _)).trans ?_
    linarith only [hrank]

theorem error_cut (mat : Matrix Rows Cols ℝ) {center : Matrix Cols Cols ℝ} {level gap : ℝ}
    (hcenter : ∀ vec : Cols → ℝ, vec ⬝ᵥ center *ᵥ vec ≤ level * ∑ idx, vec idx ^ 2)
    (hgap : 0 ≤ gap) :
    ∃ proj : Matrix Cols Cols ℝ, IsOrthogonalProjection proj ∧
      ((1 - proj).rank : ℝ) * gap ^ 2 ≤ fsq (matᵀ * mat - center) ∧
      ∀ vec : Cols → ℝ, (∑ idx, (mat *ᵥ (proj *ᵥ vec)) idx ^ 2) ≤
        (level + gap) * ∑ idx, (proj *ᵥ vec) idx ^ 2 := by
  obtain ⟨rot, eig, hleft, hright, hdiag⟩ := diagonalize_gram mat
  refine ⟨_, cutoff_projection hleft eig (level + gap), ?_, cutoff_bound mat hleft hdiag _⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cutoff_rank hright eig _))
    (sq_nonneg gap)).trans (cutoff_count_error mat hleft hright hdiag hcenter hgap)

theorem quadratic_upper {center : Matrix Cols Cols ℝ} {level : ℝ}
    (hle : (level • (1 : Matrix Cols Cols ℝ) - center).PosSemidef) (vec : Cols → ℝ) :
    vec ⬝ᵥ center *ᵥ vec ≤ level * ∑ idx, vec idx ^ 2 := by
  have hpos := hle.dotProduct_mulVec_nonneg vec
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hpos
  simpa only [dotProduct, sq] using sub_nonneg.mp hpos

theorem pg_projection (test : Matrix Groups Cols ℝ) {scale center : Matrix Cols Cols ℝ}
    (hsymm : scaleᵀ = scale)
    (hcenter : ∀ vec : Cols → ℝ, vec ⬝ᵥ center *ᵥ vec ≤ 2 * ∑ idx, vec idx ^ 2) :
    ∃ proj : Matrix Cols Cols ℝ, IsOrthogonalProjection proj ∧
      ((1 - proj).rank : ℝ) ≤ fsq (scale * testᵀ * test * scale - center) / 4 ∧
      ∀ vec : Cols → ℝ, (∑ idx, ((test * scale) *ᵥ (proj *ᵥ vec)) idx ^ 2) ≤
        4 * ∑ idx, (proj *ᵥ vec) idx ^ 2 := by
  obtain ⟨proj, hproj, hrank, hnorm⟩ := error_cut (test * scale) hcenter (by norm_num : (0 : ℝ) ≤ 2)
  rw [transpose_mul, hsymm, ← Matrix.mul_assoc] at hrank
  refine ⟨proj, hproj, ?_, ?_⟩
  · linarith only [hrank]
  · rw [show (2 : ℝ) + 2 = 4 by norm_num] at hnorm
    exact hnorm

def goodSpace (proj : Matrix Cols Cols ℝ) : Submodule ℝ (Cols → ℝ) :=
  LinearMap.ker (1 - proj).mulVecLin

theorem goodSpace_codim (proj : Matrix Cols Cols ℝ) :
    Module.finrank ℝ ((Cols → ℝ) ⧸ goodSpace proj) = (1 - proj).rank :=
  (1 - proj).mulVecLin.quotKerEquivRange.finrank_eq

theorem mem_goodSpace {proj : Matrix Cols Cols ℝ} {vec : Cols → ℝ} :
    vec ∈ goodSpace proj ↔ proj *ᵥ vec = vec := by
  change (1 - proj) *ᵥ vec = 0 ↔ _
  rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

theorem proj_mem_goodSpace {proj : Matrix Cols Cols ℝ} (hproj : IsOrthogonalProjection proj)
    (vec : Cols → ℝ) : proj *ᵥ vec ∈ goodSpace proj := by
  rw [mem_goodSpace, mulVec_mulVec, hproj.idempotent]

theorem pg_subspace (test : Matrix Groups Cols ℝ) {scale center : Matrix Cols Cols ℝ}
    (hsymm : scaleᵀ = scale)
    (hcenter : ((2 : ℝ) • (1 : Matrix Cols Cols ℝ) - center).PosSemidef) :
    ∃ space : Submodule ℝ (Cols → ℝ),
      (Module.finrank ℝ ((Cols → ℝ) ⧸ space) : ℝ) ≤
        fsq (scale * testᵀ * test * scale - center) / 4 ∧
      ∀ vec ∈ space, (∑ idx, ((test * scale) *ᵥ vec) idx ^ 2) ≤ 4 * ∑ idx, vec idx ^ 2 := by
  obtain ⟨proj, _, hrank, hnorm⟩ := pg_projection test hsymm (quadratic_upper hcenter)
  refine ⟨goodSpace proj, by rwa [goodSpace_codim], fun vec hvec => ?_⟩
  simpa only [mem_goodSpace.mp hvec] using hnorm vec

theorem spectral_deletion (mat : Matrix Rows Cols ℝ) (test : Matrix Groups Cols ℝ)
    {scale center : Matrix Cols Cols ℝ} (hsymm : scaleᵀ = scale)
    (hcenter : center ≤ (2 : ℝ) • (1 : Matrix Cols Cols ℝ))
    {accuracy variance : ℝ} (hacc : fsq mat ≤ accuracy)
    (hvar : fsq (scale * testᵀ * test * scale - center) ≤ variance) :
    ∃ (kept : Matrix Rows Cols ℝ) (proj : Matrix Cols Cols ℝ),
      (∀ vec : Cols → ℝ, (∑ idx, (kept *ᵥ vec) idx ^ 2) ≤ (1 / 4 : ℝ) * ∑ idx, vec idx ^ 2) ∧
      ((mat - kept).rank : ℝ) ≤ 4 * accuracy ∧
      IsOrthogonalProjection proj ∧ ((1 - proj).rank : ℝ) ≤ variance / 4 ∧
      (Module.finrank ℝ ((Cols → ℝ) ⧸ goodSpace proj) : ℝ) ≤ variance / 4 ∧
      (∀ vec ∈ goodSpace proj, (∑ idx, ((test * scale) *ᵥ vec) idx ^ 2) ≤
        4 * ∑ idx, vec idx ^ 2) := by
  obtain ⟨kept, hkept, hrank⟩ := singular_truncation mat
  obtain ⟨proj, hproj, hdim, hnorm⟩ := pg_projection test hsymm
    (quadratic_upper (Matrix.le_iff.mp hcenter))
  have hsize := hdim.trans (div_le_div_of_nonneg_right hvar (by norm_num))
  exact ⟨kept, proj, hkept, hrank.trans (mul_le_mul_of_nonneg_left hacc (by norm_num)),
    hproj, hsize, by rwa [goodSpace_codim], fun vec hvec => by
      simpa only [mem_goodSpace.mp hvec] using hnorm vec⟩

theorem contraction_of_row_gram (mat : Matrix Cols Rows ℝ) (hgram : mat * matᵀ ≤ 1)
    (vec : Rows → ℝ) :
    (∑ idx, (mat *ᵥ vec) idx ^ 2) ≤ ∑ idx, vec idx ^ 2 := by
  let image := mat *ᵥ vec
  let dual := matᵀ *ᵥ image
  have hdual : (∑ idx, dual idx ^ 2) ≤ ∑ idx, image idx ^ 2 := by
    have hpos := (Matrix.le_iff.mp hgram).dotProduct_mulVec_nonneg image
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at hpos
    unfold dual
    rw [← gram_form, transpose_transpose]
    simpa only [dotProduct, sq] using sub_nonneg.mp hpos
  have hpair : vec ⬝ᵥ dual = ∑ idx, image idx ^ 2 := by
    unfold dual
    rw [dotProduct_transpose_mulVec]
    simp only [image, dotProduct, sq]
  have hcross : 2 * (vec ⬝ᵥ dual) ≤ (∑ idx, vec idx ^ 2) + ∑ idx, dual idx ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun idx _ => by linarith only [sq_nonneg (vec idx - dual idx)]
  rw [hpair] at hcross
  change (∑ idx, image idx ^ 2) ≤ _
  linarith only [hdual, hcross]

theorem inverse_block_contracts {scale : Matrix Cols Cols ℝ} (hunit : IsUnit scale)
    (hsymm : scaleᵀ = scale) {block : Matrix Cols Rows ℝ}
    (hblock : block * blockᵀ ≤ scale * scale) (vec : Rows → ℝ) :
    (∑ idx, ((scale⁻¹ * block) *ᵥ vec) idx ^ 2) ≤ ∑ idx, vec idx ^ 2 := by
  have hleft := Matrix.nonsing_inv_mul scale ((isUnit_iff_isUnit_det scale).mp hunit)
  have hright : scale * (scale⁻¹)ᵀ = 1 := by
    simpa only [transpose_mul, hsymm, transpose_one] using congrArg Matrix.transpose hleft
  have hpos := (Matrix.le_iff.mp hblock).mul_mul_conjTranspose_same scale⁻¹
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, hleft, Matrix.one_mul, hright, ← Matrix.mul_assoc,
    Matrix.mul_assoc (scale⁻¹ * block), ← transpose_mul] at hpos
  exact contraction_of_row_gram _ (Matrix.le_iff.mpr hpos) vec

omit [DecidableEq Cols] in
theorem add_mass (left right : Cols → ℝ) :
    (∑ idx, ((left + right) idx) ^ 2) ≤
      2 * (∑ idx, left idx ^ 2) + 2 * ∑ idx, right idx ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun idx _ => ?_
  rw [Pi.add_apply]
  linarith only [sq_nonneg (left idx - right idx)]

theorem inverse_mass {pert : Matrix Cols Cols ℝ}
    (hpert : ∀ vec : Cols → ℝ, (∑ idx, (pert *ᵥ vec) idx ^ 2) ≤
      (1 / 4 : ℝ) * ∑ idx, vec idx ^ 2) (vec : Cols → ℝ) :
    (∑ idx, vec idx ^ 2) ≤ 4 * ∑ idx, ((1 + pert) *ᵥ vec) idx ^ 2 := by
  rw [Matrix.add_mulVec, one_mulVec]
  have hsum := add_mass (vec + pert *ᵥ vec) (-(pert *ᵥ vec))
  simp only [add_neg_cancel_right, Pi.neg_apply, neg_sq] at hsum
  linarith only [hsum, hpert vec]

theorem solve_perturbation {pert : Matrix Cols Cols ℝ}
    (hpert : ∀ vec : Cols → ℝ, (∑ idx, (pert *ᵥ vec) idx ^ 2) ≤
      (1 / 4 : ℝ) * ∑ idx, vec idx ^ 2) (target : Cols → ℝ) :
    ∃ vec : Cols → ℝ, (1 + pert) *ᵥ vec = target ∧
      (∑ idx, vec idx ^ 2) ≤ 4 * ∑ idx, target idx ^ 2 := by
  have hinj : Function.Injective (1 + pert).mulVecLin := by
    intro left right heq
    have hz : (1 + pert) *ᵥ (left - right) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.mpr heq
    have hbound := inverse_mass hpert (left - right)
    rw [hz] at hbound
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      mul_zero] at hbound
    apply sub_eq_zero.mp
    ext idx
    have hsq := (Finset.single_le_sum (f := fun idx => (left - right) idx ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)).trans hbound
    exact eq_zero_of_pow_eq_zero (le_antisymm hsq (sq_nonneg _))
  obtain ⟨vec, heq⟩ := LinearMap.injective_iff_surjective.mp hinj target
  rw [Matrix.mulVecLin_apply] at heq
  exact ⟨vec, heq, heq ▸ inverse_mass hpert vec⟩

theorem solve_truncated {scale : Matrix Cols Cols ℝ} (hunit : IsUnit scale)
    (hsymm : scaleᵀ = scale) {block : Matrix Cols Rows ℝ}
    (hblock : block * blockᵀ ≤ scale * scale) {kept : Matrix Rows Cols ℝ}
    (hkept : ∀ vec : Cols → ℝ, (∑ idx, (kept *ᵥ vec) idx ^ 2) ≤
      (1 / 4 : ℝ) * ∑ idx, vec idx ^ 2) (target : Cols → ℝ) :
    ∃ vec : Cols → ℝ, (scale + block * kept) *ᵥ vec = target ∧
      (∑ idx, vec idx ^ 2) ≤ 4 * ∑ idx, (scale⁻¹ *ᵥ target) idx ^ 2 := by
  have hpert (vec : Cols → ℝ) : (∑ idx, ((scale⁻¹ * block * kept) *ᵥ vec) idx ^ 2) ≤
      (1 / 4 : ℝ) * ∑ idx, vec idx ^ 2 := by
    rw [← mulVec_mulVec]
    exact (inverse_block_contracts hunit hsymm hblock _).trans (hkept vec)
  obtain ⟨vec, hsol, hsize⟩ := solve_perturbation hpert (scale⁻¹ *ᵥ target)
  refine ⟨vec, ?_, hsize⟩
  have hr := Matrix.mul_nonsing_inv scale ((isUnit_iff_isUnit_det scale).mp hunit)
  have he := congrArg (fun input => scale *ᵥ input) hsol
  rw [mulVec_mulVec, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hr, Matrix.one_mul, mulVec_mulVec, hr, one_mulVec] at he
  exact he

theorem coefficient_mass [DecidableEq Groups]
    {scale : Matrix Cols Cols ℝ} (hsymm : scaleᵀ = scale)
    (hscale : scale * scale ≤ (2 : ℝ) • (1 : Matrix Cols Cols ℝ))
    {embed : Matrix Cols Groups ℝ} (hiso : embedᵀ * embed = 1)
    {test : Matrix Groups Cols ℝ} (vec : Cols → ℝ)
    (htest : (∑ idx, ((test * scale) *ᵥ vec) idx ^ 2) ≤ 4 * ∑ idx, vec idx ^ 2) :
    (∑ idx, ((1 + embed * test) *ᵥ (scale *ᵥ vec)) idx ^ 2) ≤ 12 * ∑ idx, vec idx ^ 2 := by
  have hnorm : (∑ idx, (scale *ᵥ vec) idx ^ 2) ≤ 2 * ∑ idx, vec idx ^ 2 := by
    rw [← gram_form, hsymm]
    exact quadratic_upper (Matrix.le_iff.mp hscale) vec
  rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec vec test scale]
  refine (add_mass _ _).trans ?_
  rw [orthogonal_norm hiso]
  linarith only [hnorm, htest]

def exceptionalSpace (scale : Matrix Cols Cols ℝ) (block : Matrix Cols Rows ℝ)
    (mat kept : Matrix Rows Cols ℝ) (proj : Matrix Cols Cols ℝ) : Submodule ℝ (Cols → ℝ) :=
  LinearMap.range ((scale + block * mat) * (1 - proj)).mulVecLin ⊔
    LinearMap.range (block * (mat - kept)).mulVecLin

theorem exceptionalSpace_dim (scale : Matrix Cols Cols ℝ) (block : Matrix Cols Rows ℝ)
    (mat kept : Matrix Rows Cols ℝ) (proj : Matrix Cols Cols ℝ) :
    Module.finrank ℝ (exceptionalSpace scale block mat kept proj) ≤
      (mat - kept).rank + (1 - proj).rank := by
  let first := (scale + block * mat) * (1 - proj)
  let second := block * (mat - kept)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range first.mulVecLin) (LinearMap.range second.mulVecLin)
  have hle : Module.finrank ℝ (exceptionalSpace scale block mat kept proj) ≤
      first.rank + second.rank :=
    (Nat.le_add_right _ _).trans hsup.le
  rw [Nat.add_comm]
  exact hle.trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))

theorem residual_mem {scale basis shear : Matrix Cols Cols ℝ} {block : Matrix Cols Rows ℝ}
    {mat kept : Matrix Rows Cols ℝ} (proj : Matrix Cols Cols ℝ)
    (hfactor : basis * shear * scale = scale + block * mat)
    {vec target : Cols → ℝ} (hsol : (scale + block * kept) *ᵥ vec = target) :
    target - basis *ᵥ (shear *ᵥ (scale *ᵥ (proj *ᵥ vec))) ∈
      exceptionalSpace scale block mat kept proj := by
  have hsplit : scale + block * kept - (scale + block * mat) * proj =
      (scale + block * mat) * (1 - proj) - block * (mat - kept) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub]
    abel
  rw [← hsol, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hfactor, ← Matrix.sub_mulVec,
    hsplit, Matrix.sub_mulVec]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨vec, rfl⟩)
    (Submodule.mem_sup_right ⟨vec, rfl⟩)

end CubeRadius.Deletion

namespace CubeRadius.Upper

open CubeRadius.Deletion

theorem deterministic_inversion {n : ℕ} {Contact Groups : Type*}
    [Fintype Contact] [Fintype Groups] [DecidableEq Groups]
    {body : Set (Vec n)} {radius : ℝ}
    {block : Matrix (Fin n) Contact ℝ} {error : Matrix Contact (Fin n) ℝ}
    {scale basis center : Square n} {test : Matrix Groups (Fin n) ℝ}
    {embed : Matrix (Fin n) Groups ℝ}
    (hiso : embedᵀ * embed = 1)
    (hfactor : basis * (1 + embed * test) = 1 + block * error)
    (hunit : IsUnit scale) (hsymm : scaleᵀ = scale)
    (hscale : scale * scale ≤ (2 : ℝ) • (1 : Square n))
    (hblock : block * blockᵀ ≤ scale * scale)
    (hbody : ∀ target ∈ body, euclidean (scale⁻¹ *ᵥ target) ≤ 4 * radius)
    (hcenter : center ≤ (2 : ℝ) • (1 : Square n)) (hradius : 0 < radius) :
    ∃ space : Submodule ℝ (Vec n),
      (Module.finrank ℝ space : ℝ) ≤ 4 * fsq (error * scale) +
        fsq (scale * testᵀ * test * scale - center) / 4 ∧
      ∀ target ∈ body, ∃ coeff : Vec n, euclidean coeff ≤ 32 * radius ∧
        target - basis *ᵥ coeff ∈ space := by
  obtain ⟨kept, proj, hkept, hdiff, hproj, hbad, _, htest⟩ :=
    spectral_deletion (error * scale) test hsymm hcenter le_rfl le_rfl
  refine ⟨exceptionalSpace scale block (error * scale) kept proj, ?_, ?_⟩
  · have hdim := exceptionalSpace_dim scale block (error * scale) kept proj
    apply le_trans (Nat.cast_le.mpr hdim)
    rw [Nat.cast_add]
    exact add_le_add hdiff hbad
  intro target htarget
  obtain ⟨vec, hsol, hsize⟩ := solve_truncated hunit hsymm hblock hkept target
  refine ⟨(1 + embed * test) *ᵥ (scale *ᵥ (proj *ᵥ vec)), ?_, ?_⟩
  · have hmass := coefficient_mass hsymm hscale hiso _
      (htest (proj *ᵥ vec) (proj_mem_goodSpace hproj vec))
    have hinput := pow_le_pow_left₀ ((admissible_euclidean n).2.1 _)
      (hbody target htarget) 2
    rw [euclidean_sq] at hinput
    apply le_of_sq_le_sq _ (by positivity)
    rw [euclidean_sq]
    linarith only [hmass, projection_contracts hproj vec, hsize, hinput, sq_nonneg radius]
  · apply residual_mem proj _ hsol
    rw [hfactor, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

end CubeRadius.Upper
end
