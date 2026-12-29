module
public import CubeRadius.Shear
public import CubeRadius.Greedy
public import CubeRadius.Ellipsoid
public import CubeRadius.Widths
public import CubeRadius.Correction

@[expose] public section
noncomputable section

open Matrix Real Filter
open scoped MatrixOrder
namespace CubeRadius
open Scales

namespace Upper

theorem Ready.fits {n : ℕ} (ready : Ready n) {p : Vec n → ℝ} (hp : Admissible p) :
    Fits p (100000 * R n) := by
  have hn := ready.regime.dim
  have : NeZero n := ⟨by omega⟩
  have hw := θ_pos hn
  have hr := R_pos hn
  obtain ⟨change, basis, point, hu, opt, hnorm, hpsd⟩ := exists_normalized_psd hp hw
  let body := change.mulVec '' dualBall p
  have hcompact : IsCompact body := hp.compact_dualBall.image
    change.mulVecLin.continuous_of_finiteDimensional
  have hne : body.Nonempty := Set.Nonempty.image _ ⟨0, fun x => by simpa using hp.2.1 x⟩
  have hbody := costBody_image hp change
  obtain ⟨hball, htr, hswap⟩ := opt.bounds hn hnorm hcompact hne
  obtain ⟨ι, inst, weights, points, block, hmem, hpos, hsum, hcol, hfactor⟩ :=
    factor_contacts opt.member hw.le
  have hweights : ∀ i, 0 ≤ weights i := fun i => (hpos i).le
  have ht : basis * basisᵀ + block * blockᵀ = 1 := by rw [hfactor]; exact hnorm
  have hmass : (block * blockᵀ).trace = θ n * point.trace := by
    rw [hfactor, trace_smul, smul_eq_mul]
  let corr := correction basis block
  have heq : basis + block * corr = 1 := correction_eq hpsd ht
  obtain ⟨hfsq, hdiag, hcontract⟩ := correction_estimates hpsd ht
  rcases le_or_gt (θ n * point.trace) (k n / L n) with hsmall | hlarge
  · have hprice := direct_cost hbody opt.cols hw.le hweights hsum hmem hcol corr
    rw [heq] at hprice
    have hle : θ n * fsq corr ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (hfsq.trans (hmass.trans_le hsmall)) hw.le).trans ?_
      rw [← mul_div_assoc, θ_mul_k hn, div_self (L_pos hn).ne']
    have hrad : ∀ y ∈ body, euclidean ((1 : Square n)⁻¹ *ᵥ y) ≤ R n := by
      simpa [body] using hball
    refine (fits_transformed hp hu isUnit_one hprice (by positivity) hr.le hrad).mono ?_
    have hs : √(θ n * fsq corr) ≤ 1 := by simpa using sqrt_le_sqrt hle
    exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  · have hupper : block * blockᵀ ≤ 1 := by
      have hbase : 0 ≤ basis * basisᵀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
      exact (le_add_of_nonneg_left hbase).trans_eq ht
    have hdef := hmass.trans_le htr
    have hgreedy := exists_greedy_basis hn hcompact (fun _ _ _ mat hm =>
      let bound := opt.gram_det_le hw.le hnorm mat hm
      bound.1.trans bound.2)
    obtain ⟨root, hroot, htop, hbudget, hblock, hinv⟩ :=
      exists_ellipsoid ready.regime hupper hdef hball hgreedy
    have hcols : ∀ i, ∑ j, corr j i ^ 2 ≤ β n := by
      intro i
      have h := (hdiag i).trans (hswap hlarge i)
      simpa only [corr, β, Matrix.mul_apply, transpose_apply, sq] using h
    obtain ⟨mat, space, hc, hd, hcover⟩ := ready.cover hbody opt.cols hweights hsum
      hmem hcol heq hcontract (hfsq.trans hdef) hcols hroot htop hbudget hblock hinv
    exact fits_of_cover hp hu hr hc hd hcover

end Upper

theorem universalUpper : UniversalUpper := by
  apply universalUpper_of_eventually (by norm_num : (0 : ℝ) < 100000)
  filter_upwards [Upper.eventual_ready] with n ready p hp
  rw [← R_eq_scale ready.regime.dim]
  exact ready.fits hp

end CubeRadius
end
