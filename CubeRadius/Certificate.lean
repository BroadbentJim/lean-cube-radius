module
public import CubeRadius.Exceptional

@[expose] public section
noncomputable section
open Matrix Real

namespace CubeRadius.Upper
variable {n : ℕ} {p : Vec n → ℝ} {mat change : Square n} {cost radius : ℝ}

theorem CostCertificate.pullback (hu : IsUnit change)
    (hc : CostCertificate (change.mulVec '' dualBall p) mat cost) :
    CostCertificate (dualBall p) (change⁻¹ * mat) cost := by
  obtain ⟨prices, vectors, hv, hp, he, hs⟩ := hc
  choose orig ho hmap using hv
  refine ⟨prices, orig, ho, hp, fun i => ?_, hs⟩
  change change⁻¹ *ᵥ mat.col i = _
  rw [he, ← hmap i, mulVec_smul, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), one_mulVec]

theorem CostCertificate.fits [NeZero n] (hp : Admissible p) (hu : IsUnit mat)
    (hc : CostCertificate (dualBall p) mat cost) (hc0 : 0 ≤ cost) (hr : 0 ≤ radius)
    (hb : ∀ y ∈ dualBall p, euclidean (mat⁻¹ *ᵥ y) ≤ radius) :
    Fits p (cost * radius) := by
  obtain ⟨prices, vectors, hv, hn, he, hs⟩ := hc
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hprice : ∀ i, 0 < prices i := by
    intro i
    refine lt_of_le_of_ne (hn i) fun hz => ?_
    have hzero : mat *ᵥ Pi.single i 1 = mat *ᵥ 0 := by
      rw [mulVec_single_one, he, ← hz, zero_smul, mulVec_zero]
    have heq := Matrix.mulVec_injective_iff_isUnit.mpr hu hzero
    simpa using congrFun heq i
  let op := diagonal (fun i => (prices i)⁻¹) * matᵀ
  have hunit : IsUnit op := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, show op = _ from rfl,
      det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hprice i).ne') hdet.ne_zero
  let equiv := op.toLinearEquiv' hunit.invertible
  have happly (x : Vec n) (i : Fin n) : equiv x i = x ⬝ᵥ vectors i := by
    change (op *ᵥ x) i = _
    unfold op
    rw [← mulVec_mulVec, mulVec_diagonal, mulVec_transpose]
    change (prices i)⁻¹ * (x ⬝ᵥ mat.col i) = _
    rw [he, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ (hprice i).ne']
  have hlow (x : Vec n) : ‖equiv x‖ ≤ p x := by
    refine (pi_norm_le_iff_of_nonneg (hp.2.1 x)).mpr fun i => ?_
    rw [Real.norm_eq_abs, happly, abs_le]
    have hneg := hv i ((-1 : ℝ) • x)
    rw [smul_dotProduct, hp.2.2.2.1, smul_eq_mul] at hneg
    exact ⟨neg_le.mp (by simpa using hneg), hv i x⟩
  have hhigh (x : Vec n) : p x ≤ cost * radius * ‖equiv x‖ := by
    obtain ⟨y, hy, hxy⟩ := hp.support x
    let coeff := mat⁻¹ *ᵥ y
    have hy' : mat *ᵥ coeff = y := by
      unfold coeff
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    have hnorm : (∑ i, |coeff i| ^ 2) ≤ radius ^ 2 := by
      simp only [sq_abs, ← euclidean_sq]
      exact pow_le_pow_left₀ ((admissible_euclidean n).2.1 _) (hb y hy) _
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ prices (fun i => |coeff i|)
    have hsum : (∑ i, prices i * |coeff i|) ≤ cost * radius :=
      hcs.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hc0, hs⟩)
        (Real.sqrt_le_iff.mpr ⟨hr, hnorm⟩) (sqrt_nonneg _) hc0)
    rw [← hxy, ← hy', dotProduct_mulVec, dotProduct]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    change (x ⬝ᵥ mat.col i) * coeff i ≤ _
    rw [he, dotProduct_smul, smul_eq_mul, ← happly]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_pos (hprice i), mul_right_comm, ← Real.norm_eq_abs (equiv x i)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (mul_nonneg (hn i) (abs_nonneg _))
  refine ⟨?_, equiv, fun x => ⟨hlow x, hhigh x⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : Vec n)
  have hpos : 0 < ‖equiv x‖ := norm_pos_iff.mpr ((map_ne_zero_iff equiv equiv.injective).mpr hx)
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact (hlow x).trans (hhigh x)) hpos

theorem fits_transformed [NeZero n] (hp : Admissible p) (hu : IsUnit change)
    (hm : IsUnit mat) (hc : CostCertificate (change.mulVec '' dualBall p) mat cost)
    (hc0 : 0 ≤ cost) (hr : 0 ≤ radius)
    (hb : ∀ y ∈ change.mulVec '' dualBall p, euclidean (mat⁻¹ *ᵥ y) ≤ radius) :
    Fits p (cost * radius) := by
  have hleft : mat⁻¹ * change * (change⁻¹ * mat) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc change, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hm)]
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hleft
  refine (hc.pullback hu).fits hp ⟨⟨_, _, hright, hleft⟩, rfl⟩ hc0 hr (fun y hy => ?_)
  rw [Matrix.inv_eq_left_inv hleft, ← mulVec_mulVec]
  exact hb _ ⟨y, hy, rfl⟩

end CubeRadius.Upper
end
