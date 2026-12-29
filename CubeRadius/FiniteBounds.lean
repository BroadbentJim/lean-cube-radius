module
public import CubeRadius.Interface
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
open Matrix Filter

namespace CubeRadius

variable {n : ℕ} {p : Vec n → ℝ}

theorem Admissible.pos (hp : Admissible p) {x : Vec n} (hx : x ≠ 0) : 0 < p x :=
  lt_of_le_of_ne (hp.2.1 x) (Ne.symm (mt (hp.2.2.1 x).mp hx))

theorem Admissible.sum_le (hp : Admissible p) {ι : Type*} (s : Finset ι) (f : ι → Vec n) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(hp.2.2.1 0).mpr rfl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hp.2.2.2.2 _ _).trans (add_le_add le_rfl ih)

theorem Admissible.compact_ball (hp : Admissible p) [NeZero n] :
    IsCompact {x | p x ≤ 1} := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hp.1.continuousOn
  have hpos := hp.pos (show u ≠ 0 by rintro rfl; simp at hu)
  refine (isCompact_closedBall (0 : Vec n) (1 / p u)).of_isClosed_subset
    (isClosed_le hp.1 continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos]
  by_cases he : x = 0
  · simp [he]
  have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  have hle : p u ≤ p (‖x‖⁻¹ • x) := hmin hunit
  rw [hp.2.2.2.1, abs_of_nonneg (by positivity), le_inv_mul_iff₀ (norm_pos_iff.mpr he)] at hle
  exact hle.trans hx

theorem Admissible.max_det (hp : Admissible p) [NeZero n] :
    ∃ basis : Matrix (Fin n) (Fin n) ℝ, 0 < |basis.det| ∧
      (∀ i, p (basis i) ≤ 1) ∧ ∀ other : Matrix (Fin n) (Fin n) ℝ,
        (∀ i, p (other i) ≤ 1) → |other.det| ≤ |basis.det| := by
  let matrices := {basis : Matrix (Fin n) (Fin n) ℝ | ∀ i, p (basis i) ≤ 1}
  have hc : IsCompact matrices :=
    isCompact_pi_infinite (s := fun _ : Fin n => {x | p x ≤ 1}) fun _ => hp.compact_ball
  let ident : Matrix (Fin n) (Fin n) ℝ := 1
  let factor := 1 + ∑ i, p (ident i)
  have hpos : 0 < factor := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => hp.2.1 _)
  have hmem : factor⁻¹ • ident ∈ matrices := by
    intro i
    change p (factor⁻¹ • ident i) ≤ 1
    rw [hp.2.2.2.1, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hpos, mul_one]
    unfold factor
    exact (Finset.single_le_sum (f := fun j => p (ident j)) (fun _ _ => hp.2.1 _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨basis, hb, hmax⟩ := hc.exists_isMaxOn ⟨_, hmem⟩
    (continuous_id.matrix_det.abs.continuousOn)
  refine ⟨basis, lt_of_lt_of_le ?_ (hmax hmem), hb, fun _ hm => hmax hm⟩
  simp only [id_eq, det_smul, ident, det_one, mul_one]
  positivity

theorem Admissible.fits_dim (hp : Admissible p) [NeZero n] : Fits p (n : ℝ) := by
  obtain ⟨basis, hdet, hb, hmax⟩ := hp.max_det
  have hunit : IsUnit basisᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
    exact abs_pos.mp hdet
  let equiv := basisᵀ.toLinearEquiv' hunit.invertible
  have he : ∀ c : Vec n, equiv c = ∑ i, c i • basis i := by
    intro c
    change basisᵀ *ᵥ c = _
    rw [mulVec_transpose, vecMul_eq_sum]
  have hcoord : ∀ x, p x ≤ 1 → ‖equiv.symm x‖ ≤ 1 := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hle := hmax (basis.updateRow i x) (by
      intro j
      by_cases hji : j = i
      · subst j; rwa [updateRow_self]
      · rw [updateRow_ne hji]; exact hb j)
    have hexp : x = ∑ j, (equiv.symm x) j • basis j :=
      (equiv.apply_symm_apply x).symm.trans (he _)
    rw [hexp, det_updateRow_sum, smul_eq_mul, abs_mul] at hle
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_right (hle.trans_eq (one_mul _).symm) hdet
  refine ⟨by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), equiv.symm, fun x => ⟨?_, ?_⟩⟩
  · by_cases hx : x = 0
    · simpa [hx] using hp.2.1 x
    have hpos := hp.pos hx
    have hle := hcoord ((p x)⁻¹ • x) (by
      rw [hp.2.2.2.1, abs_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne'])
    rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ hpos, mul_one] at hle
  · calc
      p x = p (∑ i, equiv.symm x i • basis i) :=
        congrArg p ((equiv.apply_symm_apply x).symm.trans (he _))
      _ ≤ ∑ i, p (equiv.symm x i • basis i) := hp.sum_le _ _
      _ ≤ ∑ _ : Fin n, ‖equiv.symm x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hp.2.2.2.1, ← Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans (norm_le_pi_norm _ _)
      _ = _ := by simp

theorem universalUpper_of_eventually {upper : ℝ} (hu : 0 < upper)
    (he : ∀ᶠ n : ℕ in atTop, ∀ p : Vec n → ℝ, Admissible p → Fits p (upper * scale n)) :
    UniversalUpper := by
  obtain ⟨cut, hcut⟩ := eventually_atTop.1 he
  let extra := ∑ j ∈ Finset.range cut, |(j : ℝ) / scale j|
  have hnneg : 0 ≤ extra := by unfold extra; positivity
  refine ⟨upper + extra, by positivity, fun n hn p hp => ?_⟩
  by_cases hc : cut ≤ n
  · exact (hcut n hc p hp).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnneg) (scale_pos hn).le)
  · have : NeZero n := ⟨by omega⟩
    apply hp.fits_dim.mono
    rw [← div_le_iff₀ (scale_pos hn)]
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j : ℕ => |(j : ℝ) / scale j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hc))).trans
        (le_add_of_nonneg_left hu.le))

theorem elementary_radius_bounds (n : ℕ) [NeZero n] : 1 ≤ radius n ∧ radius n ≤ n :=
  radius_bounds (fun _ hp => hp.fits_dim) ⟨_, admissible_sup n, fun _ hf => hf.1⟩

end CubeRadius
end
