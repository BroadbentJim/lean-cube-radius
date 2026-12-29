module
public import CubeRadius.FiniteBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace CubeRadius

variable {n : ℕ}

def euclidean (x : Vec n) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

theorem euclidean_sq (x : Vec n) : euclidean x ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem admissible_euclidean (n : ℕ) : Admissible (euclidean (n := n)) := by
  refine ⟨?_, fun _ => norm_nonneg _, ?_, ?_, ?_⟩
  · exact (WithLp.linearEquiv 2 ℝ (Vec n)).symm.toLinearMap.continuous_of_finiteDimensional.norm
  · intro x
    simp [euclidean]
  · intro a x
    simp [euclidean, norm_smul, Real.norm_eq_abs]
  · intro x y
    unfold euclidean
    rw [WithLp.toLp_add]
    exact norm_add_le _ _

theorem fits_euclidean [NeZero n] : Fits (euclidean (n := n)) (Real.sqrt n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  refine ⟨by simpa using Real.sqrt_le_sqrt hn, LinearEquiv.refl ℝ _, fun x => ?_⟩
  change ‖x‖ ≤ euclidean x ∧ euclidean x ≤ Real.sqrt n * ‖x‖
  constructor
  · exact (pi_norm_le_iff_of_nonneg ((admissible_euclidean n).2.1 x)).mpr
      (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [euclidean_sq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin n, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _
      _ = _ := by simp

private theorem cube_point (equiv : Vec n ≃ₗ[ℝ] Vec n)
    (hle : ∀ x, ‖equiv x‖ ≤ euclidean x) (s : Finset (Fin n)) :
    ∃ x, (∀ i, |equiv x i| = if i ∈ s then 1 else 0) ∧ (s.card : ℝ) ≤ euclidean x ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [euclidean]⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hsq⟩ := ih
    let y := equiv.symm (Pi.single i 1)
    have hy : equiv y = Pi.single i 1 := equiv.apply_symm_apply _
    have hy1 : 1 ≤ euclidean y := by
      have h := (norm_le_pi_norm (equiv y) i).trans (hle y)
      simpa [hy] using h
    have hxi : equiv x i = 0 := abs_eq_zero.mp (by simpa [hi] using hx i)
    have hpar : euclidean (x + y) ^ 2 + euclidean (x - y) ^ 2 =
        2 * (euclidean x ^ 2 + euclidean y ^ 2) := by
      unfold euclidean
      rw [WithLp.toLp_add, WithLp.toLp_sub, parallelogram_law_with_norm ℝ]
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rcases le_total (euclidean (x + y) ^ 2) (euclidean (x - y) ^ 2) with h | h
    · refine ⟨x - y, fun j => ?_, by nlinarith⟩
      by_cases hj : j = i
      · simp [hj, hy, hxi]
      · simp [hy, hx j, hj]
    · refine ⟨x + y, fun j => ?_, by nlinarith⟩
      by_cases hj : j = i
      · simp [hj, hy, hxi]
      · simp [hy, hx j, hj]

theorem sqrt_le_of_fits_euclidean {D : ℝ} (hf : Fits (euclidean (n := n)) D) :
    Real.sqrt n ≤ D := by
  obtain ⟨hd, equiv, he⟩ := hf
  obtain ⟨x, hx, hs⟩ := cube_point equiv (fun x => (he x).1) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have hn : ‖equiv x‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp [Real.norm_eq_abs, hx]
  exact (Real.sqrt_le_iff.mpr ⟨(admissible_euclidean n).2.1 x, hs⟩).trans
    ((he x).2.trans (mul_le_of_le_one_right (zero_le_one.trans hd) hn))

theorem distance_euclidean (n : ℕ) [NeZero n] :
    distance (euclidean (n := n)) = Real.sqrt n :=
  le_antisymm fits_euclidean.distance_le
    (fits_euclidean.le_distance fun _ => sqrt_le_of_fits_euclidean)

theorem sqrt_le_radius_le_dim (n : ℕ) [NeZero n] :
    Real.sqrt n ≤ radius n ∧ radius n ≤ n :=
  radius_bounds (fun _ hp => hp.fits_dim)
    ⟨_, admissible_euclidean n, fun _ => sqrt_le_of_fits_euclidean⟩

end CubeRadius
end
