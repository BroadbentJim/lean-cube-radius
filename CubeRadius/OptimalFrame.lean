module
public import CubeRadius.Variation
public import CubeRadius.Bodies
public import CubeRadius.MatrixBasics
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section
open Matrix

namespace CubeRadius.Upper
variable {n : ℕ}

theorem compact_hull {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {points : Set E} (hc : IsCompact points) : IsCompact (convexHull ℝ points) := by
  let size := Module.finrank ℝ E + 2
  let mix (k : Fin size) (pair : (Fin k.val → ℝ) × (Fin k.val → E)) :=
    ∑ i, pair.1 i • pair.2 i
  let weights (k : Fin size) := {w : Fin k.val → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hwc : ∀ k, IsCompact (weights k) := by
    intro k
    refine (isCompact_pi_infinite (s := fun _ : Fin k.val => Set.Icc (0 : ℝ) 1)
      fun _ => isCompact_Icc).of_isClosed_subset ?_ ?_
    · have hfirst : IsClosed {w : Fin k.val → ℝ | ∀ i, 0 ≤ w i} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      exact hfirst.inter (isClosed_eq (f := fun w : Fin k.val → ℝ => ∑ i, w i)
        (by fun_prop) (continuous_const (y := (1 : ℝ))))
    · intro w hw i
      exact ⟨hw.1 i, (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  let params (k : Fin size) := weights k ×ˢ
    {z : Fin k.val → E | ∀ i, z i ∈ points}
  have he : convexHull ℝ points = ⋃ k, mix k '' params k := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, inst, z, w, hz, hind, hw, hone, heq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι < size := by
        exact Nat.lt_succ_of_le (hind.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1))
      let equiv := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι, hcard⟩, (w ∘ equiv, z ∘ equiv), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw _).le, (equiv.sum_comp w).trans hone⟩, fun i => hz ⟨_, rfl⟩⟩
      · exact (equiv.sum_comp (fun i => w i • z i)).trans heq
    · intro hx
      obtain ⟨k, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 hz rfl
  rw [he]
  refine isCompact_iUnion fun k => IsCompact.image ?_ ?_
  · exact (hwc k).prod
      (isCompact_pi_infinite (s := fun _ => points) fun _ => hc)
  · unfold mix
    fun_prop

theorem compact_contacts {body : Set (Vec n)} (hc : IsCompact body) :
    IsCompact (contacts body) := by
  apply compact_hull
  exact hc.image (continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j))

theorem factor_contacts {body : Set (Vec n)} {point : Square n} (hp : point ∈ contacts body)
    {weight : ℝ} (hw : 0 ≤ weight) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (y : ι → Vec n)
      (block : Matrix (Fin n) ι ℝ), (∀ i, y i ∈ body) ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i) = 1 ∧ (∀ i, block.col i = Real.sqrt (weight * w i) • y i) ∧
      block * blockᵀ = weight • point := by
  obtain ⟨ι, inst, z, w, hz, _, hpos, hone, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  choose y hy hye using fun i => hz (Set.mem_range_self i)
  let block := Matrix.of fun j i => Real.sqrt (weight * w i) * y i j
  refine ⟨ι, inst, w, y, block, hy, hpos, hone, fun i => rfl, ?_⟩
  rw [← he, Finset.smul_sum]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heq : vecMulVec (y k) (y k) = z k := hye k
  rw [← heq]
  simp only [block, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  have hs := Real.sq_sqrt (mul_nonneg hw (hpos k).le)
  linear_combination (y k i * y k j) * hs

theorem contacts_psd {body : Set (Vec n)} {point : Square n} (hp : point ∈ contacts body) :
    point.PosSemidef := by
  obtain ⟨ι, inst, _, _, block, _, _, _, _, he⟩ := factor_contacts hp zero_le_one
  rw [one_smul] at he
  rw [← he]
  simpa using Matrix.posSemidef_self_mul_conjTranspose block

theorem inner_coordinate_ball [NeZero n] {p : Vec n → ℝ} (hp : Admissible p) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n, r • Pi.single i (1 : ℝ) ∈ dualBall p := by
  obtain ⟨u, _, hmax⟩ := hp.compact_ball.exists_isMaxOn
    ⟨0, by simp [(hp.2.2.1 0).mpr rfl]⟩ continuous_norm.continuousOn
  refine ⟨(1 + ‖u‖)⁻¹, by positivity, fun i x => ?_⟩
  rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
  by_cases he : x = 0
  · simp [he, (hp.2.2.1 0).mpr rfl]
  have hpos := hp.pos he
  have hle : ‖(p x)⁻¹ • x‖ ≤ ‖u‖ := hmax (show p ((p x)⁻¹ • x) ≤ 1 by
    rw [hp.2.2.2.1, abs_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne'])
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hpos] at hle
  have hi := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at hi
  linarith [le_abs_self (x i)]

theorem feasible_contact [NeZero n] {p : Vec n → ℝ} (hp : Admissible p) :
    ∃ point ∈ contacts (dualBall p), point.PosDef := by
  obtain ⟨r, hr, hmem⟩ := inner_coordinate_ball hp
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z := fun i : Fin n => r • (Pi.single i 1 : Vec n)
  refine ⟨((n : ℝ)⁻¹ * r ^ 2) • (1 : Square n), ?_, PosDef.one.smul (by positivity)⟩
  refine mem_convexHull_of_exists_fintype (fun _ : Fin n => (n : ℝ)⁻¹)
    (fun i => vecMulVec (z i) (z i)) (fun _ => by positivity)
    (by simp [hn.ne']) (fun i => ⟨z i, hmem i, rfl⟩) ?_
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, z,
    Pi.smul_apply, Pi.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h, Ne.symm, sq]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem optimal_contact [NeZero n] {p : Vec n → ℝ} (hp : Admissible p)
    {base : Square n} (hb : base.PosSemidef) {weight : ℝ} (hw : 0 < weight) :
    ∃ point ∈ contacts (dualBall p), (base + weight • point).PosDef ∧
      ∀ candidate ∈ contacts (dualBall p),
        (base + weight • candidate).det ≤ (base + weight • point).det := by
  obtain ⟨good, hgood, hpd⟩ := feasible_contact hp
  have hcont : Continuous (fun candidate : Square n => (base + weight • candidate).det) := by
    apply Continuous.matrix_det
    fun_prop
  obtain ⟨point, hpnt, hmax⟩ := (compact_contacts hp.compact_dualBall).exists_isMaxOn
    ⟨good, hgood⟩ hcont.continuousOn
  refine ⟨point, hpnt, ?_, fun _ hc => hmax hc⟩
  have hpos : 0 < (base + weight • good).det := by
    rw [add_comm]
    exact ((hpd.smul hw).add_posSemidef hb).det_pos
  rw [(hb.add ((contacts_psd hpnt).smul hw.le)).posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (lt_of_lt_of_le hpos (hmax hgood)).ne'

end CubeRadius.Upper
end
