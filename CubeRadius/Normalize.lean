module
public import CubeRadius.OptimalFrame
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
open Matrix
open scoped MatrixOrder

namespace CubeRadius.Upper
variable {n : ℕ} {body : Set (Vec n)} {weight : ℝ}

def columns (body : Set (Vec n)) : Set (Square n) :=
  {basis | ∀ i, Real.sqrt n • basis.col i ∈ body}

def total (weight : ℝ) (basis point : Square n) :=
  basis * basisᵀ + weight • point

structure Optimal (body : Set (Vec n)) (weight : ℝ) (basis point : Square n) : Prop where
  cols : basis ∈ columns body
  member : point ∈ contacts body
  maximal : ∀ other ∈ columns body, ∀ candidate ∈ contacts body,
    (total weight other candidate).det ≤ (total weight basis point).det

theorem compact_columns [NeZero n] (hc : IsCompact body) : IsCompact (columns body) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : Real.sqrt n ≠ 0 := by positivity
  have he : columns body = (fun mat : Square n => (Real.sqrt n)⁻¹ • matᵀ) ''
      {mat : Square n | ∀ i, mat i ∈ body} := by
    ext mat
    constructor
    · intro hm
      refine ⟨Real.sqrt n • matᵀ, hm, ?_⟩
      simp only [transpose_smul, transpose_transpose, inv_smul_smul₀ hs]
    · rintro ⟨other, h, rfl⟩ i
      change Real.sqrt n • ((Real.sqrt n)⁻¹ • other i) ∈ body
      rw [smul_inv_smul₀ hs]
      exact h i
  rw [he]
  apply IsCompact.image
  · exact isCompact_pi_infinite (s := fun _ : Fin n => body) fun _ => hc
  · fun_prop

theorem exists_optimal [NeZero n] {p : Vec n → ℝ} (hp : Admissible p) (hw : 0 < weight) :
    ∃ basis point, Optimal (dualBall p) weight basis point ∧ (total weight basis point).PosDef := by
  have hzero : (0 : Square n) ∈ columns (dualBall p) := by
    intro i x
    change x ⬝ᵥ (Real.sqrt n • (0 : Vec n)) ≤ p x
    simpa using hp.2.1 x
  obtain ⟨good, hg, hpd⟩ := feasible_contact hp
  let obj := fun pair : Square n × Square n => (total weight pair.1 pair.2).det
  have hc : Continuous obj := by
    unfold obj total
    apply Continuous.matrix_det
    fun_prop
  obtain ⟨⟨basis, point⟩, ⟨hb, hpoint⟩, hmax⟩ :=
    ((compact_columns hp.compact_dualBall).prod (compact_contacts hp.compact_dualBall)).exists_isMaxOn
      ⟨(0, good), hzero, hg⟩ hc.continuousOn
  refine ⟨basis, point, ⟨hb, hpoint, fun other ho candidate hc => hmax
    (show (other, candidate) ∈ columns (dualBall p) ×ˢ contacts (dualBall p) from ⟨ho, hc⟩)⟩, ?_⟩
  have hpos : 0 < obj (0, good) := by simpa [obj, total] using (hpd.smul hw).det_pos
  have hdet : 0 < (total weight basis point).det := hpos.trans_le (hmax
    (show (0, good) ∈ columns (dualBall p) ×ˢ contacts (dualBall p) from ⟨hzero, hg⟩))
  have hbase : (basis * basisᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose basis
  exact (hbase.add ((contacts_psd hpoint).smul hw.le)).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet.ne'))

theorem whitening {mat : Square n} (hp : mat.PosDef) :
    ∃ change : Square n, IsUnit change ∧ change * mat * changeᵀ = 1 := by
  let root := CFC.sqrt mat⁻¹
  have he : rootᵀ * root = mat⁻¹ := by
    have hs : rootᵀ = root := by
      simpa using (CFC.sqrt_nonneg mat⁻¹).posSemidef.isHermitian.eq
    rw [hs, ← sq]
    exact CFC.sq_sqrt _ hp.inv.posSemidef.nonneg
  have hleft : rootᵀ * (root * mat) = 1 := by
    rw [← Matrix.mul_assoc, he, posDef_inv_mul hp]
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hleft
  refine ⟨root, ?_, hright⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  have hdet := congrArg Matrix.det hright
  simp [Matrix.det_mul, hz] at hdet

theorem map_columns {target : Set (Vec n)} {change basis : Square n}
    (hm : Set.MapsTo change.mulVec body target) (hb : basis ∈ columns body) :
    change * basis ∈ columns target := by
  intro i
  have h := hm (hb i)
  rw [mulVec_smul] at h
  exact h

theorem map_contacts {target : Set (Vec n)} {change point : Square n}
    (hm : Set.MapsTo change.mulVec body target) (hp : point ∈ contacts body) :
    change * point * changeᵀ ∈ contacts target := by
  obtain ⟨ι, inst, z, w, hz, _, hpos, hone, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  refine mem_convexHull_of_exists_fintype w (fun i => change * z i * changeᵀ)
    (fun i => (hpos i).le) hone ?_ ?_
  · intro i
    obtain ⟨y, hy, heq⟩ := hz (Set.mem_range_self i)
    change vecMulVec y y = z i at heq
    refine ⟨_, hm hy, ?_⟩
    rw [← heq, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  · rw [← he, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem total_map (change basis point : Square n) :
    total weight (change * basis) (change * point * changeᵀ) =
      change * total weight basis point * changeᵀ := by
  simp only [total, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

theorem Optimal.map {basis point change : Square n} (opt : Optimal body weight basis point)
    (hu : IsUnit change) :
    Optimal (change.mulVec '' body) weight (change * basis) (change * point * changeᵀ) := by
  refine ⟨map_columns (Set.mapsTo_image _ _) opt.cols,
    map_contacts (Set.mapsTo_image _ _) opt.member, ?_⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hm : Set.MapsTo change⁻¹.mulVec (change.mulVec '' body) body := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec]
  intro other ho candidate hc
  have h := opt.maximal _ (map_columns hm ho) _ (map_contacts hm hc)
  have hcomp (mat : Square n) :
      (change * mat * changeᵀ).det = change.det ^ 2 * mat.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_transpose]
    ring
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg change.det)
  rw [← hcomp, ← hcomp, ← total_map, ← total_map, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hd, Matrix.one_mul, ← Matrix.mul_assoc change,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul, Matrix.mul_assoc,
    ← transpose_mul, Matrix.mul_nonsing_inv _ hd, transpose_one, Matrix.mul_one] at he
  exact he

theorem exists_normalized [NeZero n] {p : Vec n → ℝ} (hp : Admissible p) (hw : 0 < weight) :
    ∃ change basis point : Square n, IsUnit change ∧
      Optimal (change.mulVec '' dualBall p) weight basis point ∧ total weight basis point = 1 := by
  obtain ⟨basis, point, opt, hpd⟩ := exists_optimal hp hw
  obtain ⟨change, hu, he⟩ := whitening hpd
  exact ⟨change, _, _, hu, opt.map hu, (total_map _ _ _).trans he⟩

end CubeRadius.Upper
end
