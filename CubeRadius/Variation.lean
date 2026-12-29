module
public import CubeRadius.Euclidean
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
noncomputable section

open Matrix Filter Topology

namespace CubeRadius.Upper

variable {n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def contacts (body : Set (Vec n)) : Set (Square n) :=
  convexHull ℝ ((fun y => vecMulVec y y) '' body)

theorem trace_nonpos_of_det {direction : Square n}
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 + t • direction).det ≤ 1) :
    direction.trace ≤ 0 := by
  let remainder := (1 + (Polynomial.X : Polynomial ℝ) • direction.map Polynomial.C).det.divX.divX
  have hlim : Tendsto (fun t => direction.trace + remainder.eval t * t)
      (𝓝[>] 0) (𝓝 direction.trace) := by
    have hc : Continuous (fun t => direction.trace + remainder.eval t * t) :=
      continuous_const.add (remainder.continuous.mul continuous_id)
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply le_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hdet := h t ht
  rw [Matrix.det_one_add_smul] at hdet
  change 1 + direction.trace * t + remainder.eval t * t ^ 2 ≤ 1 at hdet
  apply le_of_mul_le_mul_right _ ht.1
  linarith

theorem trace_variation {base point candidate : Square n} {weight : ℝ}
    (hw : 0 < weight) (hd : 0 < (base + weight • point).det)
    (hmax : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (base + weight • ((1 - t) • point + t • candidate)).det ≤ (base + weight • point).det) :
    ((base + weight • point)⁻¹ * candidate).trace ≤ ((base + weight • point)⁻¹ * point).trace := by
  let total := base + weight • point
  have hunit : IsUnit total.det := isUnit_iff_ne_zero.mpr hd.ne'
  apply le_of_sub_nonpos
  rw [← trace_sub, ← Matrix.mul_sub]
  apply nonpos_of_mul_nonpos_right _ hw
  rw [← smul_eq_mul, ← trace_smul]
  apply trace_nonpos_of_det
  intro t ht
  apply le_of_mul_le_mul_left _ hd
  change total.det * _ ≤ total.det * 1
  rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul, mul_one]
  convert hmax t ht using 2
  unfold total
  rw [smul_comm t weight, add_assoc, ← smul_add, smul_sub, sub_smul, one_smul]
  abel_nf

theorem contact_variation {body : Set (Vec n)} {base point : Square n} {weight : ℝ}
    (hw : 0 < weight) (hp : point ∈ contacts body) (hd : 0 < (base + weight • point).det)
    (hmax : ∀ candidate ∈ contacts body,
      (base + weight • candidate).det ≤ (base + weight • point).det)
    {y : Vec n} (hy : y ∈ body) :
    ((base + weight • point)⁻¹ *ᵥ y) ⬝ᵥ y ≤ ((base + weight • point)⁻¹ * point).trace := by
  rw [← trace_vecMulVec, ← Matrix.mul_vecMulVec]
  refine trace_variation hw hd fun t ht => hmax _
    ((convex_convexHull ℝ _) hp (subset_convexHull ℝ _ ?_) (sub_nonneg.mpr ht.2)
      ht.1.le (by ring))
  exact ⟨y, hy, rfl⟩

theorem trace_le_of_contacts {body : Set (Vec n)} {point : Square n}
    (hp : point ∈ contacts body) (op : Square n) {bound : ℝ}
    (h : ∀ y ∈ body, (op *ᵥ y) ⬝ᵥ y ≤ bound) : (op * point).trace ≤ bound := by
  have hc : Convex ℝ {mat : Square n | (op * mat).trace ≤ bound} := by
    apply convex_halfSpace_le
    constructor
    · intro left right
      rw [Matrix.mul_add, trace_add]
    · intro scalar mat
      rw [Matrix.mul_smul, trace_smul]
  refine convexHull_min ?_ hc hp
  rintro _ ⟨y, hy, rfl⟩
  change (op * vecMulVec y y).trace ≤ bound
  rw [Matrix.mul_vecMulVec, trace_vecMulVec]
  exact h y hy

theorem contact_max {body : Set (Vec n)} (hc : IsCompact body) (hne : body.Nonempty)
    {base point : Square n} {weight : ℝ} (hw : 0 < weight) (hp : point ∈ contacts body)
    (hd : 0 < (base + weight • point).det)
    (hmax : ∀ candidate ∈ contacts body,
      (base + weight • candidate).det ≤ (base + weight • point).det) :
    ∃ y ∈ body, ((base + weight • point)⁻¹ *ᵥ y) ⬝ᵥ y =
      ((base + weight • point)⁻¹ * point).trace := by
  let op := (base + weight • point)⁻¹
  have hcont : Continuous (fun y : Vec n => (op *ᵥ y) ⬝ᵥ y) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨y, hy, hbest⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  exact ⟨y, hy, le_antisymm (contact_variation hw hp hd hmax hy)
    (trace_le_of_contacts hp op fun _ hz => hbest hz)⟩

theorem swap_det (x y : Vec n) (factor : ℝ) :
    (1 - vecMulVec x x + factor • vecMulVec y y).det =
    (1 - euclidean x ^ 2) * (1 + factor * euclidean y ^ 2) + factor * (x ⬝ᵥ y) ^ 2 := by
  let left : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i => ![-x i, factor * y i]
  let right : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![x, y]
  have heq : 1 - vecMulVec x x + factor • vecMulVec y y = 1 + left * right := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, left, right, vecMulVec_apply]
    ring
  rw [heq, det_one_add_mul_comm, det_fin_two]
  have hdot (z : Vec n) : z ⬝ᵥ z = euclidean z ^ 2 := by rw [euclidean_sq]; simp [dotProduct, sq]
  have hleft (i : Fin 2) : (right * left) i 0 = -(right i ⬝ᵥ x) := by
    simp [Matrix.mul_apply, left, dotProduct]
  have hright (i : Fin 2) : (right * left) i 1 = factor * (right i ⬝ᵥ y) := by
    simp only [Matrix.mul_apply, left, of_apply, cons_val_one, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [Matrix.add_apply, Matrix.one_apply, hleft, hright, show right 0 = x from rfl,
    show right 1 = y from rfl, hdot, dotProduct_comm y x]
  norm_num
  ring

theorem swap_bound [NeZero n] {x y : Vec n}
    (hswap : (1 - vecMulVec x x + (n : ℝ)⁻¹ • vecMulVec y y).det ≤ 1) :
    (1 - euclidean x ^ 2) * euclidean y ^ 2 ≤ (n : ℝ) * euclidean x ^ 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : 0 < (n : ℝ) := by positivity
  rw [swap_det] at hswap
  have hle := (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hp.le)
    (sq_nonneg (x ⬝ᵥ y)))).trans hswap
  field_simp at hle
  linarith

end CubeRadius.Upper
end
