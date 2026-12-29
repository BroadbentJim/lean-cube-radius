module
public import CubeRadius.Bodies
public import CubeRadius.MatrixBasics

@[expose] public section
noncomputable section
open Matrix
namespace CubeRadius

variable {n : ℕ} {g : Sample n} {c t : ℝ}

def generators (g : Sample n) : Matrix (Fin n) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j => g (i, j)

def evaluation (g : Sample n) : Vec n →ₗ[ℝ] Vec (2 * n) :=
  (generators g)ᵀ.mulVecLin

theorem polarGauge_eq (g : Sample n) (x : Vec n) : polarGauge g x = ‖evaluation g x‖ := rfl

def Spread (g : Sample n) (c : ℝ) : Prop :=
  ∀ x : Vec n, ((2 * n : ℕ) : ℝ) * c * euclidean x ≤ ∑ j, |evaluation g x j|

theorem Spread.injective [NeZero n] (hs : Spread g c) (hc : 0 < c) :
    Function.Injective (evaluation g) := by
  intro x y hxy
  by_contra h
  have hp := (admissible_euclidean n).pos (sub_ne_zero.mpr h)
  have hle := hs (x - y)
  rw [map_sub, hxy, sub_self] at hle
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hle
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  exact (not_le_of_gt (mul_pos (mul_pos (by positivity) hc) hp)) hle

theorem admissible_polarGauge (hinj : Function.Injective (evaluation g)) :
    Admissible (polarGauge g) := by
  refine ⟨(evaluation g).continuous_of_finiteDimensional.norm, fun _ => norm_nonneg _, ?_, ?_, ?_⟩
  · intro x
    rw [polarGauge_eq, norm_eq_zero]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  · intro a x
    rw [polarGauge_eq, map_smul, norm_smul, Real.norm_eq_abs, polarGauge_eq]
  · intro x y
    rw [polarGauge_eq, map_add]
    exact norm_add_le _ _

theorem dualBall_polarGauge (hinj : Function.Injective (evaluation g)) (y : Vec n) :
    y ∈ dualBall (polarGauge g) ↔
      ∃ coeff : Vec (2 * n), (∑ j, |coeff j|) ≤ 1 ∧ generators g *ᵥ coeff = y := by
  let test : Vec n →ₗ[ℝ] ℝ := ∑ i, y i • (LinearMap.proj i : Vec n →ₗ[ℝ] ℝ)
  have happly : ∀ x, test x = x ⬝ᵥ y := by
    intro x
    simp [test, dotProduct, mul_comm]
  have he : ∀ x coeff, x ⬝ᵥ (generators g *ᵥ coeff) = evaluation g x ⬝ᵥ coeff := by
    intro x coeff
    rw [evaluation, mulVecLin_apply, mulVec_transpose, dotProduct_mulVec]
  constructor
  · intro hy
    obtain ⟨coeff, hc, heq⟩ := dominated_coordinates _ hinj test
      (fun x => (happly x).trans_le (hy x))
    refine ⟨coeff, hc, ?_⟩
    funext i
    have h := (he (Pi.single i 1) coeff).trans ((heq _).trans (happly _))
    simpa using h
  · rintro ⟨coeff, hc, rfl⟩ x
    rw [he, polarGauge_eq, dotProduct]
    refine le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) hc)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by
      rw [abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (abs_nonneg _))

theorem polar_certificate {D : ℝ} (hf : Fits (polarGauge g) D)
    (hinj : Function.Injective (evaluation g)) :
    ∃ (coeff : Matrix (Fin (2 * n)) (Fin n) ℝ) (rows : Matrix (Fin n) (Fin n) ℝ),
      rows * (generators g * coeff) = 1 ∧ (∀ i, (∑ j, |coeff j i|) ≤ 1) ∧
      ∀ j, (∑ i, |evaluation g (rows i) j|) ≤ D := by
  obtain ⟨equiv, hb, hsum⟩ := ((admissible_polarGauge hinj).fits_iff_dual hf.1).mp hf
  choose vectors hcost hgen using fun i => (dualBall_polarGauge hinj _).mp (hb i)
  let coeff := Matrix.of fun j i => vectors i j
  let rows := Matrix.of fun i => equiv.symm (Pi.single i 1)
  refine ⟨coeff, rows, ?_, hcost, ?_⟩
  · ext i k
    change (rows i) ⬝ᵥ (generators g *ᵥ vectors k) = _
    rw [hgen, ← apply_eq_dot]
    change equiv (equiv.symm (Pi.single i 1)) k = _
    simp only [equiv.apply_symm_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  · intro j
    have hm : (generators g).col j ∈ dualBall (polarGauge g) := by
      rw [dualBall_polarGauge hinj]
      exact ⟨Pi.single j 1, by simp [Pi.single_apply, apply_ite abs], mulVec_single_one _ _⟩
    convert hsum _ hm using 2
    rw [evaluation, mulVecLin_apply, mulVec_transpose]
    rfl

theorem Spread.sum_rows_le [NeZero n] (hs : Spread g c) {D : ℝ}
    {rows : Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ j, (∑ i, |evaluation g (rows i) j|) ≤ D) :
    c * ∑ i, euclidean (rows i) ≤ D := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hpos : 0 < ((2 * n : ℕ) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, |evaluation g (rows i) j| := Finset.sum_le_sum fun i _ => hs _
    _ = ∑ j, ∑ i, |evaluation g (rows i) j| := Finset.sum_comm
    _ ≤ ∑ _ : Fin (2 * n), D := Finset.sum_le_sum fun j _ => hb j
    _ = _ := by simp

def SmallBasis (g : Sample n) (t : ℝ) : Prop :=
  ∃ coeff : Matrix (Fin (2 * n)) (Fin n) ℝ,
    IsUnit (generators g * coeff) ∧ (∑ i, (∑ j, |coeff j i|) ^ 2) ≤ t ∧
    fsq (generators g * coeff)⁻¹ ≤ t

theorem Spread.smallBasis [NeZero n] (hs : Spread g c) (hc : 0 < c) {D : ℝ}
    (hf : Fits (polarGauge g) D) (hd : D ≤ c * t) : SmallBasis g t := by
  obtain ⟨coeff, rows, hinv, hcost, hsum⟩ := polar_certificate hf (hs.injective hc)
  have hmass := le_of_mul_le_mul_left ((hs.sum_rows_le hsum).trans hd) hc
  have hpos : ∀ i, 0 < euclidean (rows i) := by
    intro i
    apply (admissible_euclidean n).pos
    intro hz
    have he := congrArg (fun mat : Matrix (Fin n) (Fin n) ℝ => mat i i) hinv
    simp [Matrix.mul_apply, hz] at he
  let weight := fun i => Real.sqrt (euclidean (rows i))
  have hw : ∀ i, 0 < weight i := fun i => Real.sqrt_pos.mpr (hpos i)
  have hsq : ∀ i, weight i ^ 2 = euclidean (rows i) :=
    fun i => Real.sq_sqrt (hpos i).le
  let scaled := coeff * diagonal weight
  let inverse := diagonal (fun i => (weight i)⁻¹) * rows
  have hleft : inverse * (generators g * scaled) = 1 := by
    unfold inverse scaled
    rw [← Matrix.mul_assoc (generators g), ← Matrix.mul_assoc,
      Matrix.mul_assoc _ rows, hinv, Matrix.mul_one, diagonal_mul_diagonal]
    simp [fun i => (hw i).ne']
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hleft
  refine ⟨scaled, ⟨⟨_, inverse, hright, hleft⟩, rfl⟩, le_trans ?_ hmass, le_trans ?_ hmass⟩
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [scaled, Matrix.mul_diagonal, abs_mul, abs_of_pos (hw i), ← Finset.sum_mul]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (hw i).le (hcost i)) 2).trans_eq (hsq i)
  · rw [Matrix.inv_eq_left_inv hleft, fsq]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    simp only [inverse, Matrix.diagonal_mul, mul_pow, ← Finset.mul_sum, inv_pow]
    rw [← euclidean_sq (rows i), hsq]
    field_simp [(hpos i).ne']

end CubeRadius
end
