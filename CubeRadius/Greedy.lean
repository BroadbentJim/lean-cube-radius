module
public import CubeRadius.Normalize
import CubeRadius.Polar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
noncomputable section
open Matrix

namespace CubeRadius.Upper

variable {n : ℕ} {body : Set (Vec n)}

def tailEnergy (pivot : Fin n) (vec : Vec n) : ℝ :=
  ∑ idx, if pivot ≤ idx then vec idx ^ 2 else 0

theorem tailEnergy_nonneg (pivot : Fin n) (vec : Vec n) : 0 ≤ tailEnergy pivot vec :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem tailEnergy_antitone (vec : Vec n) : Antitone fun pivot => tailEnergy pivot vec := by
  intro first second hle
  refine Finset.sum_le_sum fun idx _ => ?_
  by_cases hidx : second ≤ idx
  · rw [ite_eq_left hidx, ite_eq_left (hle.trans hidx)]
  · rw [ite_eq_right hidx]
    split <;> positivity

private theorem tailEnergy_add_prefix (pivot : Fin n) (vec : Vec n) :
    tailEnergy pivot vec + (∑ idx, if idx < pivot then vec idx ^ 2 else 0) = vec ⬝ᵥ vec := by
  rw [tailEnergy, ← Finset.sum_add_distrib, dotProduct]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rcases lt_or_ge idx pivot with hlt | hle
  · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left hlt, zero_add, sq]
  · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle), add_zero, sq]

private theorem prefix_eq {pivot : Fin n} {left right : Vec n}
    (hfix : ∀ idx < pivot, left idx = right idx) :
    (∑ idx, if idx < pivot then left idx ^ 2 else 0) =
      ∑ idx, if idx < pivot then right idx ^ 2 else 0 := by
  refine Finset.sum_congr rfl fun idx _ => ?_
  split
  · next hlt => rw [hfix idx hlt]
  · rfl

private theorem dot_preserved {step : Square n} (hstep : stepᵀ * step = 1)
    (left right : Vec n) :
    (step *ᵥ left) ⬝ᵥ (step *ᵥ right) = left ⬝ᵥ right := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, hstep, one_mulVec]

private theorem tailEnergy_preserved {step : Square n} {pivot : Fin n}
    (hstep : stepᵀ * step = 1) (vec : Vec n)
    (hfix : ∀ idx < pivot, (step *ᵥ vec) idx = vec idx) :
    tailEnergy pivot (step *ᵥ vec) = tailEnergy pivot vec := by
  have henergy := tailEnergy_add_prefix pivot (step *ᵥ vec)
  rw [prefix_eq hfix, dot_preserved hstep, ← tailEnergy_add_prefix pivot vec] at henergy
  exact add_right_cancel henergy

private theorem align_tail (pivot : Fin n) (source : Vec n) :
    ∃ step : Square n, stepᵀ * step = 1 ∧
      (∀ vec : Vec n, ∀ idx < pivot, (step *ᵥ vec) idx = vec idx) ∧
      (step *ᵥ source) pivot ^ 2 = tailEnergy pivot source ∧
      ∀ idx > pivot, (step *ᵥ source) idx = 0 := by
  let target : Vec n := fun idx => if idx < pivot then source idx else
    if idx = pivot then Real.sqrt (tailEnergy pivot source) else 0
  have hpre : ∀ idx < pivot, source idx = target idx := fun idx hlt => by
    simp [target, hlt]
  have hdiag : target pivot ^ 2 = tailEnergy pivot source := by
    simp [target, Real.sq_sqrt (tailEnergy_nonneg pivot source)]
  have hzero : ∀ idx > pivot, target idx = 0 := fun idx hlt => by
    simp [target, hlt.ne', not_lt.mpr hlt.le]
  have htail : tailEnergy pivot target = tailEnergy pivot source := by
    rw [tailEnergy, Finset.sum_eq_single pivot, ite_eq_left le_rfl, hdiag]
    · intro idx _ hne
      split
      · next hle => simp [hzero idx (lt_of_le_of_ne hle hne.symm)]
      · rfl
    · simp
  have heq : source ⬝ᵥ source = target ⬝ᵥ target := by
    rw [← tailEnergy_add_prefix pivot source, ← tailEnergy_add_prefix pivot target,
      htail, prefix_eq hpre]
  obtain ⟨step, hstep, hsend, hkeep⟩ := reflection_step heq
  refine ⟨step, hstep, ?_, by rw [hsend, hdiag], by rw [hsend]; exact hzero⟩
  intro vec idx hlt
  have hsingle := hkeep (Pi.single idx 1) (by simpa using hpre idx hlt)
  have hdot := dot_preserved hstep (Pi.single idx 1) vec
  rw [hsingle] at hdot
  simpa using hdot

private def GreedyAt (body : Set (Vec n)) (transform : Square n) (pivot : Fin n) : Prop :=
  ∃ point ∈ body, (∀ vec ∈ body,
    tailEnergy pivot (transform *ᵥ vec) ≤ (transform *ᵥ point) pivot ^ 2) ∧
    ∀ idx > pivot, (transform *ᵥ point) idx = 0

private theorem GreedyAt.preserve {transform step : Square n} {pivot : Fin n}
    (hgreedy : GreedyAt body transform pivot) (hstep : stepᵀ * step = 1)
    (hfix : ∀ vec : Vec n, ∀ idx ≤ pivot, (step *ᵥ vec) idx = vec idx) :
    GreedyAt body (step * transform) pivot := by
  obtain ⟨point, hpoint, hmax, hzero⟩ := hgreedy
  have henergy (vec : Vec n) : tailEnergy pivot (step *ᵥ vec) = tailEnergy pivot vec :=
    tailEnergy_preserved hstep vec fun idx hlt => hfix vec idx hlt.le
  have hsame : step *ᵥ (transform *ᵥ point) = transform *ᵥ point := by
    let image := transform *ᵥ point
    have hdot : (step *ᵥ image) ⬝ᵥ image = image ⬝ᵥ image := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      rcases le_or_gt idx pivot with hle | hlt
      · rw [hfix image idx hle]
      · rw [show image idx = 0 from hzero idx hlt, mul_zero, mul_zero]
    change step *ᵥ image = image
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_preserved hstep,
      dotProduct_comm image (step *ᵥ image), hdot, sub_self]
  refine ⟨point, hpoint, fun vec hvec => ?_, ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hsame, henergy]
    exact hmax vec hvec
  · rw [← mulVec_mulVec, hsame]
    exact hzero

private theorem greedy_rotation (hc : IsCompact body) (hne : body.Nonempty) :
    ∃ transform : Square n, transformᵀ * transform = 1 ∧
      ∀ pivot : Fin n, GreedyAt body transform pivot := by
  have build (size : ℕ) (hsize : size ≤ n) :
      ∃ transform : Square n, transformᵀ * transform = 1 ∧
        ∀ pivot : Fin n, pivot.val < size → GreedyAt body transform pivot := by
    induction size with
    | zero => exact ⟨1, by simp⟩
    | succ size ih =>
      obtain ⟨transform, hrot, hprev⟩ := ih (by omega)
      let pivot : Fin n := ⟨size, hsize⟩
      have hcont : Continuous fun vec => tailEnergy pivot (transform *ᵥ vec) := by
        unfold tailEnergy
        apply continuous_finsetSum
        intro idx _
        split <;> fun_prop
      obtain ⟨point, hpoint, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
      obtain ⟨step, hstep, hfix, hdiag, hzero⟩ := align_tail pivot (transform *ᵥ point)
      refine ⟨step * transform, ?_, fun idx hidx => ?_⟩
      · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc transformᵀ, hstep,
          Matrix.mul_one, hrot]
      rcases lt_or_eq_of_le (show idx ≤ pivot from Nat.le_of_lt_succ hidx) with hlt | heq
      · exact (hprev idx hlt).preserve hstep fun vec row hrow => hfix vec row (hrow.trans_lt hlt)
      subst idx
      refine ⟨point, hpoint, fun vec hvec => ?_, ?_⟩
      · rw [← mulVec_mulVec, ← mulVec_mulVec, hdiag]
        exact (tailEnergy_preserved hstep _ (hfix _)).trans_le (hmax hvec)
      · rw [← mulVec_mulVec]
        exact hzero
  obtain ⟨transform, hrot, hgreedy⟩ := build n le_rfl
  exact ⟨transform, hrot, fun pivot => hgreedy pivot pivot.isLt⟩

private theorem triangular_gram_det {size : ℕ} (hsize : size ≤ n)
    (mat : Matrix (Fin n) (Fin size) ℝ)
    (hzero : ∀ col row, Fin.castLE hsize col < row → mat row col = 0) :
    (matᵀ * mat).det = ∏ idx, mat (Fin.castLE hsize idx) idx ^ 2 := by
  let block : Square size := mat.submatrix (Fin.castLE hsize) id
  have htri : block.IsUpperTriangular := fun row col hlt => hzero col _ hlt
  have heq : blockᵀ * block = matᵀ * mat := by
    ext left right
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective (Fin.castLE hsize) (Fin.castLE_injective hsize)
      _ _ ?_ (fun _ => rfl)
    intro row hrow
    have hge : size ≤ row.val := by
      by_contra! hlt
      exact hrow ⟨⟨row.val, hlt⟩, rfl⟩
    rw [transpose_apply, hzero left row (left.isLt.trans_le hge), zero_mul]
  rw [← heq, Matrix.det_mul, det_transpose, det_of_isUpperTriangular htri, ← sq,
    ← Finset.prod_pow]
  rfl

private theorem greedy_tail_le {transform : Square n} (hrot : transformᵀ * transform = 1)
    (hgreedy : ∀ pivot, GreedyAt body transform pivot)
    (hgram : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∀ Y : Matrix (Fin n) (Fin m) ℝ, (∀ j, Y.col j ∈ body) →
        (Yᵀ * Y).det ≤ (Real.exp 1 * (n : ℝ) ^ 2 / m) ^ m)
    (pivot : Fin n) {vec : Vec n} (hvec : vec ∈ body) :
    tailEnergy pivot (transform *ᵥ vec) ≤
      Real.exp 1 * (n : ℝ) ^ 2 / ((pivot.val + 1 : ℕ) : ℝ) := by
  unfold GreedyAt at hgreedy
  choose points hmem hmax hzero using hgreedy
  let size := pivot.val + 1
  have hsize : size ≤ n := pivot.isLt
  let embed := Fin.castLE hsize
  let input : Matrix (Fin n) (Fin size) ℝ := Matrix.of fun row idx => points (embed idx) row
  have heq : (transform * input)ᵀ * (transform * input) = inputᵀ * input := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc inputᵀ, hrot, Matrix.mul_one]
  have htri : ∀ col row, embed col < row → (transform * input) row col = 0 :=
    fun col row hlt => hzero (embed col) row hlt
  apply le_of_pow_le_pow_left₀ (show size ≠ 0 by simp [size]) (by positivity)
  refine le_trans ?_ (hgram size (by unfold size; omega) hsize input fun idx => hmem (embed idx))
  rw [← heq, triangular_gram_det hsize _ htri]
  calc
    _ = ∏ _ : Fin size, tailEnergy pivot (transform *ᵥ vec) := by simp [size]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => tailEnergy_nonneg ..) fun idx _ => ?_
      have hle : embed idx ≤ pivot := Nat.le_of_lt_succ idx.isLt
      exact (tailEnergy_antitone _ hle).trans (hmax (embed idx) vec hvec)

theorem sum_tailEnergy (vec : Vec n) :
    ∑ pivot, tailEnergy pivot vec = ∑ idx, (idx.val + 1 : ℝ) * vec idx ^ 2 := by
  unfold tailEnergy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have heq : Finset.univ.filter (fun pivot => pivot ≤ idx) = Finset.Iic idx := by
    ext pivot
    simp
  rw [← Finset.sum_filter, heq, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
  push_cast
  rfl

private theorem harmonic_scale_le (hn : 2 ≤ n) :
    Real.exp 1 * (n : ℝ) ^ 2 * (harmonic n : ℝ) ≤ 10 * (n : ℝ) ^ 2 * Real.log n := by
  have hlog : 1 / 2 ≤ Real.log n := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    linarith only [hle, Real.log_two_gt_d9]
  calc
    _ ≤ Real.exp 1 * (n : ℝ) ^ 2 * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)
    _ ≤ 3 * (n : ℝ) ^ 2 * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
        (sq_nonneg _)) (by linarith)
    _ = (n : ℝ) ^ 2 * (3 * (1 + Real.log n)) := by ring
    _ ≤ (n : ℝ) ^ 2 * (10 * Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

theorem exists_greedy_basis (hn : 2 ≤ n) (hc : IsCompact body)
    (hgram : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∀ Y : Matrix (Fin n) (Fin m) ℝ, (∀ j, Y.col j ∈ body) →
        (Yᵀ * Y).det ≤ (Real.exp 1 * (n : ℝ) ^ 2 / m) ^ m) :
    ∃ rot : Square n, rotᵀ * rot = 1 ∧ ∀ y ∈ body,
      ∑ j : Fin n, (j.val + 1 : ℝ) * ((rotᵀ *ᵥ y) j) ^ 2 ≤
        10 * (n : ℝ) ^ 2 * Real.log n := by
  by_cases hne : body.Nonempty
  · obtain ⟨transform, hrot, hgreedy⟩ := greedy_rotation hc hne
    refine ⟨transformᵀ, ?_, fun vec hvec => ?_⟩
    · rw [transpose_transpose]
      exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hrot
    rw [transpose_transpose, ← sum_tailEnergy]
    calc
      _ ≤ ∑ pivot : Fin n, Real.exp 1 * (n : ℝ) ^ 2 / ((pivot.val + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun pivot _ => greedy_tail_le hrot hgreedy hgram pivot hvec
      _ = Real.exp 1 * (n : ℝ) ^ 2 * (harmonic n : ℝ) := by
        simp only [div_eq_mul_inv, ← Finset.mul_sum, harmonic, Rat.cast_sum, Rat.cast_inv,
          Rat.cast_natCast, ← Fin.sum_univ_eq_sum_range]
      _ ≤ _ := harmonic_scale_le hn
  · exact ⟨1, by simp, fun vec hvec => (hne ⟨vec, hvec⟩).elim⟩

end CubeRadius.Upper
end
