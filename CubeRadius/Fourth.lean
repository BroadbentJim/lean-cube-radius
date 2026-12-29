module

public import CubeRadius.MatrixBasics
public import CubeRadius.GaussianBasic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace CubeRadius.Fourth

variable {Rows I : Type*} [Fintype Rows] [Fintype I]

local notation "γπ" => Measure.pi (fun _ : I => gaussianReal 0 1)

def deviation (scale : Matrix Rows I ℝ) (point : I → ℝ) :=
  vecMulVec (scale *ᵥ point) (scale *ᵥ point) - scale * scaleᵀ

def form (coeff : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun point => coeff ⬝ᵥ point
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun scalar point => dotProduct_smul scalar coeff point }

def PowerBound (func : (I → ℝ) → ℝ) : Prop :=
  Continuous func ∧ ∃ (bound : ℝ) (degree : ℕ), ∀ point, ‖func point‖ ≤ bound * ‖point‖ ^ degree

namespace PowerBound

variable {first second : (I → ℝ) → ℝ}

theorem integrable (hyp : PowerBound first) : Integrable first γπ := by
  obtain ⟨hc, bound, degree, hbound⟩ := hyp
  exact ((integrable_gaussianPi_norm_pow degree).const_mul bound).mono'
    hc.aestronglyMeasurable (ae_of_all _ hbound)

theorem linear (coeff : I → ℝ) : PowerBound (fun point => coeff ⬝ᵥ point) :=
  ⟨(form coeff).continuous, ‖form coeff‖, 1, fun point => by
    rw [pow_one]
    exact (form coeff).le_opNorm point⟩

theorem coord (idx : I) : PowerBound (fun point : I → ℝ => point idx) :=
  ⟨continuous_apply _, 1, 1, fun point => by simpa using norm_le_pi_norm point idx⟩

theorem mul (hfirst : PowerBound first) (hsecond : PowerBound second) :
    PowerBound (fun point => first point * second point) := by
  obtain ⟨hc, bound, degree, hf⟩ := hfirst
  obtain ⟨hd, factor, power, hg⟩ := hsecond
  refine ⟨hc.mul hd, bound * factor, degree + power, fun point => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf _))

theorem square (hyp : PowerBound first) : PowerBound (fun point => first point ^ 2) := by
  simpa only [sq] using hyp.mul hyp

end PowerBound

theorem hasDerivAt_form [DecidableEq I] (coeff point : I → ℝ) (idx : I) (val : ℝ) :
    HasDerivAt (fun arg => coeff ⬝ᵥ Function.update point idx arg) (coeff idx) val := by
  have hderiv := (form coeff).hasFDerivAt.comp_hasDerivAt val
    (hasDerivAt_update_real point idx val)
  have heq : form coeff (Pi.single idx 1) = coeff idx := dotProduct_single_one coeff idx
  rw [heq] at hderiv
  exact hderiv

theorem integral_dot_mul [DecidableEq I] (coeff : I → ℝ)
    {test : (I → ℝ) → ℝ} (slope : I → (I → ℝ) → ℝ)
    (htest : PowerBound test) (hslope : ∀ idx, Integrable (slope idx) γπ)
    (hderiv : ∀ idx point val,
      HasDerivAt (fun arg => test (Function.update point idx arg))
        (slope idx (Function.update point idx val)) val) :
    (∫ point, (coeff ⬝ᵥ point) * test point ∂γπ) =
      ∑ idx, coeff idx * ∫ point, slope idx point ∂γπ := by
  have hint (idx : I) := ((PowerBound.coord idx).mul htest).integrable
  simp only [dotProduct, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun idx _ => (hint idx).const_mul (coeff idx))]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [integral_const_mul, gaussianPi_ibp idx (hderiv idx) htest.integrable (hslope idx) (hint idx)]

theorem integral_pair (left right : I → ℝ) :
    (∫ point, (left ⬝ᵥ point) * (right ⬝ᵥ point) ∂γπ) = left ⬝ᵥ right := by
  classical
  rw [integral_dot_mul left (fun idx _ => right idx) (PowerBound.linear right)
    (fun _ => integrable_const _) (fun idx point => hasDerivAt_form right point idx)]
  simp [dotProduct]

theorem integral_mixed_fourth (left right : I → ℝ) :
    (∫ point, (left ⬝ᵥ point) ^ 2 * (right ⬝ᵥ point) ^ 2 ∂γπ) =
      (left ⬝ᵥ left) * (right ⬝ᵥ right) + 2 * (left ⬝ᵥ right) ^ 2 := by
  classical
  let test := fun point : I → ℝ => (left ⬝ᵥ point) * (right ⬝ᵥ point) ^ 2
  let slope := fun idx (point : I → ℝ) =>
    left idx * (right ⬝ᵥ point) ^ 2 + (2 * right idx) * ((left ⬝ᵥ point) * (right ⬝ᵥ point))
  have htest : PowerBound test :=
    (PowerBound.linear left).mul (PowerBound.linear right).square
  have hsq := (PowerBound.linear right).square.integrable
  have hprod := ((PowerBound.linear left).mul (PowerBound.linear right)).integrable
  have hslope (idx : I) : Integrable (slope idx) γπ :=
    (hsq.const_mul (left idx)).add (hprod.const_mul (2 * right idx))
  have hderiv (idx : I) (point : I → ℝ) (val : ℝ) :
      HasDerivAt (fun arg => test (Function.update point idx arg))
        (slope idx (Function.update point idx val)) val := by
    unfold test slope
    convert (hasDerivAt_form left point idx val).fun_mul
      ((hasDerivAt_form right point idx val).pow 2) using 1
    norm_num
    ring
  have hs (idx : I) : (∫ point, slope idx point ∂γπ) =
      left idx * (right ⬝ᵥ right) + 2 * right idx * (left ⬝ᵥ right) := by
    unfold slope
    rw [integral_add (hsq.const_mul _) (hprod.const_mul _),
      integral_const_mul, integral_const_mul, integral_pair left right]
    simp_rw [sq, integral_pair right right]
  have heq : (fun point => (left ⬝ᵥ point) ^ 2 * (right ⬝ᵥ point) ^ 2) =
      (fun point => (left ⬝ᵥ point) * test point) := by
    funext point
    unfold test
    ring
  rw [heq, integral_dot_mul left slope htest hslope hderiv]
  simp_rw [hs, mul_add, Finset.sum_add_distrib]
  rw [sq (left ⬝ᵥ right), mul_assoc (2 : ℝ) _ _ |>.symm]
  congr 1
  · rw [show left ⬝ᵥ left = ∑ idx, left idx * left idx from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [← Finset.sum_congr rfl (fun idx (_ : idx ∈ Finset.univ) =>
      show 2 * (left idx * right idx) * (left ⬝ᵥ right) =
        left idx * (2 * right idx * (left ⬝ᵥ right)) by ring)]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    rfl

section Entries

omit [Fintype Rows]

variable (scale : Matrix Rows I ℝ) (row col : Rows)

theorem deviation_apply (point : I → ℝ) :
    deviation scale point row col =
      (scale row ⬝ᵥ point) * (scale col ⬝ᵥ point) - (scale row ⬝ᵥ scale col) :=
  rfl

theorem integrable_entry :
    Integrable (fun point => deviation scale point row col) γπ :=
  ((PowerBound.linear (scale row)).mul (PowerBound.linear (scale col))).integrable.sub
    (integrable_const (scale row ⬝ᵥ scale col))

theorem integral_entry : (∫ point, deviation scale point row col ∂γπ) = 0 := by
  simp only [deviation_apply]
  rw [integral_sub ((PowerBound.linear _).mul (PowerBound.linear _)).integrable
    (integrable_const _), integral_pair]
  simp

theorem entry_square (point : I → ℝ) :
    deviation scale point row col ^ 2 =
      ((scale row ⬝ᵥ point) ^ 2 * (scale col ⬝ᵥ point) ^ 2 -
        (2 * (scale row ⬝ᵥ scale col)) * ((scale row ⬝ᵥ point) * (scale col ⬝ᵥ point))) +
        (scale row ⬝ᵥ scale col) ^ 2 := by
  rw [deviation_apply]
  ring

theorem integrable_entry_sq :
    Integrable (fun point => deviation scale point row col ^ 2) γπ := by
  have hrow := PowerBound.linear (scale row)
  have hcol := PowerBound.linear (scale col)
  simp only [entry_square]
  exact ((hrow.square.mul hcol.square).integrable.sub
    ((hrow.mul hcol).integrable.const_mul _)).add (integrable_const _)

theorem integral_entry_sq :
    (∫ point, deviation scale point row col ^ 2 ∂γπ) =
      (∑ idx, scale row idx ^ 2) * (∑ idx, scale col idx ^ 2) + (scale * scaleᵀ) row col ^ 2 := by
  have hrow := PowerBound.linear (scale row)
  have hcol := PowerBound.linear (scale col)
  have hfourth := (hrow.square.mul hcol.square).integrable
  have hsecond := (hrow.mul hcol).integrable.const_mul (2 * (scale row ⬝ᵥ scale col))
  simp only [entry_square]
  erw [integral_add (hfourth.sub hsecond) (integrable_const _), integral_sub hfourth hsecond,
    integral_mixed_fourth, integral_const_mul, integral_pair, integral_const]
  simp only [probReal_univ, one_smul, Matrix.mul_apply, transpose_apply, dotProduct, sq]
  ring

end Entries

theorem integrable_fsq (scale : Matrix Rows I ℝ) :
    Integrable (fun point => fsq (deviation scale point)) γπ :=
  integrable_finsetSum _ fun row _ =>
    integrable_finsetSum _ fun col _ => integrable_entry_sq scale row col

theorem integral_fsq (scale : Matrix Rows I ℝ) :
    (∫ point, fsq (deviation scale point) ∂γπ) = (fsq scale) ^ 2 + fsq (scale * scaleᵀ) := by
  have hrow (row : Rows) :
      Integrable (fun point => ∑ col, deviation scale point row col ^ 2) γπ :=
    integrable_finsetSum _ fun col _ => integrable_entry_sq scale row col
  have hsum (row : Rows) : (∫ point, ∑ col, deviation scale point row col ^ 2 ∂γπ) =
      (∑ idx, scale row idx ^ 2) * fsq scale + ∑ col, (scale * scaleᵀ) row col ^ 2 := by
    rw [integral_finsetSum _ (fun col _ => integrable_entry_sq scale row col)]
    simp only [integral_entry_sq, Finset.sum_add_distrib, ← Finset.mul_sum, fsq]
  unfold fsq
  rw [integral_finsetSum _ (fun row _ => hrow row)]
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq (∑ row, ∑ col, scale row col ^ 2)]
  rfl

theorem integral_fsq_le (scale : Matrix Rows I ℝ) :
    (∫ point, fsq (deviation scale point) ∂γπ) ≤ 2 * (fsq scale) ^ 2 := by
  rw [integral_fsq, two_mul]
  have hbound := fsq_mul_le scale scaleᵀ
  rw [fsq_transpose, ← sq] at hbound
  exact add_le_add le_rfl hbound

end CubeRadius.Fourth
end
