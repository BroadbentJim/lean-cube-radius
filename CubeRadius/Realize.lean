module
public import CubeRadius.MatrixBasics
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section
noncomputable section
open MeasureTheory Matrix

namespace CubeRadius.Upper

variable {Rows Cols : Type} [Fintype Rows] [Fintype Cols]

structure Centered {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (noise : Ω → Matrix Rows Cols ℝ) : Prop where
  entry : ∀ i j, Integrable (fun x => noise x i j) μ
  mean : ∀ i j, (∫ x, noise x i j ∂μ) = 0
  square : Integrable (fun x => fsq (noise x)) μ

theorem Centered.shift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {noise : Ω → Matrix Rows Cols ℝ} (hc : Centered μ noise)
    (base : Matrix Rows Cols ℝ) :
    Integrable (fun x => fsq (base + noise x)) μ ∧
    (∫ x, fsq (base + noise x) ∂μ) = fsq base + ∫ x, fsq (noise x) ∂μ := by
  let cross := fun x => (base * (noise x)ᵀ).trace
  have hi (i : Rows) (j : Cols) : Integrable (fun x => base i j * noise x i j) μ :=
    (hc.entry i j).const_mul _
  have hrow (i : Rows) : Integrable (fun x => ∑ j, base i j * noise x i j) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  have hint : Integrable cross μ := by
    simp only [cross, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
    exact integrable_finsetSum _ fun i _ => hrow i
  have hmean : (∫ x, cross x ∂μ) = 0 := by
    simp only [cross, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
    rw [integral_finsetSum _ fun i _ => hrow i]
    exact Finset.sum_eq_zero fun i _ => by
      rw [integral_finsetSum _ fun j _ => hi i j]
      simp [integral_const_mul, hc.mean]
  have hbase : Integrable (fun x => fsq base + fsq (noise x)) μ :=
    (integrable_const (μ := μ) (fsq base)).add hc.square
  have he : (fun x => fsq (base + noise x)) =
      fun x => fsq base + fsq (noise x) + 2 * cross x := funext fun _ => fsq_add _ _
  rw [he]
  refine ⟨hbase.add (hint.const_mul 2), ?_⟩
  rw [integral_add hbase (hint.const_mul 2), integral_const_mul, hmean,
    integral_add (integrable_const _) hc.square]
  simp

variable {Group : Type} [DecidableEq Group] {Ω : Group → Type}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Inhabited (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem realize_joint {first : ∀ i, Ω i → Matrix Rows Cols ℝ}
    {second : ∀ i, Ω i → Matrix Cols Cols ℝ} {cost : ∀ i, Ω i → ℝ}
    (hx : ∀ i, Centered (μ i) (first i)) (hy : ∀ i, Centered (μ i) (second i))
    (hc : ∀ i, Integrable (cost i) (μ i))
    (bias : Matrix Rows Cols ℝ) (groups : Finset Group) :
    ∃ draw : ∀ i, Ω i,
      fsq ((∑ i ∈ groups, first i (draw i)) - bias) +
      fsq (∑ i ∈ groups, second i (draw i)) + (∑ i ∈ groups, cost i (draw i)) ≤
      fsq bias + ∑ i ∈ groups, ((∫ x, fsq (first i x) ∂μ i) +
        (∫ x, fsq (second i x) ∂μ i) + ∫ x, cost i x ∂μ i) := by
  induction groups using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => default, ?_⟩
    simp [fsq]
  | @insert i groups hi ih =>
    obtain ⟨draw, hdraw⟩ := ih
    let left := (∑ j ∈ groups, first j (draw j)) - bias
    let right := ∑ j ∈ groups, second j (draw j)
    obtain ⟨hil, hel⟩ := (hx i).shift left
    obtain ⟨hir, her⟩ := (hy i).shift right
    have hboth : Integrable (fun x => fsq (left + first i x) + fsq (right + second i x))
        (μ i) := hil.add hir
    obtain ⟨x, hle⟩ := exists_le_integral (hboth.add (hc i))
    simp only [Pi.add_apply] at hle
    rw [integral_add hboth (hc i), integral_add hil hir, hel, her] at hle
    let next := Function.update draw i x
    have hsame {A : Type} [AddCommMonoid A] (f : ∀ j, Ω j → A) :
        (∑ j ∈ insert i groups, f j (next j)) =
          (∑ j ∈ groups, f j (draw j)) + f i x := by
      rw [Finset.sum_insert hi, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [show next j = draw j from Function.update_of_ne
          (show j ≠ i by rintro rfl; contradiction) _ _]
      · simp [next]
    refine ⟨next, ?_⟩
    rw [hsame first, hsame second, hsame cost, Finset.sum_insert hi, add_sub_right_comm]
    change fsq left + fsq right + _ ≤ _ at hdraw
    change fsq (left + first i x) + fsq (right + second i x) + _ ≤ _
    linarith only [hdraw, hle]

end CubeRadius.Upper
end
