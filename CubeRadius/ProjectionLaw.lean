module

public import CubeRadius.Generators

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace CubeRadius

section Column

variable {ι : Type*} [Fintype ι]

theorem hasLaw_gaussian_weighted_sum (coeff : ι → ℝ) (indices : Finset ι) :
    HasLaw (fun sample : ι → ℝ => ∑ idx ∈ indices, sample idx * coeff idx)
      (gaussianReal 0 (∑ idx ∈ indices, NNReal.mk (coeff idx ^ 2) (sq_nonneg _)))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  classical
  let laws := fun _ : ι => gaussianReal 0 1
  let term := fun (idx : ι) (sample : ι → ℝ) => sample idx * coeff idx
  have hmeas : ∀ idx, Measurable (term idx) :=
    fun idx => (measurable_pi_apply idx).mul_const _
  have hindep : iIndepFun term (Measure.pi laws) :=
    iIndepFun_pi (μ := laws) (X := fun idx val => val * coeff idx) (by fun_prop)
  have hlaw (idx : ι) :
      HasLaw (term idx) (gaussianReal 0 (NNReal.mk (coeff idx ^ 2) (sq_nonneg _)))
        (Measure.pi laws) := by
    have heval : HasLaw (fun sample : ι → ℝ => sample idx) (gaussianReal 0 1)
        (Measure.pi laws) :=
      ⟨(measurable_pi_apply idx).aemeasurable, (measurePreserving_eval laws idx).map_eq⟩
    simpa only [mul_zero, mul_one] using gaussianReal_mul_const heval (coeff idx)
  induction indices using Finset.induction_on with
  | empty =>
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    simp [Measure.map_const, gaussianReal_zero_var]
  | @insert idx indices hout ih =>
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    have hsum : HasLaw (∑ other ∈ indices, term other)
        (gaussianReal 0 (∑ other ∈ indices, NNReal.mk (coeff other ^ 2) (sq_nonneg _)))
        (Measure.pi laws) := by
      rw [show (∑ other ∈ indices, term other) =
        fun sample => ∑ other ∈ indices, sample other * coeff other by
        funext sample
        rw [Finset.sum_apply]]
      exact ih
    have hstep := gaussianReal_add_gaussianReal_of_indepFun
      (hindep.indepFun_finsetSum_of_notMem hmeas hout).symm (hlaw idx) hsum
    simp only [Finset.sum_insert hout]
    simpa only [Pi.add_def, Finset.sum_apply, term, zero_add] using hstep

theorem measurePreserving_gaussian_dot {coeff : ι → ℝ}
    (hunit : ∑ idx, coeff idx ^ 2 = 1) :
    MeasurePreserving (fun sample : ι → ℝ => ∑ idx, sample idx * coeff idx)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) (gaussianReal 0 1) := by
  have hvar : (∑ idx, NNReal.mk (coeff idx ^ 2) (sq_nonneg _)) = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    exact hunit
  have hlaw := hasLaw_gaussian_weighted_sum coeff Finset.univ
  rw [hvar] at hlaw
  exact hlaw.measurePreserving (by fun_prop)

end Column

theorem measurePreserving_columns {Row Col : Type*} [Fintype Row] [Fintype Col]
    (laws : Row × Col → Measure ℝ) [∀ coord, IsProbabilityMeasure (laws coord)] :
    MeasurePreserving (fun sample : Row × Col → ℝ => fun col row => sample (row, col))
      (Measure.pi laws) (Measure.pi fun col => Measure.pi fun row => laws (row, col)) := by
  let flatten := fun (cols : Col → Row → ℝ) (coord : Row × Col) => cols coord.2 coord.1
  let columns := fun (sample : Row × Col → ℝ) (col : Col) (row : Row) => sample (row, col)
  have hm : Measurable flatten := by unfold flatten; fun_prop
  have hc : Measurable columns := by unfold columns; fun_prop
  have hflat : MeasurePreserving flatten
      (Measure.pi fun col => Measure.pi fun row => laws (row, col)) (Measure.pi laws) := by
    refine ⟨hm, (Measure.pi_eq fun sets hsets => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun idx _ => hsets idx)]
    have hpre : flatten ⁻¹' univ.pi sets =
        univ.pi (fun col => univ.pi fun row => sets (row, col)) := by
      ext cols
      simp only [flatten, mem_preimage, mem_pi, mem_univ, forall_true_left, Prod.forall]
      exact forall_comm
    rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
    simp_rw [Measure.pi_pi]
    exact Finset.prod_comm
  refine ⟨hc, ?_⟩
  change Measure.map columns (Measure.pi laws) = _
  rw [← hflat.map_eq, Measure.map_map hc hm, show columns ∘ flatten = id from rfl,
    Measure.map_id]

variable {dim : ℕ}

@[fun_prop]
theorem measurable_evaluation (direction : Vec dim) :
    Measurable (fun sample : Sample dim => evaluation sample direction) := by
  change Measurable (fun sample : Sample dim => fun col : Fin (2 * dim) =>
    ∑ row, sample (row, col) * direction row)
  fun_prop

theorem measurePreserving_evaluation {direction : Vec dim} (hunit : euclidean direction = 1) :
    MeasurePreserving (fun sample : Sample dim => evaluation sample direction)
      (gaussianLaw dim) (Measure.pi fun _ : Fin (2 * dim) => gaussianReal 0 1) := by
  have hsquare : ∑ row, direction row ^ 2 = 1 := by rw [← euclidean_sq, hunit, one_pow]
  have hcols := measurePreserving_columns (fun _ : Entry dim => gaussianReal 0 1)
  have hdots := measurePreserving_pi
    (fun _ : Fin (2 * dim) => Measure.pi fun _ : Fin dim => gaussianReal 0 1)
    (fun _ : Fin (2 * dim) => gaussianReal 0 1)
    (f := fun _ sample => ∑ row, sample row * direction row)
    (fun _ => measurePreserving_gaussian_dot hsquare)
  exact hdots.comp hcols

theorem gaussianLaw_map_evaluation {direction : Vec dim} (hunit : euclidean direction = 1) :
    Measure.map (fun sample => evaluation sample direction) (gaussianLaw dim) =
      Measure.pi (fun _ : Fin (2 * dim) => gaussianReal 0 1) :=
  (measurePreserving_evaluation hunit).map_eq

end CubeRadius

end
