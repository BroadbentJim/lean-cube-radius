module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace CubeRadius

theorem hasDerivAt_stdGaussianPDF (point : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-point * gaussianPDFReal 0 1 point) point := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
  convert ((((hasDerivAt_id' point).pow 2).neg.div_const 2).exp.const_mul
    (√(2 * π))⁻¹) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

theorem integrable_stdGaussian_iff {test : ℝ → ℝ} :
    Integrable test (gaussianReal 0 1) ↔
      Integrable (fun point => gaussianPDFReal 0 1 point * test point) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]

theorem gaussianReal_ibp {test slope : ℝ → ℝ}
    (hderiv : ∀ point, HasDerivAt test (slope point) point)
    (htest : Integrable test (gaussianReal 0 1))
    (hslope : Integrable slope (gaussianReal 0 1))
    (hmul : Integrable (fun point => point * test point) (gaussianReal 0 1)) :
    (∫ point, point * test point ∂gaussianReal 0 1) =
      ∫ point, slope point ∂gaussianReal 0 1 := by
  have hprod : ∀ point, HasDerivAt (fun val => gaussianPDFReal 0 1 val * test val)
      (gaussianPDFReal 0 1 point * slope point -
        gaussianPDFReal 0 1 point * (point * test point)) point := by
    intro point
    convert (hasDerivAt_stdGaussianPDF point).mul (hderiv point) using 1
    ring
  have hleft := integrable_stdGaussian_iff.mp hslope
  have hright := integrable_stdGaussian_iff.mp hmul
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hprod
    (hleft.sub hright) (integrable_stdGaussian_iff.mp htest)
  rw [integral_sub hleft hright, sub_eq_zero] at hzero
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact hzero.symm

theorem integrable_stdGaussian_abs_pow (degree : ℕ) :
    Integrable (fun point : ℝ => |point| ^ degree) (gaussianReal 0 1) := by
  by_cases hzero : degree = 0
  · simp [hzero]
  simpa only [id_eq, Real.norm_eq_abs] using
    (memLp_id_gaussianReal' (μ := 0) (v := 1) degree (by simp)).integrable_norm_pow hzero

theorem integrable_stdGaussian_of_polynomial_growth {test : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable test (gaussianReal 0 1))
    {bound : ℝ} {degree : ℕ}
    (hbound : ∀ point, |test point| ≤ bound * (1 + |point| ^ degree)) :
    Integrable test (gaussianReal 0 1) := by
  have hpow := integrable_stdGaussian_abs_pow degree
  refine (((integrable_const (1 : ℝ)).add hpow).const_mul bound).mono' hmeas ?_
  exact ae_of_all _ fun point => by simpa using hbound point

theorem gaussianReal_ibp_of_polynomial_growth {test slope : ℝ → ℝ}
    (hderiv : ∀ point, HasDerivAt test (slope point) point)
    {bound : ℝ} {degree : ℕ}
    (hgrowth : ∀ point, |test point| + |slope point| ≤ bound * (1 + |point| ^ degree)) :
    (∫ point, point * test point ∂gaussianReal 0 1) =
      ∫ point, slope point ∂gaussianReal 0 1 := by
  have hcont : Continuous test := continuous_iff_continuousAt.mpr fun point =>
    (hderiv point).continuousAt
  have hslope : Measurable slope := by
    rw [show slope = deriv test from funext fun point => (hderiv point).deriv.symm]
    exact measurable_deriv test
  have htest := integrable_stdGaussian_of_polynomial_growth hcont.aestronglyMeasurable
    (bound := bound) (degree := degree) (fun point => (le_add_of_nonneg_right
      (abs_nonneg (slope point))).trans (hgrowth point))
  refine gaussianReal_ibp hderiv htest (integrable_stdGaussian_of_polynomial_growth
    hslope.aestronglyMeasurable (bound := bound) (degree := degree) (fun point =>
      (le_add_of_nonneg_left (abs_nonneg (test point))).trans (hgrowth point))) ?_
  have hterm := (integrable_stdGaussian_abs_pow 1).add
    (integrable_stdGaussian_abs_pow (degree + 1))
  refine (hterm.const_mul bound).mono' (by fun_prop) (ae_of_all _ fun point => ?_)
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  calc
    _ ≤ |point| * (bound * (1 + |point| ^ degree)) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
        (abs_nonneg (slope point))).trans (hgrowth point)) (abs_nonneg _)
    _ = _ := by ring

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurePreserving_update_pi (laws : ι → Measure ℝ)
    [∀ idx, IsProbabilityMeasure (laws idx)] (coord : ι) :
    MeasurePreserving (fun pair : (ι → ℝ) × ℝ => Function.update pair.1 coord pair.2)
      ((Measure.pi laws).prod (laws coord)) (Measure.pi laws) := by
  refine ⟨measurable_update', (Measure.pi_eq fun sets hsets => ?_).symm⟩
  rw [Measure.map_apply measurable_update'
    (MeasurableSet.pi countable_univ fun idx _ => hsets idx)]
  have hpre : (fun pair : (ι → ℝ) × ℝ => Function.update pair.1 coord pair.2) ⁻¹'
      univ.pi sets = (↑(Finset.univ.erase coord) : Set ι).pi sets ×ˢ sets coord := by
    ext pair
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, mem_prod,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hmem
      exact ⟨fun idx hne => by simpa [hne] using hmem idx, by simpa using hmem coord⟩
    · rintro ⟨hother, hcoord⟩ idx
      by_cases heq : idx = coord
      · simpa [heq] using hcoord
      · simpa [heq] using hother idx heq
  rw [hpre, Measure.prod_prod, Measure.pi_pi_finset]
  exact Finset.prod_erase_mul _ (fun idx => laws idx (sets idx)) (Finset.mem_univ coord)

theorem integral_pi_update (laws : ι → Measure ℝ) [∀ idx, IsProbabilityMeasure (laws idx)]
    (coord : ι) {test : (ι → ℝ) → ℝ} (hint : Integrable test (Measure.pi laws)) :
    (∫ sample, test sample ∂Measure.pi laws) =
      ∫ sample, ∫ val, test (Function.update sample coord val) ∂laws coord ∂Measure.pi laws := by
  have hpres := measurePreserving_update_pi laws coord
  have hcomp := (hpres.integrable_comp hint.aestronglyMeasurable).mpr hint
  rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable
    (by rw [hpres.map_eq]; exact hint.aestronglyMeasurable), hpres.map_eq]
  exact integral_prod _ hcomp

local notation "γ" => gaussianReal 0 1
local notation "γπ" => Measure.pi (fun _ : ι => γ)

theorem gaussianPi_ibp (coord : ι) {test slope : (ι → ℝ) → ℝ}
    (hderiv : ∀ sample val, HasDerivAt (fun arg => test (Function.update sample coord arg))
      (slope (Function.update sample coord val)) val)
    (htest : Integrable test γπ) (hslope : Integrable slope γπ)
    (hmul : Integrable (fun sample => sample coord * test sample) γπ) :
    (∫ sample, sample coord * test sample ∂γπ) = ∫ sample, slope sample ∂γπ := by
  have hpres := measurePreserving_update_pi (fun _ : ι => γ) coord
  rw [integral_pi_update _ coord hmul, integral_pi_update _ coord hslope]
  apply integral_congr_ae
  filter_upwards [((hpres.integrable_comp htest.aestronglyMeasurable).mpr htest).prod_right_ae,
    ((hpres.integrable_comp hslope.aestronglyMeasurable).mpr hslope).prod_right_ae,
    ((hpres.integrable_comp hmul.aestronglyMeasurable).mpr hmul).prod_right_ae]
    with sample htest' hslope' hmul'
  simp only [Function.comp_apply, Function.update_self] at hmul' ⊢
  exact gaussianReal_ibp (hderiv sample) htest' hslope' hmul'

theorem gaussianPi_divergence {field diagonal : (ι → ℝ) → ι → ℝ}
    (hderiv : ∀ sample coord val,
      HasDerivAt (fun arg => field (Function.update sample coord arg) coord)
        (diagonal (Function.update sample coord val) coord) val)
    (hfield : ∀ coord, Integrable (fun sample => field sample coord) γπ)
    (hdiag : ∀ coord, Integrable (fun sample => diagonal sample coord) γπ)
    (hmul : ∀ coord, Integrable (fun sample => sample coord * field sample coord) γπ) :
    (∫ sample, ∑ coord, sample coord * field sample coord ∂γπ) =
      ∫ sample, ∑ coord, diagonal sample coord ∂γπ := by
  rw [integral_finsetSum _ (fun coord _ => hmul coord),
    integral_finsetSum _ (fun coord _ => hdiag coord)]
  exact Finset.sum_congr rfl fun coord _ =>
    gaussianPi_ibp coord (fun sample => hderiv sample coord)
      (hfield coord) (hdiag coord) (hmul coord)

theorem hasDerivAt_update_real (sample : ι → ℝ) (coord : ι) (val : ℝ) :
    HasDerivAt (Function.update sample coord) (Pi.single coord 1) val := by
  have hup : Function.update sample coord =
      fun arg : ℝ => sample + (arg - sample coord) • Pi.single coord (1 : ℝ) := by
    ext arg idx
    by_cases heq : idx = coord
    · simp [heq]
    · simp [heq]
  rw [hup]
  simpa only [one_smul] using
    (((hasDerivAt_id' val).sub_const (sample coord)).smul_const
      (Pi.single coord (1 : ℝ) : ι → ℝ)).const_add sample

theorem gaussianPi_ibp_fderiv (coord : ι) {test : (ι → ℝ) → ℝ}
    {gradient : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hderiv : ∀ sample, HasFDerivAt test (gradient sample) sample)
    (htest : Integrable test γπ)
    (hslope : Integrable (fun sample => gradient sample (Pi.single coord 1)) γπ)
    (hmul : Integrable (fun sample => sample coord * test sample) γπ) :
    (∫ sample, sample coord * test sample ∂γπ) =
      ∫ sample, gradient sample (Pi.single coord 1) ∂γπ := by
  apply gaussianPi_ibp coord _ htest hslope hmul
  intro sample val
  exact (hderiv _).comp_hasDerivAt val (hasDerivAt_update_real sample coord val)

theorem gaussianPi_weighted_divergence {field diagonal : (ι → ℝ) → ι → ℝ}
    {weight : (ι → ℝ) → ℝ} {gradient : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hderiv : ∀ sample coord val,
      HasDerivAt (fun arg => field (Function.update sample coord arg) coord)
        (diagonal (Function.update sample coord val) coord) val)
    (hweight : ∀ sample, HasFDerivAt weight (gradient sample) sample)
    (hfield : ∀ coord, Integrable (fun sample => field sample coord * weight sample) γπ)
    (hdiag : ∀ coord, Integrable (fun sample => diagonal sample coord * weight sample +
      field sample coord * gradient sample (Pi.single coord 1)) γπ)
    (hmul : ∀ coord, Integrable
      (fun sample => sample coord * (field sample coord * weight sample)) γπ) :
    (∫ sample, (∑ coord, sample coord * field sample coord) * weight sample ∂γπ) =
      ∫ sample, (∑ coord, diagonal sample coord) * weight sample +
        gradient sample (field sample) ∂γπ := by
  have hsum (sample : ι → ℝ) : (∑ coord, field sample coord • Pi.single coord (1 : ℝ)) =
      field sample := by
    ext idx
    simp [Finset.sum_apply, Pi.single_apply]
  have hgrad (sample : ι → ℝ) : gradient sample (field sample) =
      ∑ coord, field sample coord * gradient sample (Pi.single coord 1) := by
    rw [← hsum sample, map_sum]
    simp only [map_smul, smul_eq_mul, hsum sample]
  simp_rw [Finset.sum_mul, mul_assoc, hgrad, ← Finset.sum_add_distrib]
  refine gaussianPi_divergence
    (field := fun sample coord => field sample coord * weight sample)
    (diagonal := fun sample coord => diagonal sample coord * weight sample +
      field sample coord * gradient sample (Pi.single coord 1)) ?_ hfield hdiag hmul
  intro sample coord val
  exact (hderiv sample coord val).fun_mul
    ((hweight _).comp_hasDerivAt val (hasDerivAt_update_real sample coord val))

omit [DecidableEq ι] in
theorem integrable_gaussianPi_norm_pow (degree : ℕ) :
    Integrable (fun sample : ι → ℝ => ‖sample‖ ^ degree) γπ := by
  by_cases hzero : degree = 0
  · simp [hzero]
  have hint : Integrable (fun sample : ι → ℝ => ∑ coord, |sample coord| ^ degree) γπ := by
    apply integrable_finsetSum
    intro coord _
    have hpres := measurePreserving_eval (fun _ : ι => γ) coord
    have hpow := integrable_stdGaussian_abs_pow degree
    exact (hpres.integrable_comp hpow.aestronglyMeasurable).mpr hpow
  refine hint.mono' (by fun_prop) (ae_of_all _ fun sample => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    have hz : sample = 0 := Subsingleton.elim _ _
    simp [hz, hzero]
  | inr hne =>
    obtain ⟨coord, hmem, hmax⟩ := Finset.univ.exists_max_image
      (fun idx => |sample idx|) Finset.univ_nonempty
    have hnorm : ‖sample‖ ≤ |sample coord| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun idx => by
        simpa only [Real.norm_eq_abs] using hmax idx (Finset.mem_univ idx)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm degree).trans
      (Finset.single_le_sum (fun idx _ => pow_nonneg (abs_nonneg (sample idx)) degree) hmem)

omit [DecidableEq ι] in
theorem integrable_gaussianPi_of_polynomial_growth {test : (ι → ℝ) → ℝ}
    (hmeas : AEStronglyMeasurable test γπ) {bound : ℝ} {degree : ℕ}
    (hbound : ∀ sample, |test sample| ≤ bound * (1 + ‖sample‖ ^ degree)) :
    Integrable test γπ := by
  have hpow := integrable_gaussianPi_norm_pow (ι := ι) degree
  refine (((integrable_const (1 : ℝ)).add hpow).const_mul bound).mono' hmeas ?_
  exact ae_of_all _ fun sample => by simpa using hbound sample

end Pi

section Matrix

open scoped Matrix.Norms.Frobenius

variable {Row Col : Type*} [Fintype Row] [Fintype Col]

def gaussianSampleMatrix : (Row × Col → ℝ) ≃L[ℝ] Matrix Row Col ℝ :=
  ((LinearEquiv.curry ℝ ℝ Row Col).trans (Matrix.ofLinearEquiv ℝ)).toContinuousLinearEquiv

@[simp]
theorem gaussianSampleMatrix_apply (sample : Row × Col → ℝ) (row : Row) (col : Col) :
    gaussianSampleMatrix sample row col = sample (row, col) := rfl

variable [DecidableEq Row] [DecidableEq Col]

@[simp]
theorem gaussianSampleMatrix_single (coord : Row × Col) :
    gaussianSampleMatrix (Pi.single coord (1 : ℝ)) = Matrix.single coord.1 coord.2 1 := by
  obtain ⟨row, col⟩ := coord
  ext idx jdx
  simp [Pi.single_apply, Matrix.single_apply, eq_comm]

local notation "γπ" => Measure.pi (fun _ : Row × Col => gaussianReal 0 1)
local notation "mat" => gaussianSampleMatrix (Row := Row) (Col := Col)

theorem gaussianMatrix_weighted_divergence
    {field : Matrix Row Col ℝ → Matrix Row Col ℝ}
    {weight : Matrix Row Col ℝ → ℝ}
    {gradient : Matrix Row Col ℝ → Matrix Row Col ℝ →L[ℝ] ℝ}
    (hdiff : Differentiable ℝ field)
    (hweight : ∀ point, HasFDerivAt weight (gradient point) point)
    (hfield : ∀ row col, Integrable
      (fun sample => field (mat sample) row col * weight (mat sample)) γπ)
    (hdiag : ∀ row col, Integrable (fun sample =>
      fderiv ℝ field (mat sample) (Matrix.single row col 1) row col * weight (mat sample) +
        field (mat sample) row col * gradient (mat sample) (Matrix.single row col 1)) γπ)
    (hmul : ∀ row col, Integrable (fun sample =>
      sample (row, col) * (field (mat sample) row col * weight (mat sample))) γπ) :
    (∫ sample, (∑ row, ∑ col, mat sample row col * field (mat sample) row col) *
        weight (mat sample) ∂γπ) =
      ∫ sample, (∑ row, ∑ col, fderiv ℝ field (mat sample) (Matrix.single row col 1) row col) *
        weight (mat sample) + gradient (mat sample) (field (mat sample)) ∂γπ := by
  let flat := fun sample : Row × Col → ℝ => (mat).symm (field (mat sample))
  let diag := fun (sample : Row × Col → ℝ) (coord : Row × Col) =>
    fderiv ℝ field (mat sample) (Matrix.single coord.1 coord.2 1) coord.1 coord.2
  let grad := fun sample => (gradient (mat sample)).comp (mat).toContinuousLinearMap
  have hflat (sample : Row × Col → ℝ) (coord : Row × Col) (val : ℝ) :
      HasDerivAt (fun arg => flat (Function.update sample coord arg) coord)
        (diag (Function.update sample coord val) coord) val := by
    let entry := (Matrix.entryLinearMap ℝ ℝ coord.1 coord.2).toContinuousLinearMap
    have hup := (mat).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt val
      (hasDerivAt_update_real sample coord val)
    have hcomp := entry.hasFDerivAt.comp_hasDerivAt val
      ((hdiff _).hasFDerivAt.comp_hasDerivAt val hup)
    dsimp only [diag]
    rw [← gaussianSampleMatrix_single coord]
    exact hcomp
  have hgrad (sample : Row × Col → ℝ) (coord : Row × Col) :
      grad sample (Pi.single coord 1) = gradient (mat sample) (Matrix.single coord.1 coord.2 1) := by
    simp [grad]
  have hgrad' (sample : Row × Col → ℝ) :
      grad sample (flat sample) = gradient (mat sample) (field (mat sample)) := by
    simp [grad, flat]
  have heq := gaussianPi_weighted_divergence (field := flat) (diagonal := diag)
    (weight := weight ∘ mat) (gradient := grad) hflat
    (fun sample => (hweight _).comp sample (mat).toContinuousLinearMap.hasFDerivAt)
    (fun coord => hfield coord.1 coord.2) (fun coord => by
      simp_rw [hgrad]
      exact hdiag coord.1 coord.2) (fun coord => hmul coord.1 coord.2)
  simp_rw [Fintype.sum_prod_type, hgrad'] at heq
  exact heq

end Matrix

section Threshold

local notation "γ" => gaussianReal 0 1

theorem stdGaussian_neg_preserving :
    MeasurePreserving (MeasurableEquiv.neg ℝ) γ γ :=
  ⟨(MeasurableEquiv.neg ℝ).measurable, by
    change Measure.map (fun point => -point) γ = γ
    rw [gaussianReal_map_neg, neg_zero]⟩

theorem integral_stdGaussian_upper_tail (level : ℝ) :
    (∫ point in Ioi level, point ∂γ) = gaussianPDFReal 0 1 level := by
  have hderiv (point : ℝ) : HasDerivAt (fun val => -gaussianPDFReal 0 1 val)
      (gaussianPDFReal 0 1 point * point) point := by
    simpa only [neg_mul, neg_neg, mul_comm] using! (hasDerivAt_stdGaussianPDF point).neg
  have hint : Integrable (fun point => gaussianPDFReal 0 1 point * point) :=
    integrable_stdGaussian_iff.mp
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := level)
    (fun point _ => hderiv point) hint.integrableOn (integrable_gaussianPDFReal 0 1).neg.integrableOn
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ← Set.indicator_mul_right]
  rw [integral_indicator measurableSet_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun point _ => hderiv point) hint.integrableOn hlim]
  simp

def gaussianThreshold (cut point : ℝ) : ℝ :=
  let height := min (max (|point| - cut) 0) 1
  if point < 0 then -height else height

def gaussianThresholdMoment (cut : ℝ) : ℝ :=
  ∫ point, point * gaussianThreshold cut point ∂γ

theorem abs_gaussianThreshold (cut point : ℝ) :
    |gaussianThreshold cut point| = min (max (|point| - cut) 0) 1 := by
  have hnonneg : 0 ≤ min (max (|point| - cut) 0) 1 :=
    le_min (le_max_right _ _) zero_le_one
  unfold gaussianThreshold
  split <;> simp only [abs_neg, abs_of_nonneg hnonneg]

theorem abs_gaussianThreshold_le_one (cut point : ℝ) :
    |gaussianThreshold cut point| ≤ 1 := by
  rw [abs_gaussianThreshold]
  exact min_le_right _ _

theorem mul_gaussianThreshold (cut point : ℝ) :
    point * gaussianThreshold cut point = |point| * |gaussianThreshold cut point| := by
  rw [abs_gaussianThreshold]
  by_cases hneg : point < 0
  · simp [gaussianThreshold, hneg, abs_of_neg hneg]
  · simp [gaussianThreshold, hneg, abs_of_nonneg (le_of_not_gt hneg)]

theorem lipschitzWith_abs_gaussianThreshold (cut : ℝ) :
    LipschitzWith 1 (fun point => |gaussianThreshold cut point|) := by
  simp_rw [abs_gaussianThreshold]
  have hlip : LipschitzWith 1 (fun point : ℝ => |point| - cut) := by
    apply LipschitzWith.of_dist_le_mul
    intro left right
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using
      abs_abs_sub_abs_le_abs_sub left right
  exact (hlip.max_const 0).min_const 1

@[fun_prop]
theorem measurable_gaussianThreshold (cut : ℝ) : Measurable (gaussianThreshold cut) := by
  unfold gaussianThreshold
  dsimp only
  apply Measurable.ite
  · exact measurableSet_Iio
  · fun_prop
  · fun_prop

theorem integrable_gaussianThreshold (cut : ℝ) : Integrable (gaussianThreshold cut) γ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun point => ?_)
  exact abs_gaussianThreshold_le_one cut point

theorem integrable_mul_gaussianThreshold (cut : ℝ) :
    Integrable (fun point => point * gaussianThreshold cut point) γ := by
  have hint : Integrable (fun point : ℝ => |point|) γ :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  refine hint.mono' (by fun_prop) (ae_of_all _ fun point => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_gaussianThreshold_le_one _ _)

theorem integral_abs_gaussianThreshold_le {cut : ℝ} (hcut : 0 < cut) :
    (∫ point, |gaussianThreshold cut point| ∂γ) ≤ gaussianThresholdMoment cut / cut := by
  rw [le_div_iff₀ hcut, ← integral_mul_const]
  refine integral_mono ((integrable_gaussianThreshold cut).abs.mul_const cut)
    (integrable_mul_gaussianThreshold cut) fun point => ?_
  rw [mul_gaussianThreshold, mul_comm]
  rcases le_total cut |point| with hle | hle
  · exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · simp [abs_gaussianThreshold, max_eq_right (sub_nonpos.mpr hle)]

theorem integral_gaussianThreshold_eq_zero {cut : ℝ} (hcut : 0 ≤ cut) :
    (∫ point, gaussianThreshold cut point ∂γ) = 0 := by
  have hodd : ∀ point, gaussianThreshold cut (-point) = -gaussianThreshold cut point := by
    intro point
    rcases lt_trichotomy point 0 with hneg | heq | hpos
    · simp [gaussianThreshold, hneg, hneg.not_gt]
    · simp [heq, gaussianThreshold, max_eq_right (neg_nonpos.mpr hcut)]
    · simp [gaussianThreshold, hpos, hpos.not_gt]
  have hsym := stdGaussian_neg_preserving.integral_comp' (gaussianThreshold cut)
  change (∫ point, gaussianThreshold cut (-point) ∂γ) = _ at hsym
  simp_rw [hodd, integral_neg] at hsym
  linarith

theorem gaussianThresholdMoment_lower {cut : ℝ} (hcut : 0 ≤ cut) :
    √(2 / π) * exp (-(cut + 1) ^ 2 / 2) ≤ gaussianThresholdMoment cut := by
  let tail := (Ioi (cut + 1)).indicator (fun point : ℝ => point)
  have hint : Integrable tail γ :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).indicator measurableSet_Ioi
  have hneg : Integrable (fun point => tail (-point)) γ :=
    (stdGaussian_neg_preserving.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hsym : (∫ point, tail (-point) ∂γ) = ∫ point, tail point ∂γ :=
    stdGaussian_neg_preserving.integral_comp' tail
  have hcomp : (∫ point, tail point + tail (-point) ∂γ) ≤ gaussianThresholdMoment cut := by
    refine integral_mono (hint.add hneg) (integrable_mul_gaussianThreshold cut) fun point => ?_
    change tail point + tail (-point) ≤ point * gaussianThreshold cut point
    rw [mul_gaussianThreshold]
    by_cases hpos : cut + 1 < point
    · have hpoint : 0 ≤ point := by linarith
      have hnot : ¬cut + 1 < -point := by linarith
      simp [tail, hpos, hnot, abs_gaussianThreshold, abs_of_nonneg hpoint,
        min_eq_right ((show 1 ≤ point - cut by linarith).trans (le_max_left _ _))]
    by_cases hneg' : cut + 1 < -point
    · have hpoint : point ≤ 0 := by linarith
      simp [tail, hpos, hneg', abs_gaussianThreshold, abs_of_nonpos hpoint,
        min_eq_right ((show 1 ≤ -point - cut by linarith).trans (le_max_left _ _))]
    · simp only [tail, indicator_of_notMem (show point ∉ Ioi (cut + 1) from hpos),
        indicator_of_notMem (show -point ∉ Ioi (cut + 1) from hneg'), add_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hconst : 2 * (√(2 * π))⁻¹ = √(2 / π) := by
    calc
      _ = √((2 : ℝ) ^ 2) / √(2 * π) := by rw [sqrt_sq (by norm_num), div_eq_mul_inv]
      _ = √(2 / π) := by
        rw [← sqrt_div (sq_nonneg _)]
        congr 1
        field_simp
  rw [integral_add hint hneg, hsym, ← two_mul] at hcomp
  unfold tail at hcomp
  rw [integral_indicator measurableSet_Ioi, integral_stdGaussian_upper_tail] at hcomp
  simpa only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, ← mul_assoc, hconst] using hcomp

theorem gaussianThresholdMoment_pos {cut : ℝ} (hcut : 0 ≤ cut) :
    0 < gaussianThresholdMoment cut :=
  lt_of_lt_of_le (by positivity) (gaussianThresholdMoment_lower hcut)

end Threshold

end CubeRadius

end
