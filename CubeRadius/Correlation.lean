module

public import CubeRadius.GaussianBasic
public import CubeRadius.ProjectionLaw
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CubeRadius.Correlation

variable {ι : Type*} [Fintype ι]

local notation "γ" => gaussianReal 0 1
local notation "γπ" => Measure.pi (fun _ : ι => γ)

def proj (coeff sample : ι → ℝ) : ℝ := ∑ idx, sample idx * coeff idx

@[fun_prop]
theorem measurable_proj (coeff : ι → ℝ) : Measurable (proj coeff) := by
  unfold proj
  fun_prop

def mass (coeff : ι → ℝ) : ℝ≥0 :=
  ∑ idx, NNReal.mk (coeff idx ^ 2) (sq_nonneg _)

theorem mass_coe (coeff : ι → ℝ) :
    (mass coeff : ℝ) = ∑ idx, coeff idx ^ 2 := NNReal.coe_sum _ _

theorem law_proj (coeff : ι → ℝ) : HasLaw (proj coeff) (gaussianReal 0 (mass coeff)) γπ :=
  hasLaw_gaussian_weighted_sum coeff Finset.univ

theorem unit_law {coeff : ι → ℝ} (hunit : ∑ idx, coeff idx ^ 2 = 1) :
    HasLaw (proj coeff) γ γπ :=
  (measurePreserving_gaussian_dot hunit).hasLaw

theorem integrable_proj (coeff : ι → ℝ) : Integrable (proj coeff) γπ :=
  (law_proj coeff).integrable ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)

theorem charFun_proj_add {left right : ι → ℝ}
    (horth : ∑ idx, left idx * right idx = 0) :
    charFun ((γπ).map (fun sample => proj left sample + proj right sample)) 1 =
      charFun ((γπ).map (proj left)) 1 * charFun ((γπ).map (proj right)) 1 := by
  have hsum : (fun sample => proj left sample + proj right sample) = proj (left + right) := by
    ext sample
    simp [proj, mul_add, Finset.sum_add_distrib]
  have hmass : mass (left + right) = mass left + mass right := by
    apply NNReal.eq
    simp only [NNReal.coe_add, mass_coe, Pi.add_apply, add_sq, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  rw [hsum, (law_proj _).map_eq, (law_proj left).map_eq, (law_proj right).map_eq, hmass]
  have hconv := gaussianReal_conv_gaussianReal
    (m₁ := 0) (m₂ := 0) (v₁ := mass left) (v₂ := mass right)
  rw [zero_add] at hconv
  rw [← hconv, charFun_conv]

theorem indep_proj {left right : ι → ℝ}
    (horth : ∑ idx, left idx * right idx = 0) :
    IndepFun (proj left) (proj right) γπ := by
  rw [indepFun_iff_charFunDual_prod (measurable_proj _).aemeasurable
    (measurable_proj _).aemeasurable]
  intro linear
  simp only [charFunDual_eq_charFun_map_one]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  let first := linear.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let second := linear.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hscale (func : ℝ →L[ℝ] ℝ) (coeff : ι → ℝ) :
      func ∘ proj coeff = proj (func 1 • coeff) := by
    ext sample
    change func (proj coeff sample) = _
    rw [show func (proj coeff sample) = proj coeff sample * func 1 by
      simpa using func.map_smul (proj coeff sample) (1 : ℝ)]
    simp only [proj, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun idx _ => by ring
  have hsplit : linear ∘ (fun sample => (proj left sample, proj right sample)) =
      fun sample => (first ∘ proj left) sample + (second ∘ proj right) sample := by
    ext sample
    change linear (proj left sample, proj right sample) =
      linear (proj left sample, 0) + linear (0, proj right sample)
    rw [← map_add]
    simp
  rw [hsplit, hscale first left, hscale second right]
  apply charFun_proj_add
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ idx, (first 1 * second 1) * (left idx * right idx) :=
      Finset.sum_congr rfl fun idx _ => by ring
    _ = 0 := by rw [← Finset.mul_sum, horth, mul_zero]

theorem indep_residual {left : ι → ℝ} (hunit : ∑ idx, left idx ^ 2 = 1) (right : ι → ℝ) :
    IndepFun (proj left)
      (fun sample => proj right sample - proj left right * proj left sample) γπ := by
  have heq : (fun sample => proj right sample - proj left right * proj left sample) =
      proj (right - proj left right • left) := by
    ext sample
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => by ring
  rw [heq]
  apply indep_proj
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  calc
    _ = proj left right * (∑ idx, left idx ^ 2) := by rw [hunit, mul_one]; simp [proj, mul_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ => by ring

def response (cut : ℝ) (row : ι → ℝ) := gaussianThreshold cut ∘ proj row

@[fun_prop]
theorem measurable_response (cut : ℝ) (row : ι → ℝ) : Measurable (response cut row) :=
  (measurable_gaussianThreshold cut).comp (measurable_proj row)

theorem response_memLp (cut : ℝ) (row : ι → ℝ) :
    MemLp (response cut row) 2 γπ :=
  MemLp.of_bound (measurable_response cut row).aestronglyMeasurable 1
    (ae_of_all _ fun _ => abs_gaussianThreshold_le_one _ _)

theorem integral_response {cut : ℝ} (hcut : 0 ≤ cut) {row : ι → ℝ}
    (hunit : ∑ idx, row idx ^ 2 = 1) :
    (∫ sample, response cut row sample ∂γπ) = 0 :=
  ((unit_law hunit).integral_comp (integrable_gaussianThreshold cut).aestronglyMeasurable).trans
    (integral_gaussianThreshold_eq_zero hcut)

theorem integral_response_mul_proj {cut : ℝ} (hcut : 0 ≤ cut) {left : ι → ℝ}
    (hunit : ∑ idx, left idx ^ 2 = 1) (right : ι → ℝ) :
    (∫ sample, response cut left sample * proj right sample ∂γπ) =
      proj left right * gaussianThresholdMoment cut := by
  let residual := fun sample => proj right sample - proj left right * proj left sample
  have hind : IndepFun (response cut left) residual γπ :=
    (indep_residual hunit right).comp (measurable_gaussianThreshold cut) measurable_id
  have hint : Integrable residual γπ :=
    (integrable_proj right).sub ((integrable_proj left).const_mul (proj left right))
  have hresp := (response_memLp cut left).integrable (by norm_num)
  have hmoment : (∫ sample, proj left sample * response cut left sample ∂γπ) =
      gaussianThresholdMoment cut :=
    (unit_law hunit).integral_comp (integrable_mul_gaussianThreshold cut).aestronglyMeasurable
  have hsplit (sample : ι → ℝ) : response cut left sample * proj right sample =
      response cut left sample * residual sample +
        proj left right * (proj left sample * response cut left sample) := by
    unfold residual
    ring
  have hfirst : Integrable (fun sample => response cut left sample * residual sample) γπ :=
    hind.integrable_mul hresp hint
  have hsecond : Integrable (fun sample => proj left sample * response cut left sample) γπ :=
    (unit_law hunit).integrable_comp (integrable_mul_gaussianThreshold cut)
  simp_rw [hsplit]
  rw [integral_add hfirst (hsecond.const_mul _),
    hind.integral_fun_mul_eq_mul_integral hresp.aestronglyMeasurable hint.aestronglyMeasurable,
    integral_response hcut hunit, zero_mul, zero_add, integral_const_mul, hmoment]

def rowLength (row : ι → ℝ) : ℝ := Real.sqrt (∑ idx, row idx ^ 2)

def unitRow (row : ι → ℝ) (idx : ι) : ℝ := row idx / rowLength row

def correction (cut : ℝ) (row sample : ι → ℝ) : ℝ :=
  rowLength row / gaussianThresholdMoment cut * response cut (unitRow row) sample

theorem rowLength_nonneg (row : ι → ℝ) : 0 ≤ rowLength row := Real.sqrt_nonneg _

theorem rowLength_sq (row : ι → ℝ) : rowLength row ^ 2 = ∑ idx, row idx ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rowLength_eq_zero {row : ι → ℝ} (hzero : rowLength row = 0) : row = 0 := by
  have hsum : ∑ idx, row idx ^ 2 = 0 := by rw [← rowLength_sq, hzero, zero_pow (by decide)]
  ext idx
  have heq := (Finset.sum_eq_zero_iff_of_nonneg (fun other _ => sq_nonneg (row other))).mp
    hsum idx (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp heq

theorem unitRow_sq {row : ι → ℝ} (hnz : rowLength row ≠ 0) :
    ∑ idx, unitRow row idx ^ 2 = 1 := by
  simp only [unitRow, div_pow, ← Finset.sum_div, ← rowLength_sq]
  exact div_self (pow_ne_zero _ hnz)

theorem correction_formula (cut : ℝ) (row sample : ι → ℝ) :
    correction cut row sample = rowLength row / gaussianThresholdMoment cut *
      gaussianThreshold cut ((∑ idx, sample idx * row idx) / rowLength row) := by
  simp [correction, response, proj, unitRow, ← mul_div_assoc, ← Finset.sum_div]

theorem correction_memLp (cut : ℝ) (row : ι → ℝ) : MemLp (correction cut row) 2 γπ :=
  (response_memLp cut (unitRow row)).const_mul _

theorem integral_correction {cut : ℝ} (hcut : 0 ≤ cut) (row : ι → ℝ) :
    (∫ sample, correction cut row sample ∂γπ) = 0 := by
  unfold correction
  by_cases hz : rowLength row = 0
  · simp [hz]
  rw [integral_const_mul, integral_response hcut (unitRow_sq hz), mul_zero]

theorem integral_correction_mul_proj {cut : ℝ} (hcut : 0 ≤ cut) (row other : ι → ℝ) :
    (∫ sample, correction cut row sample * proj other sample ∂γπ) = proj row other := by
  by_cases hz : rowLength row = 0
  · have hz' := rowLength_eq_zero hz
    simp only [correction, hz, zero_div, zero_mul, integral_zero]
    simp [hz', proj]
  have hproj : proj (unitRow row) other = proj row other / rowLength row := by
    simp [proj, unitRow, ← mul_div_assoc, ← Finset.sum_div]
  unfold correction
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_response_mul_proj hcut (unitRow_sq hz), hproj]
  have hm := (gaussianThresholdMoment_pos hcut).ne'
  field_simp

theorem integral_correction_mul_coord {cut : ℝ} (hcut : 0 ≤ cut) (row : ι → ℝ) (coord : ι) :
    (∫ sample, correction cut row sample * sample coord ∂γπ) = row coord := by
  classical
  simpa [proj, Pi.single_apply] using integral_correction_mul_proj hcut row
    (Pi.single coord (1 : ℝ))

theorem integral_abs_correction_le {cut : ℝ} (hcut : 0 < cut) (row : ι → ℝ) :
    (∫ sample, |correction cut row sample| ∂γπ) ≤ rowLength row / cut := by
  have hm := gaussianThresholdMoment_pos hcut.le
  have hlen := rowLength_nonneg row
  by_cases hz : rowLength row = 0
  · simp [correction, hz]
  have heq : (∫ sample, |response cut (unitRow row) sample| ∂γπ) =
      ∫ point, |gaussianThreshold cut point| ∂γ :=
    (unit_law (unitRow_sq hz)).integral_comp
      (integrable_gaussianThreshold cut).abs.aestronglyMeasurable
  simp only [correction, abs_mul, abs_of_nonneg (div_nonneg hlen hm.le)]
  rw [integral_const_mul, heq]
  refine (mul_le_mul_of_nonneg_left (integral_abs_gaussianThreshold_le hcut)
    (div_nonneg hlen hm.le)).trans_eq ?_
  field_simp

theorem integral_abs_proj_le_one {row : ι → ℝ} (hunit : ∑ idx, row idx ^ 2 = 1) :
    (∫ sample, |proj row sample| ∂γπ) ≤ 1 := by
  rw [(show (∫ sample, |proj row sample| ∂γπ) = ∫ point : ℝ, |point| ∂γ from
    (unit_law hunit).integral_comp (f := fun point : ℝ => |point|) (by fun_prop))]
  have hsquare : (∫ point : ℝ, point ^ 2 ∂γ) = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hvar
    simpa using hvar
  have hint : Integrable (fun point : ℝ => point ^ 2) γ := by
    simpa only [sq_abs] using integrable_stdGaussian_abs_pow 2
  have habs : Integrable (fun point : ℝ => |point|) γ := by
    simpa using integrable_stdGaussian_abs_pow 1
  have hbound : (∫ point : ℝ, 2 * |point| ∂γ) ≤ ∫ point : ℝ, point ^ 2 + 1 ∂γ := by
    refine integral_mono (habs.const_mul _) (hint.add (integrable_const _)) fun point => ?_
    nlinarith [sq_nonneg (|point| - 1), sq_abs point]
  rw [integral_const_mul, integral_add hint (integrable_const _), hsquare] at hbound
  simp only [integral_const, probReal_univ, one_smul] at hbound
  linarith

theorem abs_covariance_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {law : Measure Ω} [IsProbabilityMeasure law] {first second : Ω → ℝ}
    (hfirst : MemLp first 2 law) (hsecond : MemLp second 2 law)
    (hrange : ∀ point, first point ∈ Set.Icc (0 : ℝ) 1) :
    |cov[first, second; law]| ≤ ∫ point, |second point| ∂law := by
  have hmean : (∫ point, first point ∂law) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun point => (hrange point).1, ?_⟩
    simpa using integral_mono (hfirst.integrable (by norm_num)) (integrable_const (1 : ℝ))
      (fun point => (hrange point).2)
  let mean := ∫ point, first point ∂law
  have hprod := hfirst.integrable_mul hsecond
  have hint := (hsecond.integrable (by norm_num)).const_mul mean
  have heq : cov[first, second; law] =
      ∫ point, (first point - mean) * second point ∂law := by
    simp_rw [sub_mul]
    rw [covariance_eq_sub hfirst hsecond,
      integral_sub (show Integrable (fun point => first point * second point) law from hprod) hint,
      integral_const_mul]
    rfl
  rw [heq]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun point => abs_nonneg _) (hsecond.integrable (by norm_num)).abs ?_)
  filter_upwards with point
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have hpoint := hrange point
  change 0 ≤ mean ∧ mean ≤ 1 at hmean
  exact abs_le.mpr ⟨by linarith [hpoint.1], by linarith [hpoint.2]⟩

theorem covariance_abs_response_le (cut : ℝ) {left : ι → ℝ}
    (hunit : ∑ idx, left idx ^ 2 = 1) (right : ι → ℝ) :
    |cov[fun sample => |response cut left sample|,
        fun sample => |response cut right sample|; γπ]| ≤ |proj left right| := by
  let residual := fun sample => proj right sample - proj left right * proj left sample
  let height := fun point => |gaussianThreshold cut point|
  let first := height ∘ proj left
  let second := height ∘ proj right
  let rest := height ∘ residual
  have hheight : Measurable height := (lipschitzWith_abs_gaussianThreshold cut).continuous.measurable
  have hind : IndepFun first rest γπ := (indep_residual hunit right).comp hheight hheight
  have hfirst : MemLp first 2 γπ := (response_memLp cut left).abs
  have hsecond : MemLp second 2 γπ := (response_memLp cut right).abs
  have hrest : MemLp rest 2 γπ := by
    have hmeas : Measurable residual := by unfold residual; fun_prop
    refine MemLp.of_bound (hheight.comp hmeas).aestronglyMeasurable 1 (ae_of_all _ fun sample => ?_)
    change ‖|gaussianThreshold cut (residual sample)|‖ ≤ 1
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_gaussianThreshold_le_one _ _
  change |cov[first, second; γπ]| ≤ _
  have hcov : cov[first, second - rest; γπ] = cov[first, second; γπ] := by
    rw [covariance_sub_right hfirst hsecond hrest, hind.covariance_eq_zero hfirst hrest, sub_zero]
  rw [← hcov]
  refine (abs_covariance_le_integral hfirst (hsecond.sub hrest)
    (fun _ => ⟨abs_nonneg _, abs_gaussianThreshold_le_one _ _⟩)).trans ?_
  have hbound (sample : ι → ℝ) : |(second - rest) sample| ≤
      |proj left right| * |proj left sample| := by
    have hlip := (lipschitzWith_abs_gaussianThreshold cut).dist_le_mul
      (proj right sample) (residual sample)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, residual,
      sub_sub_cancel, abs_mul] at hlip
    exact hlip
  refine (integral_mono (hsecond.sub hrest |>.integrable (by norm_num) |>.abs)
    ((integrable_proj left).abs.const_mul _) hbound).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (integral_abs_proj_le_one hunit)

theorem covariance_abs_correction_le {cut : ℝ} (hcut : 0 ≤ cut) (left right : ι → ℝ) :
    |cov[fun sample => |correction cut left sample|,
        fun sample => |correction cut right sample|; γπ]| ≤
      |proj left right| / gaussianThresholdMoment cut ^ 2 := by
  have hm := gaussianThresholdMoment_pos hcut
  by_cases hleft : rowLength left = 0
  · simp only [correction, hleft, zero_div, zero_mul, abs_zero, covariance_const_left]
    positivity
  by_cases hright : rowLength right = 0
  · simp only [correction, hright, zero_div, zero_mul, abs_zero, covariance_const_right]
    positivity
  have hscale : proj (unitRow left) (unitRow right) =
      proj left right / (rowLength left * rowLength right) := by
    simp only [proj, unitRow, div_mul_div_comm, ← Finset.sum_div, mul_comm (rowLength right)]
  simp only [correction, abs_mul, covariance_const_mul_left, covariance_const_mul_right,
    abs_abs]
  have hlen := (rowLength_nonneg left).lt_of_ne (Ne.symm hleft)
  have hren := (rowLength_nonneg right).lt_of_ne (Ne.symm hright)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (covariance_abs_response_le cut (unitRow_sq hleft) (unitRow right))
    (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
  simp only [hscale, abs_div, abs_mul, abs_of_pos hlen, abs_of_pos hren, abs_of_pos hm]
  field_simp

section Group

open Matrix

variable {κ : Type*} [Fintype κ]

def groupCorrection (cut : ℝ) (rows : Matrix κ ι ℝ) (sample : ι → ℝ) (idx : κ) : ℝ :=
  correction cut (rows idx) sample

theorem integrable_correction_mul_coord (cut : ℝ) (row : ι → ℝ) (coord : ι) :
    Integrable (fun sample => correction cut row sample * sample coord) γπ := by
  have hcoord : MemLp (fun sample : ι → ℝ => sample coord) 2 γπ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => γ) coord)
  exact (correction_memLp cut row).integrable_mul hcoord

theorem groupCorrection_mean {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ) :
    Integrable (groupCorrection cut rows) γπ ∧
      (∫ sample, groupCorrection cut rows sample ∂γπ) = 0 := by
  classical
  have hsum : groupCorrection cut rows = fun sample =>
      ∑ idx, correction cut (rows idx) sample • (Pi.single idx 1 : κ → ℝ) := by
    ext sample idx
    simp [groupCorrection, Finset.sum_apply, Pi.single_apply]
  have hint (idx : κ) : Integrable
      (fun sample => correction cut (rows idx) sample • (Pi.single idx 1 : κ → ℝ)) γπ :=
    ((correction_memLp cut _).integrable (by norm_num)).smul_const _
  rw [hsum]
  refine ⟨integrable_finsetSum _ (fun idx _ => hint idx), ?_⟩
  rw [integral_finsetSum _ (fun idx _ => hint idx)]
  simp [integral_smul_const, integral_correction hcut]

omit [Fintype κ] in
theorem groupCorrection_outer {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ) :
    Matrix.of (fun row col =>
      ∫ sample, vecMulVec (groupCorrection cut rows sample) sample row col ∂γπ) = rows := by
  ext row col
  exact integral_correction_mul_coord hcut (rows row) col

private theorem integral_group_expansion {Space : Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [CompleteSpace Space]
    {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ) (basis : κ → ι → Space) :
    (∫ sample, ∑ row, ∑ col, (correction cut (rows row) sample * sample col) •
      basis row col ∂γπ) = ∑ row, ∑ col, rows row col • basis row col := by
  have hint (row : κ) (col : ι) := (integrable_correction_mul_coord cut (rows row) col).smul_const
    (basis row col)
  have hrow (row : κ) : Integrable (fun sample =>
      ∑ col, (correction cut (rows row) sample * sample col) • basis row col) γπ :=
    integrable_finsetSum _ fun col _ => hint row col
  rw [integral_finsetSum _ (fun row _ => hrow row)]
  refine Finset.sum_congr rfl fun row _ => ?_
  rw [integral_finsetSum _ (fun col _ => hint row col)]
  simp only [integral_smul_const, integral_correction_mul_coord hcut]

open scoped Matrix.Norms.Frobenius in
theorem groupCorrection_outer_integral {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ) :
    (∫ sample, vecMulVec (groupCorrection cut rows sample) sample ∂γπ) = rows := by
  classical
  have hsum (sample : ι → ℝ) : vecMulVec (groupCorrection cut rows sample) sample =
      ∑ row, ∑ col, (correction cut (rows row) sample * sample col) •
        Matrix.single row col (1 : ℝ) := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  simp_rw [hsum]
  refine (integral_group_expansion hcut rows
    (fun row col => Matrix.single row col (1 : ℝ))).trans ?_
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single rows).symm

theorem groupCorrection_sq_le (cut : ℝ) (rows : Matrix κ ι ℝ) (sample : ι → ℝ) :
    ∑ idx, groupCorrection cut rows sample idx ^ 2 ≤
      fsq rows * (gaussianThresholdMoment cut)⁻¹ ^ 2 := by
  rw [fsq, Finset.sum_mul]
  refine Finset.sum_le_sum fun idx _ => ?_
  unfold groupCorrection correction
  rw [mul_pow, div_eq_mul_inv, mul_pow, rowLength_sq]
  apply mul_le_of_le_one_right (by positivity)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_gaussianThreshold_le_one _ _)

def cost (cut : ℝ) (rows : Matrix κ ι ℝ) (weights : κ → ℝ) (sample : ι → ℝ) : ℝ :=
  ∑ idx, Real.sqrt (weights idx) * |groupCorrection cut rows sample idx|

theorem cost_memLp (cut : ℝ) (rows : Matrix κ ι ℝ) (weights : κ → ℝ) :
    MemLp (cost cut rows weights) 2 γπ :=
  memLp_finsetSum _ fun idx _ =>
    (correction_memLp cut (rows idx)).abs.const_mul (Real.sqrt (weights idx))

theorem integral_cost_le {cut : ℝ} (hcut : 0 < cut) (rows : Matrix κ ι ℝ)
    {weights : κ → ℝ} (hw : ∀ idx, 0 ≤ weights idx) (hsum : ∑ idx, weights idx = 1) :
    (∫ sample, cost cut rows weights sample ∂γπ) ≤ Real.sqrt (fsq rows) / cut := by
  unfold cost groupCorrection
  rw [integral_finsetSum _ (f := fun idx sample =>
    Real.sqrt (weights idx) * |correction cut (rows idx) sample|) (fun idx _ =>
    ((correction_memLp cut (rows idx)).abs.integrable (by norm_num)).const_mul
      (Real.sqrt (weights idx)))]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ idx, Real.sqrt (weights idx) * (rowLength (rows idx) / cut) :=
      Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left
        (integral_abs_correction_le hcut _) (Real.sqrt_nonneg _)
    _ = (∑ idx, Real.sqrt (weights idx) * rowLength (rows idx)) / cut := by
      simp only [← mul_div_assoc, Finset.sum_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hcut.le
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun idx => Real.sqrt (weights idx)) (fun idx => rowLength (rows idx))
      simpa only [Real.sq_sqrt (hw _), hsum, Real.sqrt_one, one_mul, rowLength_sq, fsq] using hcs

theorem gram_fsq_le (rows : Matrix κ ι ℝ) {bound : ℝ}
    (hop : ∀ vec, ∑ row, (rows *ᵥ vec) row ^ 2 ≤ bound * ∑ idx, vec idx ^ 2) :
    fsq (rows * rowsᵀ) ≤ bound * fsq rows := by
  rw [fsq, Finset.sum_comm, fsq, Finset.mul_sum]
  exact Finset.sum_le_sum fun idx _ => hop (rows idx)

theorem weighted_gram_le (rows : Matrix κ ι ℝ) {weights : κ → ℝ}
    (hw : ∀ idx, 0 ≤ weights idx) (hsum : ∑ idx, weights idx = 1) :
    (∑ left, ∑ right, (Real.sqrt (weights left) * Real.sqrt (weights right)) *
      |proj (rows left) (rows right)|) ≤ Real.sqrt (fsq (rows * rowsᵀ)) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun pair : κ × κ => Real.sqrt (weights pair.1) * Real.sqrt (weights pair.2))
    (fun pair => |proj (rows pair.1) (rows pair.2)|)
  have hmass : (∑ left, ∑ right, weights left * weights right) = 1 := by
    simp only [← Finset.mul_sum, hsum, mul_one]
  simp only [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (hw _), hmass, Real.sqrt_one,
    one_mul, sq_abs] at hcs
  have heq (left right : κ) : proj (rows left) (rows right) = (rows * rowsᵀ) left right := by
    simp [proj, Matrix.mul_apply, mul_comm]
  simp_rw [heq] at hcs ⊢
  exact hcs

theorem variance_cost_le {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ)
    {weights : κ → ℝ} (hw : ∀ idx, 0 ≤ weights idx) (hsum : ∑ idx, weights idx = 1)
    {bound : ℝ} (hop : ∀ vec, ∑ row, (rows *ᵥ vec) row ^ 2 ≤ bound * ∑ idx, vec idx ^ 2) :
    Var[cost cut rows weights; γπ] ≤
      (gaussianThresholdMoment cut)⁻¹ ^ 2 * Real.sqrt (bound * fsq rows) := by
  let term := fun (idx : κ) (sample : ι → ℝ) =>
    Real.sqrt (weights idx) * |correction cut (rows idx) sample|
  have hint (idx : κ) : MemLp (term idx) 2 γπ :=
    (correction_memLp cut (rows idx)).abs.const_mul _
  change Var[fun sample => ∑ idx, term idx sample; γπ] ≤ _
  rw [variance_fun_sum hint]
  have hgram := (weighted_gram_le rows hw hsum).trans (Real.sqrt_le_sqrt (gram_fsq_le rows hop))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgram (sq_nonneg _))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun left _ => Finset.sum_le_sum fun right _ => ?_
  unfold term
  rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (covariance_abs_correction_le hcut (rows left) (rows right)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
  rw [div_eq_mul_inv, inv_pow]
  ring

theorem cost_second_moment {cut : ℝ} (hcut : 0 < cut) (rows : Matrix κ ι ℝ)
    {weights : κ → ℝ} (hw : ∀ idx, 0 ≤ weights idx) (hsum : ∑ idx, weights idx = 1)
    {bound : ℝ} (hop : ∀ vec, ∑ row, (rows *ᵥ vec) row ^ 2 ≤ bound * ∑ idx, vec idx ^ 2) :
    Integrable (fun sample => cost cut rows weights sample ^ 2) γπ ∧
      (∫ sample, cost cut rows weights sample ^ 2 ∂γπ) ≤
        fsq rows / cut ^ 2 +
          (gaussianThresholdMoment cut)⁻¹ ^ 2 * Real.sqrt (bound * fsq rows) := by
  have hint := cost_memLp cut rows weights
  refine ⟨hint.integrable_sq, ?_⟩
  have hvar := variance_cost_le hcut.le rows hw hsum hop
  rw [variance_eq_sub hint] at hvar
  simp only [Pi.pow_apply] at hvar
  have hnonneg : 0 ≤ ∫ sample, cost cut rows weights sample ∂γπ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hsq := pow_le_pow_left₀ hnonneg (integral_cost_le hcut rows hw hsum) 2
  rw [div_pow, Real.sq_sqrt (fsq_nonneg rows)] at hsq
  linarith only [hvar, hsq]

variable {Out : Type*} [Fintype Out]

def groupError (cut : ℝ) (rows : Matrix κ ι ℝ) (scale : Matrix Out ι ℝ)
    (offset : Out → ℝ) (sample : ι → ℝ) : Matrix κ Out ℝ :=
  vecMulVec (groupCorrection cut rows sample) (scale *ᵥ sample + offset) - rows * scaleᵀ

omit [Fintype κ] [Fintype Out] in
theorem groupError_apply (cut : ℝ) (rows : Matrix κ ι ℝ) (scale : Matrix Out ι ℝ)
    (offset : Out → ℝ) (sample : ι → ℝ) (row : κ) (col : Out) :
    groupError cut rows scale offset sample row col =
      correction cut (rows row) sample * (proj (scale col) sample + offset col) -
        proj (rows row) (scale col) := by
  simp only [groupError, groupCorrection, Matrix.sub_apply, vecMulVec_apply, Pi.add_apply,
    Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Matrix.transpose_apply, proj]
  simp [mul_comm]

theorem shifted_proj_memLp (coeff : ι → ℝ) (shift : ℝ) :
    MemLp (fun sample => proj coeff sample + shift) 2 γπ :=
  ((law_proj coeff).memLp (memLp_id_gaussianReal' 2 (by simp))).add (memLp_const shift)

theorem shifted_proj_second_moment (coeff : ι → ℝ) (shift : ℝ) :
    (∫ sample, (proj coeff sample + shift) ^ 2 ∂γπ) = (∑ idx, coeff idx ^ 2) + shift ^ 2 := by
  have hvar := variance_eq_sub (shifted_proj_memLp coeff shift)
  rw [variance_add_const (integrable_proj coeff).aestronglyMeasurable,
    (law_proj coeff).variance_eq, variance_id_gaussianReal, mass_coe,
    integral_add (integrable_proj coeff) (integrable_const _), (law_proj coeff).integral_eq,
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul, zero_add] at hvar
  exact (eq_sub_iff_add_eq.mp hvar).symm

def rawEntry (cut : ℝ) (row coeff : ι → ℝ) (shift : ℝ) (sample : ι → ℝ) : ℝ :=
  correction cut row sample * (proj coeff sample + shift)

theorem abs_rawEntry_le (cut : ℝ) (row coeff : ι → ℝ) (shift : ℝ) (sample : ι → ℝ) :
    |rawEntry cut row coeff shift sample| ≤
      |rowLength row / gaussianThresholdMoment cut * (proj coeff sample + shift)| := by
  simp only [rawEntry, correction, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
    (abs_gaussianThreshold_le_one _ _)) (abs_nonneg _)

theorem rawEntry_memLp (cut : ℝ) (row coeff : ι → ℝ) (shift : ℝ) :
    MemLp (rawEntry cut row coeff shift) 2 γπ := by
  have hmeas : AEStronglyMeasurable (rawEntry cut row coeff shift) γπ :=
    (correction_memLp cut row).aestronglyMeasurable.mul
      (shifted_proj_memLp coeff shift).aestronglyMeasurable
  exact ((shifted_proj_memLp coeff shift).const_mul
    (rowLength row / gaussianThresholdMoment cut)).mono hmeas
    (ae_of_all _ fun sample => abs_rawEntry_le cut row coeff shift sample)

theorem integral_rawEntry {cut : ℝ} (hcut : 0 ≤ cut) (row coeff : ι → ℝ) (shift : ℝ) :
    (∫ sample, rawEntry cut row coeff shift sample ∂γπ) = proj row coeff := by
  have hint := correction_memLp cut row
  have hproj : MemLp (proj coeff) 2 γπ :=
    (law_proj coeff).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hprod : Integrable (fun sample => correction cut row sample * proj coeff sample) γπ :=
    hint.integrable_mul hproj
  simp only [rawEntry, mul_add]
  rw [integral_add hprod ((hint.integrable (by norm_num)).mul_const _),
    integral_correction_mul_proj hcut, integral_mul_const, integral_correction hcut,
    zero_mul, add_zero]

theorem variance_rawEntry_le (cut : ℝ) (row coeff : ι → ℝ) (shift : ℝ) :
    Var[rawEntry cut row coeff shift; γπ] ≤
      ((∑ idx, row idx ^ 2) / gaussianThresholdMoment cut ^ 2) *
        ((∑ idx, coeff idx ^ 2) + shift ^ 2) := by
  have hint := rawEntry_memLp cut row coeff shift
  let factor := rowLength row / gaussianThresholdMoment cut
  have hbound (sample : ι → ℝ) : rawEntry cut row coeff shift sample ^ 2 ≤
      factor ^ 2 * (proj coeff sample + shift) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq.mpr (abs_rawEntry_le cut row coeff shift sample)
  have hsq := (shifted_proj_memLp coeff shift).integrable_sq
  refine (variance_le_expectation_sq hint.aestronglyMeasurable).trans ?_
  simp only [Pi.pow_apply]
  refine (integral_mono hint.integrable_sq (hsq.const_mul (factor ^ 2)) hbound).trans_eq ?_
  rw [integral_const_mul, shifted_proj_second_moment]
  unfold factor
  rw [div_pow, rowLength_sq]

omit [Fintype κ] [Fintype Out] in
theorem error_entry {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ)
    (scale : Matrix Out ι ℝ) (offset : Out → ℝ) (row : κ) (col : Out) :
    Integrable (fun sample => groupError cut rows scale offset sample row col) γπ ∧
      (∫ sample, groupError cut rows scale offset sample row col ∂γπ) = 0 := by
  simp_rw [groupError_apply]
  have hint := (rawEntry_memLp cut (rows row) (scale col) (offset col)).integrable (by norm_num)
  refine ⟨hint.sub (integrable_const _), ?_⟩
  change (∫ sample, rawEntry cut (rows row) (scale col) (offset col) sample -
    proj (rows row) (scale col) ∂γπ) = 0
  rw [integral_sub hint (integrable_const _), integral_rawEntry hcut, integral_const,
    probReal_univ, one_smul, sub_self]

omit [Fintype κ] [Fintype Out] in
theorem error_entry_memLp (cut : ℝ) (rows : Matrix κ ι ℝ)
    (scale : Matrix Out ι ℝ) (offset : Out → ℝ) (row : κ) (col : Out) :
    MemLp (fun sample => groupError cut rows scale offset sample row col) 2 γπ := by
  simp_rw [groupError_apply]
  exact (rawEntry_memLp cut (rows row) (scale col) (offset col)).sub (memLp_const _)

omit [Fintype κ] [Fintype Out] in
theorem error_entry_second_moment {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ)
    (scale : Matrix Out ι ℝ) (offset : Out → ℝ) (row : κ) (col : Out) :
    (∫ sample, groupError cut rows scale offset sample row col ^ 2 ∂γπ) ≤
      ((∑ idx, rows row idx ^ 2) / gaussianThresholdMoment cut ^ 2) *
        ((∑ idx, scale col idx ^ 2) + offset col ^ 2) := by
  have heq (sample : ι → ℝ) : groupError cut rows scale offset sample row col =
      rawEntry cut (rows row) (scale col) (offset col) sample -
        (∫ other, rawEntry cut (rows row) (scale col) (offset col) other ∂γπ) := by
    rw [groupError_apply, integral_rawEntry hcut]
    rfl
  simp_rw [heq]
  rw [← variance_eq_integral (rawEntry_memLp cut (rows row) (scale col) (offset col)).aemeasurable]
  exact variance_rawEntry_le _ _ _ _

theorem error_second_moment {cut : ℝ} (hcut : 0 ≤ cut) (rows : Matrix κ ι ℝ)
    (scale : Matrix Out ι ℝ) (offset : Out → ℝ) :
    Integrable (fun sample => fsq (groupError cut rows scale offset sample)) γπ ∧
      (∫ sample, fsq (groupError cut rows scale offset sample) ∂γπ) ≤
        fsq rows / gaussianThresholdMoment cut ^ 2 * (fsq scale + ∑ col, offset col ^ 2) := by
  have hint (row : κ) (col : Out) := (error_entry_memLp cut rows scale offset row col).integrable_sq
  have hrow (row : κ) : Integrable
      (fun sample => ∑ col, groupError cut rows scale offset sample row col ^ 2) γπ :=
    integrable_finsetSum _ fun col _ => hint row col
  unfold fsq
  refine ⟨integrable_finsetSum _ (fun row _ => hrow row), ?_⟩
  rw [integral_finsetSum _ (fun row _ => hrow row), Finset.sum_div, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun row _ => ?_
  rw [integral_finsetSum _ (fun col _ => hint row col), Finset.mul_sum]
  exact Finset.sum_le_sum fun col _ => error_entry_second_moment hcut rows scale offset row col

end Group

end CubeRadius.Correlation
end
