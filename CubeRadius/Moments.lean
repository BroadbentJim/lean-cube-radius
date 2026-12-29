module

public import CubeRadius.GaussianBasic

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace CubeRadius.Moments

theorem hasDerivAt_positivePart_pow (point : ℝ) {degree : ℕ} (hdegree : 0 < degree) :
    HasDerivAt (fun val : ℝ => max val 0 ^ (degree + 1))
      (((degree : ℝ) + 1) * max point 0 ^ degree) point := by
  have hpow (val : ℝ) : HasDerivAt (fun arg : ℝ => arg ^ (degree + 1))
      (((degree : ℝ) + 1) * val ^ degree) val := by
    simpa using! (hasDerivAt_id' val).pow (degree + 1)
  rcases lt_trichotomy point 0 with hneg | heq | hpos
  · rw [max_eq_right hneg.le, zero_pow hdegree.ne', mul_zero]
    apply (hasDerivAt_const point (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hneg] with val hval
    simp [max_eq_right hval.le]
  · subst point
    rw [max_self, zero_pow hdegree.ne', mul_zero]
    have hleft : HasDerivWithinAt (fun val : ℝ => max val 0 ^ (degree + 1)) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp)
      exact fun val hval => by simp [max_eq_right (mem_Iic.mp hval)]
    have hright : HasDerivWithinAt (fun val : ℝ => max val 0 ^ (degree + 1)) 0 (Ici 0) 0 := by
      have hp := hpow 0
      rw [zero_pow hdegree.ne', mul_zero] at hp
      refine hp.hasDerivWithinAt.congr ?_ (by simp)
      exact fun val hval => by simp [max_eq_left (mem_Ici.mp hval)]
    exact (hleft.union hright).hasDerivAt (by simp)
  · rw [max_eq_left hpos.le]
    apply (hpow point).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hpos] with val hval
    simp [max_eq_left hval.le]

def excess (energy budget : ℝ) : ℝ := max (energy - 2 * budget) 0

def moment (degree : ℕ) (energy budget : ℝ) : ℝ :=
  (energy - budget) * excess energy budget ^ degree

theorem moment_nonneg {degree : ℕ} (hdegree : 0 < degree)
    (energy budget : ℝ) (hbudget : 0 ≤ budget) : 0 ≤ moment degree energy budget := by
  unfold moment excess
  by_cases hsmall : energy - 2 * budget ≤ 0
  · simp [max_eq_right hsmall, zero_pow hdegree.ne']
  · exact mul_nonneg (by linarith) (pow_nonneg (le_max_right _ _) _)

theorem moment_step_le {degree : ℕ} (hdegree : 0 < degree)
    {energy budget divergence variation : ℝ} (hdiv : divergence ≤ budget)
    (hvar : variation ≤ 2 * energy + 8 * budget) :
    moment (degree + 1) energy budget ≤
      energy * excess energy budget ^ (degree + 1) -
      (divergence * excess energy budget ^ (degree + 1) +
        ((degree : ℝ) + 1) * excess energy budget ^ degree * variation) +
      12 * ((degree : ℝ) + 1) * moment degree energy budget := by
  by_cases hsmall : energy - 2 * budget ≤ 0
  · simp [moment, excess, max_eq_right hsmall, zero_pow hdegree.ne']
  have hnonneg : 0 ≤ excess energy budget := le_max_right _ _
  have hfirst := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hnonneg (degree + 1))
  have hsecond := mul_le_mul_of_nonneg_left
    (show variation ≤ 12 * (energy - budget) by linarith)
    (show 0 ≤ ((degree : ℝ) + 1) * excess energy budget ^ degree by positivity)
  unfold moment
  linarith only [hfirst, hsecond]

section GaussianMoments

variable {ι : Type*} [Fintype ι]

local notation "γπ" => Measure.pi (fun _ : ι => gaussianReal 0 1)

theorem integrable_coord_pow (coord : ι) (degree : ℕ) :
    Integrable (fun sample : ι → ℝ => sample coord ^ degree) γπ := by
  refine (integrable_gaussianPi_norm_pow degree).mono'
    ((continuous_apply coord).pow degree).aestronglyMeasurable
    (ae_of_all _ fun sample => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm sample coord) _

theorem integrable_mixed_pow (left right : ι) (first second : ℕ) :
    Integrable (fun sample : ι → ℝ => sample left ^ first * sample right ^ second) γπ := by
  refine (integrable_gaussianPi_norm_pow (first + second)).mono' (by fun_prop)
    (ae_of_all _ fun sample => ?_)
  rw [norm_mul, norm_pow, norm_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm sample left) first)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm sample right) second)
    (by positivity) (by positivity)

variable [DecidableEq ι]

theorem integral_coord_sq (coord : ι) :
    (∫ sample : ι → ℝ, sample coord ^ 2 ∂γπ) = 1 := by
  have htest : Integrable (fun sample : ι → ℝ => sample coord) γπ := by
    simpa using integrable_coord_pow coord 1
  have hmul : Integrable (fun sample : ι → ℝ => sample coord * sample coord) γπ := by
    simpa only [sq] using integrable_coord_pow coord 2
  have heq := gaussianPi_ibp coord (test := fun sample => sample coord)
    (slope := fun _ => 1) (fun sample val => by
      simp only [Function.update_self]
      exact hasDerivAt_id' val) htest (integrable_const _) hmul
  simpa [sq] using heq

theorem integral_mixed_sq (left right : ι) :
    (∫ sample : ι → ℝ, sample left ^ 2 * sample right ^ 2 ∂γπ) =
      1 + if right = left then 2 else 0 := by
  let coeff : ℝ := 1 + if right = left then 2 else 0
  let test := fun sample : ι → ℝ => sample left * sample right ^ 2
  let slope := fun sample : ι → ℝ => coeff * sample right ^ 2
  have hderiv (sample : ι → ℝ) (val : ℝ) :
      HasDerivAt (fun arg => test (Function.update sample left arg))
        (slope (Function.update sample left val)) val := by
    by_cases heq : right = left
    · simp only [test, slope, coeff, heq, ite_true, Function.update_self]
      convert (hasDerivAt_id' val).fun_mul ((hasDerivAt_id' val).pow 2) using 1
      norm_num
      ring
    · simp only [test, slope, coeff, heq, ite_false, Function.update_self,
        Function.update_of_ne heq, add_zero]
      exact (hasDerivAt_id' val).mul_const _
  have htest : Integrable test γπ := by
    simpa only [test, pow_one] using integrable_mixed_pow left right 1 2
  have hmul : Integrable (fun sample => sample left * test sample) γπ := by
    simpa only [test, sq, mul_assoc] using integrable_mixed_pow left right 2 2
  have heq := gaussianPi_ibp left hderiv htest
    ((integrable_coord_pow right 2).const_mul coeff) hmul
  unfold test slope at heq
  rw [integral_const_mul, integral_coord_sq, mul_one] at heq
  simpa only [sq, mul_assoc] using heq

theorem gaussian_fourth_moment :
    Integrable (fun sample : ι → ℝ => (∑ coord, sample coord ^ 2) ^ 2) γπ ∧
    (∫ sample : ι → ℝ, (∑ coord, sample coord ^ 2) ^ 2 ∂γπ) =
      (Fintype.card ι : ℝ) * (Fintype.card ι + 2) := by
  have hsum (sample : ι → ℝ) : (∑ coord, sample coord ^ 2) ^ 2 =
      ∑ left, ∑ right, sample left ^ 2 * sample right ^ 2 := by
    rw [sq (∑ coord, sample coord ^ 2), Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hint (left : ι) : Integrable
      (fun sample : ι → ℝ => ∑ right, sample left ^ 2 * sample right ^ 2) γπ :=
    integrable_finsetSum _ fun right _ => integrable_mixed_pow left right 2 2
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ fun left _ => hint left, ?_⟩
  rw [integral_finsetSum _ (fun left _ => hint left)]
  have hrow (left : ι) :
      (∫ sample : ι → ℝ, ∑ right, sample left ^ 2 * sample right ^ 2 ∂γπ) =
        (Fintype.card ι : ℝ) + 2 := by
    rw [integral_finsetSum _ (fun right _ => integrable_mixed_pow left right 2 2)]
    simp [integral_mixed_sq, Finset.sum_add_distrib]
  simp [hrow, mul_add]

end GaussianMoments

section Matrix

variable {Row Col : Type*} [Fintype Row] [Fintype Col]

local notation "Mat" => Matrix Row Col ℝ
local notation "mat" => gaussianSampleMatrix (Row := Row) (Col := Col)
local notation "γπ" => Measure.pi (fun _ : Row × Col => gaussianReal 0 1)

def weight (energy budget : Mat → ℝ) (degree : ℕ) (point : Mat) : ℝ :=
  excess (energy point) (budget point) ^ (degree + 1)

def weightDeriv (energy budget : Mat → ℝ) (degree : ℕ) (point : Mat) : Mat →L[ℝ] ℝ :=
  (((degree : ℝ) + 1) * excess (energy point) (budget point) ^ degree) •
    (fderiv ℝ energy point - (2 : ℝ) • fderiv ℝ budget point)

theorem hasFDerivAt_weight {energy budget : Mat → ℝ}
    (hen : Differentiable ℝ energy) (hbud : Differentiable ℝ budget)
    {degree : ℕ} (hdegree : 0 < degree) (point : Mat) :
    HasFDerivAt (weight energy budget degree) (weightDeriv energy budget degree point) point :=
  (hasDerivAt_positivePart_pow _ hdegree).comp_hasFDerivAt point
    ((hen point).hasFDerivAt.sub ((hbud point).hasFDerivAt.const_mul 2))

def integrand (energy budget : Mat → ℝ) (degree : ℕ) (sample : Row × Col → ℝ) : ℝ :=
  moment degree (energy (mat sample)) (budget (mat sample))

variable [DecidableEq Row] [DecidableEq Col]

def divergence (field : Mat → Mat) (point : Mat) : ℝ :=
  ∑ row, ∑ col, fderiv ℝ field point (Matrix.single row col 1) row col

structure Test (field : Mat → Mat) (energy budget : Mat → ℝ) : Prop where
  field_diff : Differentiable ℝ field
  energy_diff : Differentiable ℝ energy
  budget_diff : Differentiable ℝ budget
  energy_eq : ∀ point, energy point =
    ∑ row, ∑ col, point row col * field point row col
  budget_nonneg : ∀ point, 0 ≤ budget point
  divergence_le : ∀ point, divergence field point ≤ budget point
  energy_le : ∀ point, fderiv ℝ energy point (field point) ≤ 2 * energy point
  budget_ge : ∀ point, -4 * budget point ≤ fderiv ℝ budget point (field point)
  field_int : ∀ degree : ℕ, 0 < degree → ∀ row col, Integrable
    (fun sample => field (mat sample) row col * weight energy budget degree (mat sample)) γπ
  diag_int : ∀ degree : ℕ, 0 < degree → ∀ row col, Integrable (fun sample =>
    fderiv ℝ field (mat sample) (Matrix.single row col 1) row col *
      weight energy budget degree (mat sample) +
    field (mat sample) row col * weightDeriv energy budget degree (mat sample)
      (Matrix.single row col 1)) γπ
  mul_int : ∀ degree : ℕ, 0 < degree → ∀ row col, Integrable (fun sample =>
    sample (row, col) * (field (mat sample) row col * weight energy budget degree (mat sample))) γπ

namespace Test

variable {field : Matrix Row Col ℝ → Matrix Row Col ℝ} {energy budget : Matrix Row Col ℝ → ℝ}

theorem ibp (hyp : Test field energy budget) {degree : ℕ} (hdegree : 0 < degree) :
    (∫ sample, energy (mat sample) * weight energy budget degree (mat sample) ∂γπ) =
      ∫ sample, divergence field (mat sample) * weight energy budget degree (mat sample) +
        weightDeriv energy budget degree (mat sample) (field (mat sample)) ∂γπ := by
  have heq := gaussianMatrix_weighted_divergence (Row := Row) (Col := Col) (field := field)
    (weight := weight energy budget degree) (gradient := weightDeriv energy budget degree)
    hyp.field_diff
    (hasFDerivAt_weight (Row := Row) (Col := Col) hyp.energy_diff hyp.budget_diff hdegree)
    (hyp.field_int degree hdegree) (hyp.diag_int degree hdegree) (hyp.mul_int degree hdegree)
  simp_rw [← hyp.energy_eq] at heq
  exact heq

theorem recurrence (hyp : Test field energy budget) {degree : ℕ} (hdegree : 0 < degree)
    (hprev : Integrable (integrand energy budget degree) γπ) :
    Integrable (integrand energy budget (degree + 1)) γπ ∧
      (∫ sample, integrand energy budget (degree + 1) sample ∂γπ) ≤
        12 * ((degree : ℝ) + 1) * ∫ sample, integrand energy budget degree sample ∂γπ := by
  let lhs := fun sample : Row × Col → ℝ =>
    energy (mat sample) * weight energy budget degree (mat sample)
  let rhs := fun sample : Row × Col → ℝ =>
    divergence field (mat sample) * weight energy budget degree (mat sample) +
      weightDeriv energy budget degree (mat sample) (field (mat sample))
  have hleft : Integrable lhs γπ := by
    unfold lhs
    simp_rw [hyp.energy_eq, Finset.sum_mul, gaussianSampleMatrix_apply, mul_assoc]
    exact integrable_finsetSum _ fun row _ =>
      integrable_finsetSum _ fun col _ => hyp.mul_int degree hdegree row col
  have hright : Integrable rhs γπ := by
    have hsum (point : Mat) (linear : Mat →L[ℝ] ℝ) :
        linear point = ∑ row, ∑ col, point row col * linear (Matrix.single row col 1) := by
      calc
        _ = linear (∑ row, ∑ col, point row col • Matrix.single row col (1 : ℝ)) := by
          simp only [Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
    unfold rhs divergence
    simp_rw [hsum (field _) (weightDeriv energy budget degree _), Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact integrable_finsetSum _ fun row _ =>
      integrable_finsetSum _ fun col _ => hyp.diag_int degree hdegree row col
  let factor := 12 * ((degree : ℝ) + 1)
  have hdom : ∀ sample, integrand energy budget (degree + 1) sample ≤
      lhs sample - rhs sample + factor * integrand energy budget degree sample := by
    intro sample
    have hvar : (fderiv ℝ energy (mat sample) - (2 : ℝ) • fderiv ℝ budget (mat sample))
        (field (mat sample)) ≤ 2 * energy (mat sample) + 8 * budget (mat sample) := by
      simp only [sub_apply, smul_apply, smul_eq_mul]
      linarith only [hyp.energy_le (mat sample), hyp.budget_ge (mat sample)]
    exact moment_step_le hdegree (hyp.divergence_le (mat sample)) hvar
  have hint := (hleft.sub hright).add (hprev.const_mul factor)
  have hnext : Integrable (integrand energy budget (degree + 1)) γπ := by
    have hcont : Continuous (integrand energy budget (degree + 1)) := by
      have hen := hyp.energy_diff.continuous
      have hbud := hyp.budget_diff.continuous
      unfold integrand moment excess
      fun_prop
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun sample => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ integrand energy budget (degree + 1) sample from
      moment_nonneg (Nat.succ_pos _) _ _ (hyp.budget_nonneg (mat sample)))]
    exact hdom sample
  refine ⟨hnext, (integral_mono hnext hint hdom).trans_eq ?_⟩
  have heq : (∫ sample, lhs sample ∂γπ) = ∫ sample, rhs sample ∂γπ := hyp.ibp hdegree
  simp only [Pi.add_apply]
  rw [integral_add (hleft.sub hright) (hprev.const_mul factor)]
  simp only [Pi.sub_apply]
  rw [integral_sub hleft hright,
    heq, sub_self, zero_add, integral_const_mul]

theorem moment_bound (hyp : Test field energy budget)
    (hint : Integrable (integrand energy budget 1) γπ)
    {base : ℝ} (hbase : 0 ≤ base)
    (hfirst : (∫ sample, integrand energy budget 1 sample ∂γπ) ≤ base)
    {cap degree : ℕ} (hdegree : 0 < degree) (hcap : degree ≤ cap) :
    Integrable (integrand energy budget degree) γπ ∧
      (∫ sample, integrand energy budget degree sample ∂γπ) ≤ base * (12 * (cap : ℝ)) ^ degree := by
  induction degree, hdegree using Nat.le_induction with
  | base =>
    refine ⟨hint, hfirst.trans ?_⟩
    rw [pow_one]
    have hcast : 1 ≤ (cap : ℝ) := by exact_mod_cast hcap
    exact le_mul_of_one_le_right hbase (by linarith)
  | succ degree hpos ih =>
    obtain ⟨hprev, hbound⟩ := ih (Nat.le_of_succ_le hcap)
    obtain ⟨hnext, hstep⟩ := hyp.recurrence hpos hprev
    refine ⟨hnext, hstep.trans ?_⟩
    calc
      _ ≤ 12 * ((degree : ℝ) + 1) * (base * (12 * (cap : ℝ)) ^ degree) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 12 * (cap : ℝ) * (base * (12 * (cap : ℝ)) ^ degree) := by
        have hcast : (degree : ℝ) + 1 ≤ cap := by exact_mod_cast hcap
        gcongr
      _ = _ := by rw [pow_succ]; ring

theorem excess_tail (hyp : Test field energy budget)
    (hint : Integrable (integrand energy budget 1) γπ)
    {base : ℝ} (hbase : 0 ≤ base)
    (hfirst : (∫ sample, integrand energy budget 1 sample ∂γπ) ≤ base)
    {degree : ℕ} (hdegree : 0 < degree) :
    (γπ) {sample | 24 * (degree : ℝ) <
      excess (energy (mat sample)) (budget (mat sample))} ≤
      ENNReal.ofReal (base / 2 ^ degree) := by
  obtain ⟨hpow, hbound⟩ := hyp.moment_bound hint hbase hfirst hdegree le_rfl
  let level := 24 * (degree : ℝ)
  have hone : 1 ≤ level := by
    have hcast : 1 ≤ (degree : ℝ) := by exact_mod_cast hdegree
    unfold level
    linarith
  have hpos : 0 < level := zero_lt_one.trans_le hone
  let event := {sample | level ^ degree ≤ integrand energy budget degree sample}
  have hsub : {sample | level < excess (energy (mat sample)) (budget (mat sample))} ⊆ event := by
    intro sample hmem
    change level < max (energy (mat sample) - 2 * budget (mat sample)) 0 at hmem
    have hlarge := (lt_max_iff.mp hmem).resolve_right (not_lt.mpr hpos.le)
    have hdiff : 1 ≤ energy (mat sample) - budget (mat sample) := by
      linarith [hyp.budget_nonneg (mat sample)]
    exact (pow_le_pow_left₀ hpos.le hmem.le degree).trans
      (le_mul_of_one_le_left (pow_nonneg (hpos.trans hmem).le _) hdiff)
  have hnonneg : 0 ≤ᵐ[γπ] integrand energy budget degree :=
    ae_of_all _ fun sample => moment_nonneg hdegree _ _ (hyp.budget_nonneg (mat sample))
  have hmark : level ^ degree * (γπ).real event ≤ base * (12 * (degree : ℝ)) ^ degree :=
    (mul_meas_ge_le_integral_of_nonneg hnonneg hpow (level ^ degree)).trans hbound
  have hprob : (γπ).real event ≤ base / 2 ^ degree := by
    apply le_of_mul_le_mul_left _ (pow_pos hpos degree)
    refine hmark.trans_eq ?_
    rw [show level = 2 * (12 * (degree : ℝ)) by unfold level; ring, mul_pow]
    field_simp
    simp only [mul_pow]
    ring
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top (γπ) event)]
  exact ENNReal.ofReal_le_ofReal hprob

theorem fixed_record_tail (hyp : Test field energy budget)
    (hint : Integrable (integrand energy budget 1) γπ)
    {base : ℝ} (hbase : 0 ≤ base)
    (hfirst : (∫ sample, integrand energy budget 1 sample ∂γπ) ≤ base)
    {trace : Mat → ℝ} {rank : ℕ} (hrank : 0 < rank) (htrace : ∀ point, 0 ≤ trace point)
    (hbudget : ∀ point, budget point = trace point ^ 2 + (rank : ℝ) * trace point) :
    (γπ) {sample | trace (mat sample) ≤ 16 * (rank : ℝ) ∧
      600 * (rank : ℝ) ^ 2 < energy (mat sample)} ≤
      ENNReal.ofReal (base / 2 ^ (2 * rank ^ 2)) := by
  refine (measure_mono ?_).trans
    (hyp.excess_tail hint hbase hfirst (degree := 2 * rank ^ 2) (by positivity))
  rintro sample ⟨hsmall, hlarge⟩
  simp only [mem_ofPred_eq, excess]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  rw [hbudget]
  have hsq := pow_le_pow_left₀ (htrace (mat sample)) hsmall 2
  have hmul := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) rank)
  push_cast
  linarith only [hsq, hmul, hlarge, sq_nonneg (rank : ℝ)]

theorem first_moment (hyp : Test field energy budget)
    (henergy : ∀ point, energy point ≤ ∑ row, ∑ col, point row col ^ 2) :
    Integrable (integrand energy budget 1) γπ ∧
      (∫ sample, integrand energy budget 1 sample ∂γπ) ≤
        (Fintype.card (Row × Col) : ℝ) * (Fintype.card (Row × Col) + 2) := by
  obtain ⟨hint, hvalue⟩ := gaussian_fourth_moment (ι := Row × Col)
  have hbound (sample : Row × Col → ℝ) :
      integrand energy budget 1 sample ≤ (∑ coord, sample coord ^ 2) ^ 2 := by
    have htotal : energy (mat sample) ≤ ∑ coord, sample coord ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact henergy (mat sample)
    have hbud := hyp.budget_nonneg (mat sample)
    have hnonneg : 0 ≤ ∑ coord, sample coord ^ 2 :=
      Finset.sum_nonneg fun coord _ => sq_nonneg _
    unfold integrand moment excess
    rw [pow_one, sq (∑ coord, sample coord ^ 2)]
    exact mul_le_mul (by linarith) (max_le (by linarith) hnonneg) (le_max_right _ _) hnonneg
  have hcont : Continuous (integrand energy budget 1) := by
    have hen := hyp.energy_diff.continuous
    have hbud := hyp.budget_diff.continuous
    unfold integrand moment excess
    fun_prop
  have hfirst : Integrable (integrand energy budget 1) γπ := by
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun sample => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ integrand energy budget 1 sample from
      moment_nonneg zero_lt_one _ _ (hyp.budget_nonneg (mat sample)))]
    exact hbound sample
  exact ⟨hfirst, (integral_mono hfirst hint hbound).trans_eq hvalue⟩

end Test

end Matrix

theorem Test.fixed_record_tail_fin {dim rank : ℕ} (hrank : 0 < rank)
    {field : Matrix (Fin dim) (Fin (2 * dim)) ℝ → Matrix (Fin dim) (Fin (2 * dim)) ℝ}
    {energy budget trace : Matrix (Fin dim) (Fin (2 * dim)) ℝ → ℝ}
    (hyp : Test field energy budget)
    (henergy : ∀ point, energy point ≤ ∑ row, ∑ col, point row col ^ 2)
    (htrace : ∀ point, 0 ≤ trace point)
    (hbudget : ∀ point, budget point = trace point ^ 2 + (rank : ℝ) * trace point) :
    (Measure.pi (fun _ : Fin dim × Fin (2 * dim) => gaussianReal 0 1))
      {sample | trace (gaussianSampleMatrix sample) ≤ 16 * (rank : ℝ) ∧
        600 * (rank : ℝ) ^ 2 < energy (gaussianSampleMatrix sample)} ≤
      ENNReal.ofReal (8 * (dim : ℝ) ^ 4 / 2 ^ (2 * rank ^ 2)) := by
  obtain ⟨hint, hfirst⟩ := hyp.first_moment henergy
  refine hyp.fixed_record_tail hint (by positivity) (hfirst.trans ?_) hrank htrace hbudget
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  rcases Nat.eq_zero_or_pos dim with hzero | hpos
  · simp [hzero]
  have hone : 1 ≤ (dim : ℝ) := by exact_mod_cast hpos
  have hsq : (1 : ℝ) ≤ (dim : ℝ) ^ 2 := one_le_pow₀ hone
  nlinarith only [mul_nonneg (sq_nonneg (dim : ℝ)) (sub_nonneg.mpr hsq)]

end CubeRadius.Moments

end
