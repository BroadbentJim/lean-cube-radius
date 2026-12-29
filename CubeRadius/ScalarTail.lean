module
public import CubeRadius.Target
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter

namespace CubeRadius
namespace Tail

local notation "γ" => gaussianReal 0 1

def law (m : ℕ) : Measure (Vec m) := Measure.pi fun _ : Fin m => γ

theorem product_markov {m : ℕ} {functor : ℝ → ℝ} (hi : Integrable functor γ)
    (hn : ∀ x, 0 ≤ functor x) {bound : ℝ} (hbound : (∫ x, functor x ∂γ) ≤ bound)
    {threshold : ℝ} (ht : 0 < threshold) (event : Set (Vec m))
    (he : ∀ x ∈ event, threshold ≤ ∏ i, functor (x i)) :
    law m event ≤ ENNReal.ofReal (bound ^ m / threshold) := by
  let prod := fun x : Vec m => ∏ i, functor (x i)
  have hint : Integrable prod (law m) :=
    Integrable.fintype_prod (f := fun _ : Fin m => functor) (fun _ => hi)
  have hnon : 0 ≤ᵐ[law m] prod := Eventually.of_forall fun x =>
    Finset.prod_nonneg fun _ _ => hn _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnon hint threshold
  refine (measure_mono (show event ⊆ {x | threshold ≤ prod x} from he)).trans ?_
  have : IsProbabilityMeasure (law m) := by unfold law; infer_instance
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law m) {x | threshold ≤ prod x})]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ ht, mul_comm]
  refine hmarkov.trans ?_
  unfold prod law
  rw [integral_fintype_prod_eq_prod (fun _ : Fin m => functor), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg hn) hbound _

theorem small_integral {a : ℝ} (ha : 0 < a) :
    (∫ x, exp (1 - |x| / a) ∂γ) ≤ 6 * a := by
  have hp : ∀ x, gaussianPDFReal 0 1 x ≤ 1 := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hs : 1 ≤ √(2 * π) := by
      simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * π by linarith [pi_gt_three])
    exact (mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hs)).trans
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  let density := fun x : ℝ => gaussianPDFReal 0 1 x * exp (1 - |x| / a)
  have hle (x : ℝ) : density x ≤ 3 * exp (-|x| / a) := by
    unfold density
    rw [sub_eq_add_neg, exp_add, neg_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (exp_pos _).le (hp x)).trans (by linarith [exp_one_lt_d9]))
      (exp_pos _).le
  have hn (x : ℝ) : 0 ≤ density x := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (exp_pos _).le
  have hi : Integrable density := by
    apply (integrable_gaussianPDFReal 0 1 |>.mul_const (exp 1)).mono'
      (by unfold density; fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (by positivity)))
      (gaussianPDFReal_nonneg _ _ _)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ x, density x) ≤ _
  rw [← integral_add_compl measurableSet_Iic hi, Set.compl_Iic]
  have hl : (∫ x in Set.Iic (0 : ℝ), density x) ≤ 3 * a := by
    have hn' : 0 < a⁻¹ := by positivity
    calc
      _ ≤ ∫ x in Set.Iic (0 : ℝ), 3 * exp (a⁻¹ * x) := by
        refine setIntegral_mono_on hi.integrableOn ((integrableOn_exp_mul_Iic hn' 0).const_mul 3)
          measurableSet_Iic fun x hx => (hle x).trans_eq ?_
        rw [abs_of_nonpos hx, neg_neg, div_eq_inv_mul]
      _ = _ := by rw [integral_const_mul, integral_exp_mul_Iic hn']; simp
  have hr : (∫ x in Set.Ioi (0 : ℝ), density x) ≤ 3 * a := by
    have hn' : -a⁻¹ < 0 := by simp [ha]
    calc
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), 3 * exp (-a⁻¹ * x) := by
        refine setIntegral_mono_on hi.integrableOn ((integrableOn_exp_mul_Ioi hn' 0).const_mul 3)
          measurableSet_Ioi fun x hx => (hle x).trans_eq ?_
        rw [abs_of_pos hx, neg_div, div_eq_inv_mul, neg_mul]
      _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi hn']; simp
  linarith

theorem small_ball (m : ℕ) {a : ℝ} (ha : 0 < a) :
    law m {x | (∑ i, |x i|) ≤ m * a} ≤ ENNReal.ofReal ((6 * a) ^ m) := by
  have hi : Integrable (fun x : ℝ => exp (1 - |x| / a)) γ := by
    apply (integrable_const (μ := γ) (exp 1)).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  rw [← div_one ((6 * a) ^ m)]
  refine product_markov hi (fun _ => (exp_pos _).le) (small_integral ha) zero_lt_one _
    fun x hx => ?_
  rw [← Real.exp_sum, one_le_exp_iff, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact sub_nonneg.mpr ((div_le_iff₀ ha).mpr hx)

theorem large_integral :
    (∫ x : ℝ, exp (x ^ 2 / 4) ∂γ) = √2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (x ^ 2 / 4) =
      (√(2 * π))⁻¹ * exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← exp_add]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, ← div_eq_inv_mul, ← sqrt_div (by positivity)]
  congr 1
  field_simp
  norm_num

theorem large_ball (n : ℕ) :
    law (2 * n) {x | 100 * (n : ℝ) ≤ ∑ i, x i ^ 2} ≤ ENNReal.ofReal (exp (-5 * n)) := by
  have hi : Integrable (fun x : ℝ => exp (x ^ 2 / 4)) γ := by
    by_contra h
    exact (show (0 : ℝ) < √2 by positivity).ne ((integral_undef h).symm.trans large_integral)
  refine (product_markov hi (fun _ => (exp_pos _).le) large_integral.le
    (exp_pos (25 * n)) _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    rw [← Real.exp_sum, exp_le_exp, ← Finset.sum_div]
    change 100 * (n : ℝ) ≤ ∑ i, x i ^ 2 at hx
    linarith
  · rw [pow_mul, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (exp_pos _), ← exp_add]
    calc
      _ ≤ (exp 1) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith [Nat.cast_nonneg (α := ℝ) n]

end Tail
end CubeRadius
end
