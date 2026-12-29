module
public import CubeRadius.Scales
public import CubeRadius.GaussianBasic

@[expose] public section
noncomputable section

open Filter Real Finset
namespace CubeRadius.Upper
open Scales

def β (n : ℕ) := k n * L n / n

def inverseMoment (n : ℕ) := (gaussianThresholdMoment (a n))⁻¹ ^ 2

structure Ready (n : ℕ) : Prop where
  regime : Regime n
  reserve : ∀ f : ℝ, f ≤ 10 * k n * L n ^ 2 → f * (h n : ℝ) ^ 3 ≤ q n
  accuracy : ∀ f : ℝ, f ≤ 10 * k n * L n ^ 2 →
    2 * q n * β n + h n * β n * f * inverseMoment n ≤ R n ∧
    2 * f / (h n : ℝ) ^ 2 ≤ R n
  variance : θ n * inverseMoment n * √(k n * (q n * β n + √(k n))) ≤ 1

variable {n : ℕ}

theorem β_pos (hn : 2 ≤ n) : 0 < β n :=
  div_pos (mul_pos (k_pos hn) (L_pos hn)) (dim_pos hn)

theorem a_pos (hn : 2 ≤ n) : 0 < a n := div_pos (sqrt_pos.mpr (L_pos hn)) (by norm_num)

theorem R_pos (hn : 2 ≤ n) : 0 < R n := by rw [R_eq_scale hn]; exact scale_positive hn

theorem eventual_ready : ∀ᶠ n in atTop, Ready n := by
  filter_upwards [eventual_regime, eventual_inverse_moment,
    eventual_reserve (by norm_num : (0 : ℝ) < 10) zero_lt_one,
    eventual_accuracy (by norm_num : (0 : ℝ) < 10) zero_lt_one, eventual_variance zero_lt_one]
    with n hr hm hrsv hacc hvar
  have hw : inverseMoment n ≤ (h n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [inverseMoment, inv_pow, ← one_div]
    exact hm _ (gaussianThresholdMoment_lower (a_pos hr.dim).le)
  have hw0 : 0 ≤ inverseMoment n := sq_nonneg _
  have hb := (β_pos hr.dim).le
  refine ⟨hr, by simpa only [one_mul] using hrsv, fun f hf => ?_,
    (hvar _ _ hb le_rfl hw0 hw).1⟩
  simpa only [one_mul] using hacc _ f _ hb le_rfl hf hw0 hw

theorem Ready.q_sizes (ready : Ready n) :
    0 < q n ∧ q n ≤ n ∧ n ≤ q n * (h n + 1) := by
  have hdim := ready.regime.dim
  have hcover : n ≤ q n * (h n + 1) := by exact_mod_cast (q_bounds hdim).1
  refine ⟨Nat.pos_of_ne_zero (fun hz => ?_), ?_, hcover⟩
  · rw [hz, zero_mul] at hcover; omega
  · rw [q, Nat.ceil_le]
    exact div_le_self (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

def allowance (n : ℕ) (count mass test offset op : ℝ) :=
  mass / gaussianThresholdMoment (a n) ^ 2 * (test + offset) +
    2 * test ^ 2 + R n * (count / n + θ n *
      (mass / a n ^ 2 + inverseMoment n * √(op * mass)))

theorem Ready.total (ready : Ready n)
    (count mass test offset op : Fin (q n) → ℝ) {f : ℝ}
    (hf : f ≤ 10 * k n * L n ^ 2)
    (hcount : (∑ i, count i) ≤ n)
    (hm : ∀ i, 0 ≤ mass i) (hm' : ∀ i, mass i ≤ h n * β n) (hmass : (∑ i, mass i) ≤ k n)
    (ht : ∀ i, 0 ≤ test i) (ht' : ∀ i, test i ≤ 1 / (h n : ℝ) ^ 2)
    (hoff : ∀ i, 0 ≤ offset i) (htot : (∑ i, (test i + offset i)) = f)
    (hop : ∀ i, 0 ≤ op i) (hop' : (∑ i, op i) ≤ q n * β n + √(k n)) :
    2 * q n * β n + (∑ i, allowance n (count i) (mass i) (test i) (offset i) (op i)) ≤
      10004 * R n := by
  have hn := ready.regime.dim
  have hd := dim_pos hn
  have hr := R_pos hn
  have hk := k_pos hn
  have hb := β_pos hn
  have hw := θ_pos hn
  have hi : 0 ≤ inverseMoment n := sq_nonneg _
  obtain ⟨ha, ha'⟩ := ready.accuracy f hf
  have hfirst : 2 * q n * β n + (∑ i, mass i / gaussianThresholdMoment (a n) ^ 2 *
      (test i + offset i)) ≤ R n := by
    refine le_trans (add_le_add le_rfl (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hm' i)
        (sq_nonneg (gaussianThresholdMoment (a n)))) (add_nonneg (ht i) (hoff i)))) ?_
    rw [← Finset.mul_sum, htot, div_eq_mul_inv, ← inv_pow, mul_right_comm _ _ f]
    exact ha
  have hsecond : (∑ i, 2 * test i ^ 2) ≤ R n := by
    refine le_trans (sum_le_sum (g := fun i => 2 * (test i + offset i) / (h n : ℝ) ^ 2)
      fun i _ => ?_) ?_
    · rw [sq, ← mul_assoc, div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hoff i))
        (by norm_num)) (ht' i) (ht i) (mul_nonneg (by norm_num) (add_nonneg (ht i) (hoff i)))
    · rw [← Finset.sum_div, ← Finset.mul_sum, htot]
      exact ha'
  have hroot : (∑ i, √(op i * mass i)) ≤ √(k n * (q n * β n + √(k n))) := by
    simp_rw [Real.sqrt_mul (hop _)]
    apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    simp_rw [Real.sq_sqrt (hop _), Real.sq_sqrt (hm _)]
    rw [← Real.sqrt_mul (sum_nonneg fun i _ => hop i), mul_comm (k n)]
    exact Real.sqrt_le_sqrt (mul_le_mul hop' hmass (sum_nonneg fun i _ => hm i) (by positivity))
  have hcost : (∑ i, R n * (count i / n + θ n *
      (mass i / a n ^ 2 + inverseMoment n * √(op i * mass i)))) ≤ 10002 * R n := by
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, mul_comm (10002 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have h1 := (div_le_one hd).mpr hcount
    have h2 := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass (sq_nonneg (a n)))
      hw.le).trans_eq (mean_cost hn)
    have h3 := (mul_le_mul_of_nonneg_left hroot (mul_nonneg hw.le hi)).trans ready.variance
    linarith only [h1, h2, h3]
  unfold allowance
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [hfirst, hsecond, hcost]

end CubeRadius.Upper
end
