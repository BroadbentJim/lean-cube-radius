module
public import CubeRadius.ProjectionLaw
public import CubeRadius.ScalarTail

@[expose] public section
noncomputable section
open MeasureTheory Real

namespace CubeRadius.Tail
variable {n : ℕ}

theorem net_tail {net : Finset (Vec n)} (hunit : ∀ v ∈ net, euclidean v = 1)
    {event : Set (Vec (2 * n))} (hm : MeasurableSet event) {cost : ℝ}
    (hc : law (2 * n) event ≤ ENNReal.ofReal cost)
    (hbudget : (net.card : ℝ) * cost ≤ exp (-(n : ℝ))) :
    gaussianLaw n (⋃ v ∈ net, {g | evaluation g v ∈ event}) ≤
      ENNReal.ofReal (exp (-(n : ℝ))) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ net, ENNReal.ofReal cost := by
      refine Finset.sum_le_sum fun v hv => ?_
      exact ((measurePreserving_evaluation (hunit v hv)).measure_preimage
        hm.nullMeasurableSet).trans_le hc
    _ = ENNReal.ofReal ((net.card : ℝ) * cost) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget

def mesh : ℝ := 1 / 100000

theorem mesh_pos : 0 < mesh := by norm_num [mesh]

theorem upper_budget (n : ℕ) :
    (1 + 2 / (1 / 2 : ℝ)) ^ n * exp (-5 * n) ≤ exp (-(n : ℝ)) := by
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub, show -(n : ℝ) - -5 * n = n * 4 by ring,
    exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  norm_num
  linarith [Real.add_one_le_exp 4]

theorem lower_budget (n : ℕ) :
    (1 + 2 / (mesh / 40)) ^ n * (6 * mesh) ^ (2 * n) ≤ exp (-(n : ℝ)) := by
  rw [pow_mul, ← mul_pow, show -(n : ℝ) = n * -1 by ring, exp_nat_mul, exp_neg]
  have hm := mesh_pos
  apply pow_le_pow_left₀ (by positivity)
  rw [le_inv_comm₀ (by positivity) (exp_pos _)]
  unfold mesh
  norm_num
  linarith [exp_one_lt_d9]

theorem simultaneous_nets (coarse fine : Finset (Vec n))
    (hcoarse : (coarse.card : ℝ) ≤ (1 + 2 / (1 / 2 : ℝ)) ^ n)
    (hfine : (fine.card : ℝ) ≤ (1 + 2 / (mesh / 40)) ^ n)
    (hc : ∀ v ∈ coarse, euclidean v = 1) (hf : ∀ v ∈ fine, euclidean v = 1) :
    ∃ exception : Set (Sample n),
      gaussianLaw n exception ≤ ENNReal.ofReal (2 * exp (-(n : ℝ))) ∧
      ∀ g ∉ exception,
        (∀ v ∈ coarse, (∑ j, evaluation g v j ^ 2) ≤ 100 * (n : ℝ)) ∧
        (∀ v ∈ fine, ((2 * n : ℕ) : ℝ) * mesh ≤ ∑ j, |evaluation g v j|) := by
  have hupper := net_tail hc (measurableSet_le measurable_const (by fun_prop)) (large_ball n)
    ((mul_le_mul_of_nonneg_right hcoarse (exp_pos _).le).trans (upper_budget n))
  have hm := mesh_pos
  have hlower := net_tail hf (measurableSet_le (by fun_prop) measurable_const)
    (small_ball (2 * n) hm)
    ((mul_le_mul_of_nonneg_right hfine (by positivity)).trans (lower_budget n))
  refine ⟨_, (measure_union_le _ _).trans ((add_le_add hupper hlower).trans_eq ?_), ?_⟩
  · rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  · intro g hg
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hg
    exact ⟨fun v hv => (hg.1 v hv).le, fun v hv => (hg.2 v hv).le⟩

end CubeRadius.Tail
end
