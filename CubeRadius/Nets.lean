module
public import CubeRadius.Generators
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Metric Matrix

namespace CubeRadius

variable {n : ℕ} {ε : ℝ} {net : Finset (Vec n)} {g : Sample n}

private def netBall (ε : ℝ) (point : Vec n) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBall (WithLp.toLp 2 point) (ε / 2)

private theorem packing_card_le (hε : 0 < ε)
    (hunit : ∀ point ∈ net, euclidean point = 1)
    (hdisj : Set.PairwiseDisjoint (↑net : Set (Vec n)) (netBall ε)) :
    (net.card : ℝ) ≤ (1 + 2 / ε) ^ n := by
  have hhalf : 0 < ε / 2 := by positivity
  have hbig : 0 ≤ 1 + ε / 2 := by positivity
  have hsub : (⋃ point ∈ net, netBall ε point) ⊆ closedBall 0 (1 + ε / 2) := by
    refine Set.iUnion₂_subset fun point hpoint => closedBall_subset_closedBall' ?_
    rw [dist_zero_right]
    change ε / 2 + euclidean point ≤ _
    rw [hunit point hpoint, add_comm]
  have hvol := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne)] at hvol
  simp only [netBall, Measure.addHaar_real_closedBall volume _ hhalf.le,
    Measure.addHaar_real_closedBall volume _ hbig, finrank_euclideanSpace_fin,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol
  have hpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  apply le_of_mul_le_mul_right _ (pow_pos hhalf n)
  rw [← mul_pow, show (1 + 2 / ε) * (ε / 2) = 1 + ε / 2 by field_simp; ring]
  exact le_of_mul_le_mul_right hvol hpos

theorem exists_sphere_net (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ net : Finset (Vec n), (net.card : ℝ) ≤ (1 + 2 / ε) ^ n ∧
      (∀ v ∈ net, euclidean v = 1) ∧
      ∀ x : Vec n, euclidean x = 1 → ∃ v ∈ net, euclidean (x - v) ≤ ε := by
  classical
  by_contra! hfail
  have grow (size : ℕ) : ∃ net : Finset (Vec n), net.card = size ∧
      (∀ point ∈ net, euclidean point = 1) ∧
      Set.PairwiseDisjoint (↑net : Set (Vec n)) (netBall ε) := by
    induction size with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ size ih =>
      obtain ⟨net, hcard, hunit, hdisj⟩ := ih
      obtain ⟨point, hpoint, hfar⟩ := hfail net (packing_card_le hε hunit hdisj) hunit
      have hnew : point ∉ net := by
        intro hmem
        have hlt := hfar point hmem
        rw [sub_self, (admissible_euclidean n).2.2.1 0 |>.mpr rfl] at hlt
        exact hε.asymm hlt
      refine ⟨insert point net, by rw [Finset.card_insert_of_notMem hnew, hcard],
        by simpa only [Finset.forall_mem_insert] using And.intro hpoint hunit, ?_⟩
      rw [Finset.coe_insert]
      refine hdisj.insert fun other hother _ => closedBall_disjoint_closedBall ?_
      rw [add_halves, dist_eq_norm, ← WithLp.toLp_sub]
      exact hfar other hother
  obtain ⟨size, hsize⟩ := exists_nat_gt ((1 + 2 / ε) ^ n)
  obtain ⟨net, hcard, hunit, hdisj⟩ := grow size
  exact hsize.not_ge (hcard ▸ packing_card_le hε hunit hdisj)

theorem evaluation_le_of_net
    (hnet : ∀ x : Vec n, euclidean x = 1 → ∃ v ∈ net, euclidean (x - v) ≤ 1 / 2)
    (htest : ∀ v ∈ net, ∑ j, evaluation g v j ^ 2 ≤ 100 * (n : ℝ)) :
    ∀ x : Vec n, euclidean (evaluation g x) ≤ 20 * Real.sqrt n * euclidean x := by
  let operator : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    LinearMap.toContinuousLinearMap <|
      (WithLp.linearEquiv 2 ℝ (Vec (2 * n))).symm.toLinearMap.comp
        ((evaluation g).comp (WithLp.linearEquiv 2 ℝ (Vec n)).toLinearMap)
  have habsorb : ‖operator‖ ≤ 10 * Real.sqrt n + ‖operator‖ * (1 / 2) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun point hpoint => ?_
    obtain ⟨nearby, hmem, hclose⟩ := hnet point.ofLp hpoint
    have hbase : ‖operator (WithLp.toLp 2 nearby)‖ ≤ 10 * Real.sqrt n := by
      change euclidean (evaluation g nearby) ≤ _
      apply le_of_sq_le_sq _ (by positivity)
      rw [euclidean_sq, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
      exact htest nearby hmem
    have hdist : ‖point - WithLp.toLp 2 nearby‖ ≤ 1 / 2 := by
      unfold euclidean at hclose
      rwa [WithLp.toLp_sub, WithLp.toLp_ofLp] at hclose
    calc
      ‖operator point‖ = ‖operator (WithLp.toLp 2 nearby) +
          operator (point - WithLp.toLp 2 nearby)‖ := by rw [map_sub, add_comm, sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add hbase (operator.le_opNorm_of_le hdist))
  have hbound : ‖operator‖ ≤ 20 * Real.sqrt n := by linarith only [habsorb]
  exact fun point => operator.le_of_opNorm_le hbound (WithLp.toLp 2 point)

private theorem evaluation_sq_le {C : ℝ}
    (hupper : ∀ x : Vec n, euclidean (evaluation g x) ≤ C * Real.sqrt n * euclidean x)
    (point : Vec n) :
    euclidean (evaluation g point) ^ 2 ≤ C ^ 2 * n * euclidean point ^ 2 := by
  have hsq := pow_le_pow_left₀ ((admissible_euclidean _).2.1 _) (hupper point) 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq

theorem generators_sq_le_of_evaluation_le {C : ℝ}
    (hupper : ∀ x : Vec n, euclidean (evaluation g x) ≤ C * Real.sqrt n * euclidean x) :
    ∀ vec : Vec (2 * n), ∑ row, (generators g *ᵥ vec) row ^ 2 ≤
      C ^ 2 * n * ∑ idx, vec idx ^ 2 := by
  intro vec
  let result := generators g *ᵥ vec
  rw [← euclidean_sq, ← euclidean_sq]
  change euclidean result ^ 2 ≤ _
  by_cases hzero : result = 0
  · rw [hzero, (admissible_euclidean n).2.2.1 0 |>.mpr rfl, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hself : euclidean result ^ 2 = evaluation g result ⬝ᵥ vec := by
    rw [euclidean_sq, evaluation, mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec]
    simp only [dotProduct, pow_two, result]
  apply le_of_mul_le_mul_left _ (pow_pos ((admissible_euclidean _).pos hzero) 2)
  calc
    _ = (evaluation g result ⬝ᵥ vec) ^ 2 := by rw [← hself, sq (euclidean result ^ 2)]
    _ ≤ euclidean (evaluation g result) ^ 2 * euclidean vec ^ 2 := by
      rw [euclidean_sq, euclidean_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ C ^ 2 * n * euclidean result ^ 2 * euclidean vec ^ 2 :=
      mul_le_mul_of_nonneg_right (evaluation_sq_le hupper result) (sq_nonneg _)
    _ = _ := by ring

theorem upper_of_net
    (hnet : ∀ x : Vec n, euclidean x = 1 → ∃ v ∈ net, euclidean (x - v) ≤ 1 / 2)
    (htest : ∀ v ∈ net, ∑ j, evaluation g v j ^ 2 ≤ 100 * (n : ℝ)) :
    (∀ x : Vec n, ∑ j, evaluation g x j ^ 2 ≤ 400 * n * euclidean x ^ 2) ∧
    (∀ vec : Vec (2 * n), ∑ row, (generators g *ᵥ vec) row ^ 2 ≤
      400 * n * ∑ idx, vec idx ^ 2) := by
  have hupper := evaluation_le_of_net hnet htest
  constructor
  · intro point
    rw [← euclidean_sq]
    simpa only [show (20 : ℝ) ^ 2 = 400 by norm_num] using evaluation_sq_le hupper point
  · simpa only [show (20 : ℝ) ^ 2 = 400 by norm_num] using
      generators_sq_le_of_evaluation_le hupper

private theorem evaluation_sum_abs_le {C : ℝ} (hC : 0 < C)
    (hupper : ∀ x : Vec n, euclidean (evaluation g x) ≤ C * Real.sqrt n * euclidean x)
    (point : Vec n) :
    ∑ idx, |evaluation g point idx| ≤ ((2 * n : ℕ) : ℝ) * C * euclidean point := by
  have hnorm := (admissible_euclidean n).2.1 point
  apply le_of_sq_le_sq _ (by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (2 * n) => (1 : ℝ)) (fun idx => |evaluation g point idx|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs, ← euclidean_sq] at hcs
  refine hcs.trans ((mul_le_mul_of_nonneg_left (evaluation_sq_le hupper point)
    (by positivity : 0 ≤ ((2 * n : ℕ) : ℝ))).trans ?_)
  push_cast
  calc
    _ ≤ 2 * (n : ℝ) * (C ^ 2 * (2 * n) * euclidean point ^ 2) := by
      gcongr
      linarith
    _ = _ := by ring

theorem spread_of_net {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hupper : ∀ x : Vec n, euclidean (evaluation g x) ≤ C * Real.sqrt n * euclidean x)
    (hnet : ∀ x : Vec n, euclidean x = 1 → ∃ v ∈ net, euclidean (x - v) ≤ a / (2 * C))
    (htest : ∀ v ∈ net, ((2 * n : ℕ) : ℝ) * a ≤ ∑ j, |evaluation g v j|) :
    Spread g (a / 2) := by
  have hunit (point : Vec n) (hpoint : euclidean point = 1) :
      ((2 * n : ℕ) : ℝ) * (a / 2) ≤ ∑ idx, |evaluation g point idx| := by
    obtain ⟨nearby, hmem, hclose⟩ := hnet point hpoint
    have herr : ∑ idx, |evaluation g (point - nearby) idx| ≤ ((2 * n : ℕ) : ℝ) * (a / 2) := by
      refine (evaluation_sum_abs_le hC hupper _).trans ?_
      refine (mul_le_mul_of_nonneg_left hclose (by positivity :
        0 ≤ ((2 * n : ℕ) : ℝ) * C)).trans_eq ?_
      field_simp
    have htri : (∑ idx, |evaluation g nearby idx|) ≤
        (∑ idx, |evaluation g point idx|) + ∑ idx, |evaluation g (point - nearby) idx| := by
      rw [map_sub, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun idx _ => ?_
      rw [Pi.sub_apply]
      simpa only [sub_zero, abs_sub_comm (evaluation g nearby idx), add_comm] using
        abs_sub_le (evaluation g nearby idx) (evaluation g point idx) 0
    linarith only [htest nearby hmem, herr, htri]
  intro point
  by_cases hzero : point = 0
  · simp [hzero, euclidean]
  have hpos := (admissible_euclidean n).pos hzero
  have hdir : euclidean ((euclidean point)⁻¹ • point) = 1 := by
    rw [(admissible_euclidean n).2.2.2.1, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hscaled := hunit _ hdir
  rw [map_smul] at hscaled
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
    ← Finset.mul_sum, le_inv_mul_iff₀ hpos] at hscaled
  rwa [mul_comm _ (euclidean point)]

theorem lower_of_net {a : ℝ} (ha : 0 < a)
    (hupper : ∀ x : Vec n, ∑ j, evaluation g x j ^ 2 ≤ 400 * n * euclidean x ^ 2)
    (hnet : ∀ x : Vec n, euclidean x = 1 → ∃ v ∈ net, euclidean (x - v) ≤ a / 40)
    (htest : ∀ v ∈ net, (2 * n : ℝ) * a ≤ ∑ j, |evaluation g v j|) :
    Spread g (a / 2) := by
  refine spread_of_net (g := g) (net := net) ha (by norm_num : (0 : ℝ) < 20) ?_ ?_ ?_
  · intro point
    have hnorm := (admissible_euclidean n).2.1 point
    apply le_of_sq_le_sq _ (by positivity)
    rw [euclidean_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show (20 : ℝ) ^ 2 = 400 by norm_num]
    exact hupper point
  · simpa only [show (2 : ℝ) * 20 = 40 by norm_num] using hnet
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using htest

end CubeRadius
end
