module
public import CubeRadius.Target

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace CubeRadius

variable {n : ℕ} {p : Vec n → ℝ} {D D' : ℝ}

theorem scale_pos (hn : 2 ≤ n) : 0 < scale n := by
  have h : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.log_pos h) _)

theorem Fits.mono (hf : Fits p D) (hle : D ≤ D') : Fits p D' := by
  obtain ⟨hD, equiv, he⟩ := hf
  exact ⟨hD.trans hle, equiv, fun x =>
    ⟨(he x).1, (he x).2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩⟩

theorem admissible_sup (n : ℕ) : Admissible (fun x : Vec n => ‖x‖) :=
  ⟨continuous_norm, norm_nonneg, fun _ => norm_eq_zero, fun a x => by
    simp only [norm_smul, Real.norm_eq_abs], norm_add_le⟩

theorem fits_sup (n : ℕ) : Fits (fun x : Vec n => ‖x‖) 1 :=
  ⟨le_rfl, LinearEquiv.refl ℝ _, fun x => by simp⟩

theorem Fits.distance_le (hf : Fits p D) : distance p ≤ D :=
  csInf_le (show BddBelow {d | Fits p d} from ⟨1, fun _ h => h.1⟩) hf

theorem Fits.le_distance (hf : Fits p D) (hl : ∀ d, Fits p d → D' ≤ d) :
    D' ≤ distance p :=
  le_csInf (show {d | Fits p d}.Nonempty from ⟨D, hf⟩) hl

theorem distance_sup (n : ℕ) : distance (fun x : Vec n => ‖x‖) = 1 :=
  le_antisymm (fits_sup n).distance_le ((fits_sup n).le_distance fun _ h => h.1)

theorem radius_bounds (hu : ∀ p : Vec n → ℝ, Admissible p → Fits p D)
    (hl : ∃ p : Vec n → ℝ, Admissible p ∧ ∀ d, Fits p d → D' ≤ d) :
    D' ≤ radius n ∧ radius n ≤ D := by
  let spaces := {d : ℝ | ∃ p : Vec n → ℝ, Admissible p ∧ d = distance p}
  have hb : D ∈ upperBounds spaces := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hu p hp).distance_le
  obtain ⟨p, hp, hlow⟩ := hl
  have hm : distance p ∈ spaces := ⟨p, hp, rfl⟩
  exact ⟨((hu p hp).le_distance hlow).trans (le_csSup ⟨D, hb⟩ hm), csSup_le ⟨_, hm⟩ hb⟩

theorem radiusOrder_of_bounds : UniversalUpper → WitnessLower → RadiusOrder := by
  rintro ⟨upper, hu, hup⟩ ⟨lower, hl, hlow⟩
  exact ⟨lower, upper, hl, hu, fun n hn => radius_bounds (hup n hn) (hlow n hn)⟩

instance gaussianLaw_probability (n : ℕ) : IsProbabilityMeasure (gaussianLaw n) := by
  unfold gaussianLaw
  infer_instance

theorem eventually_good_sample {b C : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ good : Set (Sample n),
      gaussianLaw n goodᶜ ≤ ENNReal.ofReal (C * Real.exp (-(b * n))) → good.Nonempty := by
  have ht : Tendsto (fun n : ℕ => C * Real.exp (-(b * n))) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb)).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn good hg
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty.mp he, Set.compl_empty, measure_univ] at hg
  exact (not_lt_of_ge hg) (ENNReal.ofReal_lt_one.mpr hn)

theorem witnessLower_of_gaussian : GaussianLower → WitnessLower := by
  rintro ⟨lower, rate, prefactor, hl, hr, _, hgood⟩
  obtain ⟨cut, hcut⟩ := eventually_atTop.1 (eventually_good_sample (C := prefactor) hr)
  let bound := 1 + ∑ j ∈ Finset.range cut, |scale j|
  have hpos : 0 < bound := by unfold bound; positivity
  refine ⟨min lower (1 / bound), lt_min hl (by positivity), fun n hn => ?_⟩
  by_cases h : cut ≤ n
  · obtain ⟨good, _, hprob, hall⟩ := hgood n hn
    obtain ⟨sample, hm⟩ := hcut n h good hprob
    obtain ⟨ha, hmin⟩ := hall sample hm
    exact ⟨_, ha, fun d hd => (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (scale_pos hn).le).trans (hmin d hd)⟩
  · have hs : scale n ≤ bound := by
      have hm := Finset.single_le_sum (f := fun j => |scale j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge h))
      unfold bound
      linarith [le_abs_self (scale n)]
    refine ⟨_, admissible_sup n, fun d hd => le_trans ?_ hd.1⟩
    calc
      _ ≤ (1 / bound) * bound :=
        mul_le_mul (min_le_right _ _) hs (scale_pos hn).le (by positivity)
      _ = 1 := div_mul_cancel₀ _ hpos.ne'

theorem goal_of_upper_gaussian (upper : UniversalUpper) (gaussian : GaussianLower) : Goal :=
  let lower := witnessLower_of_gaussian gaussian
  ⟨upper, lower, radiusOrder_of_bounds upper lower, gaussian⟩

end CubeRadius
end
