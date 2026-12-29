module
public import CubeRadius.FixedTest
public import CubeRadius.Generators
public import CubeRadius.Potential
public import CubeRadius.Selection

@[expose] public section
noncomputable section
open Filter Matrix MeasureTheory Real

namespace CubeRadius

open Scales Rounding

variable {n : ℕ} {sample : Sample n}

theorem PostRounding_record (out : PostRounding (generators sample))
    (rounded : Union.Coeff n) (hnear : 2 * fsq (generators sample * rounded -
      generators sample * out.coeff) ≤ lam n) :
    let rank := Union.recordIndex n out.d
    ∃ selected : Finset (Fin (2 * n)), selected.card ≤ rank ∧
      (4 * (lowerK n : ℝ) ≤ rank → B₀ * (rank : ℝ) ^ 2 / 256 ≤
        ∑ j ∈ selected, (generators sample).col j ⬝ᵥ
          (Field.A rounded (lam n) (generators sample) *ᵥ (generators sample).col j)) := by
  intro rank
  by_cases hlarge : 4 * (lowerK n : ℝ) ≤ rank
  · obtain ⟨_, hd, hmass⟩ := out.large hlarge
    obtain ⟨hsize, hlo, hhi⟩ := Frame.selection_count (Nat.cast_pos.mp out.index_pos)
    have hb : 0 < B₀ := by norm_num [B₀]
    obtain ⟨selected, hcount, hcols⟩ := Frame.select_large_columns
      (generators sample * out.coeff) (generators sample) out.weight
      (lam_pos out.dim) (lowerK_pos out.dim) hb (t_pos out.dim)
      out.weight_nonneg out.trace_le (le_trans (by linarith only [hd]) hmass) hhi
    refine ⟨selected, hcount.trans_le hsize, fun _ => ?_⟩
    unfold Field.A Field.regularized
    rw [Field.gram_eq]
    rw [← hcount] at hlo
    exact Frame.selected_energy_lower _ _ _ _ rfl (lowerK_pos out.dim) hb (t_pos out.dim)
      hnear hlo hcols
  · exact ⟨∅, by simp, fun h => (hlarge h).elim⟩

theorem PostRounding_fails (out : PostRounding (generators sample))
    (hdim : 128 * (lowerK n : ℝ) ≤ n)
    (hsize : 38400 * lowerK n * t n ^ 2 < (n : ℝ) ^ 2)
    {rounded : Union.Coeff n} (hnorm : fsq rounded ≤ t n)
    (hnear : 2 * fsq (generators sample * rounded - generators sample * out.coeff) ≤ lam n)
    (hu : Field.recordTrace rounded sample ≤ 16 * Union.recordIndex n out.d) :
    ∃ selected : Finset (Fin (2 * n)), selected.card ≤ Union.recordIndex n out.d ∧
      600 * (Union.recordIndex n out.d : ℝ) ^ 2 < Field.recordEnergy rounded selected sample := by
  obtain ⟨selected, hcard, henergy⟩ := PostRounding_record out rounded hnear
  obtain ⟨hs, hi, hf, hcols, _⟩ := Union.recordProjection_spec rounded selected
  refine ⟨selected, hcard, Field.record_energy_gt rounded (lam_pos out.dim) hf hs hi
    (generators sample) hnorm (t_pos out.dim) rfl out.index_pos hu ?_ ?_ B₀_large ?_⟩
  · rw [Fintype.card_fin]; linarith only [hdim]
  · rwa [Fintype.card_fin]
  · exact fun h => ⟨selected, hcols, henergy h⟩

theorem exclude_small_basis {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ (exception : Set (Sample n)) (prefactor rate : ℝ), 0 ≤ prefactor →
      gaussianLaw n exception ≤ ENNReal.ofReal (prefactor * exp (-(rate * (n : ℝ)))) →
      ∃ good : Set (Sample n), MeasurableSet good ∧
        gaussianLaw n goodᶜ ≤ ENNReal.ofReal ((prefactor + 1) * exp (-(min rate 1 * (n : ℝ)))) ∧
        ∀ g ∈ good, g ∉ exception ∧ (Union.DesignBound (generators g) C → ¬SmallBasis g (t n)) := by
  filter_upwards [eventual_regime, eventual_lower_parameters, Union.eventual_grid_trace hC]
    with n hr hparams hgrid exception prefactor rate hp hex
  obtain ⟨good, hmeas, hprob, hgood⟩ := Union.gaussian_grid_good hr hparams.1
    Field.recordTrace Field.recordEnergy (Field.grid_record_tail hr.dim) exception hp hex
  refine ⟨good, hmeas, hprob, fun g hg => ⟨(hgood g hg).1, ?_⟩⟩
  rintro hdesign ⟨coeff, hunit, hcost, hnorm⟩
  obtain ⟨out⟩ := post_rounding hr.dim hunit hcost hnorm
  obtain ⟨rounded, hle, herr, htest⟩ := (hgood g hg).2 out.d out.d_nonneg out.d_le
    out.coeff out.norm out.size
  obtain ⟨hnear, hu⟩ := hgrid _ hdesign _ out.index_mem out.coeff rounded herr
    out.trial out.trial_le out.residual_le
  have htrace : Field.recordTrace rounded g ≤ 16 * Union.recordIndex n out.d := by
    change Field.u rounded (lam n) (generators g) ≤ _
    rw [Field.u, Field.A, Field.regularized, Field.gram_eq]
    linarith only [hu, Nat.cast_nonneg (α := ℝ) (Union.recordIndex n out.d)]
  obtain ⟨selected, hcard, hgt⟩ := PostRounding_fails out hparams.2.2.1 hparams.2.2.2
    (hle.trans out.norm) hnear htrace
  exact hgt.not_ge (htest selected hcard htrace)

theorem gaussianLower_of_eventually {c b C : ℝ} (hc : 0 < c) (hb : 0 < b) (hC : 0 < C)
    (he : ∀ᶠ n in atTop, ∃ good : Set (Sample n), MeasurableSet good ∧
      gaussianLaw n goodᶜ ≤ ENNReal.ofReal (C * exp (-(b * (n : ℝ)))) ∧
      ∀ g ∈ good, Admissible (polarGauge g) ∧ ∀ D, Fits (polarGauge g) D → c * scale n ≤ D) :
    GaussianLower := by
  obtain ⟨cut, hcut⟩ := eventually_atTop.1 he
  refine ⟨c, b, max C (exp (b * cut)), hc, hb, lt_max_of_lt_left hC, fun n _ => ?_⟩
  by_cases hn : cut ≤ n
  · obtain ⟨good, hm, hp, hg⟩ := hcut n hn
    exact ⟨good, hm, hp.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)), hg⟩
  · refine ⟨∅, MeasurableSet.empty, ?_, by simp⟩
    rw [Set.compl_empty, measure_univ, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [← exp_add, one_le_exp_iff]
    rw [← sub_eq_add_neg, sub_nonneg]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) hb.le

theorem gaussianLower_of_design {spread bound prefactor rate : ℝ}
    (hs : 0 < spread) (hb : 0 ≤ bound) (hp : 0 ≤ prefactor) (hr : 0 < rate)
    (he : ∀ᶠ n in atTop, ∃ exception : Set (Sample n),
      gaussianLaw n exception ≤ ENNReal.ofReal (prefactor * exp (-(rate * (n : ℝ)))) ∧
      ∀ g ∉ exception, Spread g spread ∧ Union.DesignBound (generators g) bound) :
    GaussianLower := by
  apply gaussianLower_of_eventually (mul_pos hs a₀_pos) (lt_min hr zero_lt_one)
    (show 0 < prefactor + 1 by positivity)
  filter_upwards [he, exclude_small_basis hb, eventually_ge_atTop 2] with n hex htest hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨exception, hprob, hbase⟩ := hex
  obtain ⟨good, hmeas, hgood, hno⟩ := htest exception prefactor rate hp hprob
  refine ⟨good, hmeas, hgood, fun g hg => ?_⟩
  obtain ⟨hmem, hbad⟩ := hno g hg
  obtain ⟨hspread, hdesign⟩ := hbase g hmem
  refine ⟨admissible_polarGauge (hspread.injective hs), fun D hf => ?_⟩
  rw [mul_assoc]
  exact le_of_not_gt fun hlt => hbad hdesign (hspread.smallBasis hs hf hlt.le)

end CubeRadius
end
