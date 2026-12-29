module

public import CubeRadius.Field
public import CubeRadius.Moments
public import CubeRadius.Projection

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.Frobenius

namespace CubeRadius.Field

variable {Row Col Aux : Type} [Fintype Row] [Fintype Col] [Fintype Aux]

theorem Controlled.integrable_gaussianPi {Index : Type} [Fintype Index]
    {test : (Index → ℝ) → ℝ} (hyp : Controlled test) :
    Integrable test (Measure.pi (fun _ : Index => gaussianReal 0 1)) := by
  obtain ⟨_, _, hbound⟩ := hyp.abs_bound
  exact integrable_gaussianPi_of_polynomial_growth hyp.continuous.aestronglyMeasurable hbound

variable [DecidableEq Row] [DecidableEq Col]
    (coeff : Matrix Col Aux ℝ) {ridge : ℝ} (hridge : 0 < ridge)
    {proj : Matrix Col Col ℝ} (fixes : proj * coeff = coeff)
    (symm : projᵀ = proj) (idem : proj * proj = proj)

local notation "mat" => gaussianSampleMatrix (Row := Row) (Col := Col)
local notation "γπ" => Measure.pi (fun _ : Row × Col => gaussianReal 0 1)

omit [DecidableEq Col] in
include hridge in
theorem controlled_weightDeriv (proj : Matrix Col Col ℝ) (slack : ℝ) (degree : ℕ)
    (delta : Matrix Row Col ℝ) :
    Controlled (fun sample => Moments.weightDeriv (energy coeff ridge proj)
      (budget coeff ridge slack) degree (mat sample) delta) := by
  have hscalar := (Controlled.const ((degree : ℝ) + 1)).mul
    (controlled_weight (Row := Row) coeff hridge slack proj degree)
  have hslope := (controlled_fderiv_energy coeff hridge proj delta).sub
    ((Controlled.const 2).mul (controlled_fderiv_budget coeff hridge slack delta))
  exact hscalar.mul hslope

include hridge fixes symm idem

theorem moments_test {slack : ℝ} (hslack : 0 ≤ slack)
    (width : proj.trace ≤ Fintype.card Row + slack) :
    Moments.Test (Row := Row) (V coeff ridge proj) (energy coeff ridge proj)
      (budget coeff ridge slack) where
  field_diff point := (variation_V coeff hridge proj point 0).differentiableAt
  energy_diff point := (variation_energy coeff hridge proj point 0).differentiableAt
  budget_diff point := (variation_budget coeff hridge slack point 0).differentiableAt
  energy_eq := energy_eq_sum coeff ridge proj
  budget_nonneg := budget_nonneg coeff hridge hslack
  divergence_le := divergence_V_le coeff hridge fixes width
  energy_le := fderiv_energy_along_V_le coeff hridge fixes symm idem
  budget_ge := fderiv_budget_along_V_ge coeff hridge fixes hslack
  field_int degree _ row col :=
    (controlled_weightedField coeff hridge slack proj (degree + 1) (row, col)).integrable_gaussianPi
  diag_int degree _ row col := by
    have hfirst := (controlled_sampleDiagonal coeff hridge proj (row, col)).mul
      (controlled_weight coeff hridge slack proj (degree + 1))
    have hsecond := (controlled_sampleField coeff hridge proj (row, col)).mul
      (controlled_weightDeriv coeff hridge proj slack degree (single row col 1))
    exact (hfirst.add hsecond).integrable_gaussianPi
  mul_int degree _ row col :=
    (controlled_sample_mul_weightedField coeff hridge slack proj (degree + 1)
      (row, col)).integrable_gaussianPi

theorem fixed_record_tail {rank : ℕ} (hrank : 0 < rank)
    (width : proj.trace ≤ (Fintype.card Row : ℝ) + rank) :
    (γπ) {sample | u coeff ridge (mat sample) ≤ 16 * (rank : ℝ) ∧
      600 * (rank : ℝ) ^ 2 < energy coeff ridge proj (mat sample)} ≤
    ENNReal.ofReal (((Fintype.card (Row × Col) : ℝ) * (Fintype.card (Row × Col) + 2)) /
      2 ^ (2 * rank ^ 2)) := by
  have test := moments_test coeff hridge fixes symm idem (Nat.cast_nonneg rank) width
  obtain ⟨hint, hfirst⟩ := test.first_moment (energy_le_sum_sq coeff hridge symm idem)
  exact test.fixed_record_tail hint (by positivity) hfirst hrank
    (u_nonneg coeff hridge) (fun _ => rfl)

omit hridge fixes symm idem

theorem fixed_record_tail_fin {dim rank : ℕ} (coeff : Matrix (Fin (2 * dim)) Aux ℝ)
    {ridge : ℝ} (hridge : 0 < ridge) {proj : Matrix (Fin (2 * dim)) (Fin (2 * dim)) ℝ}
    (fixes : proj * coeff = coeff) (symm : projᵀ = proj) (idem : proj * proj = proj)
    (hrank : 0 < rank) (width : proj.trace ≤ (dim : ℝ) + rank) :
    (Measure.pi (fun _ : Fin dim × Fin (2 * dim) => gaussianReal 0 1))
      {sample | u coeff ridge (gaussianSampleMatrix sample) ≤ 16 * (rank : ℝ) ∧
        600 * (rank : ℝ) ^ 2 < energy coeff ridge proj (gaussianSampleMatrix sample)} ≤
      ENNReal.ofReal (8 * (dim : ℝ) ^ 4 / 2 ^ (2 * rank ^ 2)) := by
  have test := moments_test (Row := Fin dim) coeff hridge fixes symm idem (Nat.cast_nonneg rank)
    (by simpa only [Fintype.card_fin] using width)
  exact test.fixed_record_tail_fin hrank (energy_le_sum_sq coeff hridge symm idem)
    (u_nonneg coeff hridge) (fun _ => rfl)

section Records

open Scales

variable {dim rank : ℕ}

def recordTrace (coeff : Union.Coeff dim) (sample : Sample dim) :=
  u coeff (lam dim) (gaussianSampleMatrix sample)

def recordEnergy (coeff : Union.Coeff dim) (chosen : Finset (Fin (2 * dim)))
    (sample : Sample dim) :=
  energy coeff (lam dim) (Union.recordProjection coeff chosen) (gaussianSampleMatrix sample)

theorem measurableSet_record_failure (hdim : 2 ≤ dim) (rank : ℕ) (coeff : Union.Coeff dim)
    (chosen : Finset (Fin (2 * dim))) :
    MeasurableSet (Union.testFailure recordTrace recordEnergy rank coeff chosen) := by
  have htr : Continuous (recordTrace coeff) :=
    (controlled_A (Row := Fin dim) coeff (lam_pos hdim)).tr.continuous
  have hen : Continuous (recordEnergy coeff chosen) :=
    (controlled_energy (Row := Fin dim) coeff (lam_pos hdim)
      (Union.recordProjection coeff chosen)).continuous
  exact (measurableSet_le htr.measurable measurable_const).inter
    (measurableSet_lt measurable_const hen.measurable)

theorem record_tail (hdim : 2 ≤ dim) (hrank : 0 < rank)
    (coeff : Union.Coeff dim) (chosen : Finset (Fin (2 * dim))) (hchosen : chosen.card ≤ rank) :
    gaussianLaw dim (Union.testFailure recordTrace recordEnergy rank coeff chosen) ≤
      ENNReal.ofReal (Union.tail dim rank) := by
  obtain ⟨hsymm, hidem, hfix, _, htrace⟩ := Union.recordProjection_spec coeff chosen
  have hwidth := htrace.trans (add_le_add_right (Nat.cast_le.mpr hchosen) _)
  rw [Union.tail, inv_pow, ← div_eq_mul_inv]
  exact fixed_record_tail_fin coeff (lam_pos hdim) hfix hsymm hidem hrank hwidth

theorem grid_record_tail (hdim : 2 ≤ dim) (rank : ℕ) (hindex : rank ∈ Union.indices dim)
    (coeff : Union.Coeff dim) (_ : fsq coeff ≤ t dim)
    (chosen : Finset (Fin (2 * dim))) (hchosen : chosen.card ≤ rank) :
    gaussianLaw dim (Union.testFailure recordTrace recordEnergy rank coeff chosen) ≤
      ENNReal.ofReal (Union.tail dim rank) := by
  have hk : 0 < lowerK dim := by exact_mod_cast lowerK_pos hdim
  exact record_tail hdim (hk.trans_le (Finset.mem_Icc.mp hindex).1) coeff chosen hchosen

end Records

end CubeRadius.Field
end
