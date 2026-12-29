module

public import CubeRadius.Frame
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Matrix

namespace CubeRadius.Frame

variable {Axis Gen : Type*} [Fintype Axis] [Fintype Gen]

theorem select_of_weighted_sum (weight value : Gen → ℝ) (hweight : ∀ gen, 0 ≤ weight gen)
    (hcap : ∀ gen, weight gen * value gen ≤ 1)
    {cutoff target : ℝ} (hcutoff : 0 ≤ cutoff)
    (htotal : target + (∑ gen, weight gen) * cutoff ≤ ∑ gen, weight gen * value gen)
    {count : ℕ} (hcount : count ≤ ⌈target⌉₊) :
    ∃ selected : Finset Gen, selected.card = count ∧ ∀ gen ∈ selected, cutoff ≤ value gen := by
  let good := Finset.univ.filter fun gen => cutoff ≤ value gen
  have hbound : ∑ gen, weight gen * value gen ≤
      ∑ gen, ((if cutoff ≤ value gen then (1 : ℝ) else 0) + weight gen * cutoff) := by
    refine Finset.sum_le_sum fun gen _ => ?_
    split
    · exact (hcap gen).trans (le_add_of_nonneg_right (mul_nonneg (hweight gen) hcutoff))
    · rename_i hlt
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hlt) (hweight gen)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.sum_mul] at hbound
  have hcard : target ≤ (good.card : ℝ) :=
    le_of_add_le_add_right (htotal.trans hbound)
  obtain ⟨selected, hsub, hsize⟩ :=
    Finset.exists_subset_card_eq (hcount.trans (Nat.ceil_le.mpr hcard))
  exact ⟨selected, hsize, fun _ hmem => (Finset.mem_filter.mp (hsub hmem)).2⟩

theorem selection_count {radius : ℕ} (hpos : 0 < radius) :
    max 1 (radius / 8) ≤ radius ∧
    (radius : ℝ) / 16 ≤ (max 1 (radius / 8) : ℕ) ∧
    max 1 (radius / 8) ≤ ⌈(radius : ℝ) / 8⌉₊ := by
  have hceil := Nat.le_ceil ((radius : ℝ) / 8)
  have hcover : radius ≤ 8 * ⌈(radius : ℝ) / 8⌉₊ := by
    exact_mod_cast (show (radius : ℝ) ≤ 8 * (⌈(radius : ℝ) / 8⌉₊ : ℝ) by linarith)
  refine ⟨by omega, ?_, by omega⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  exact_mod_cast (show radius ≤ max 1 (radius / 8) * 16 by omega)

variable [DecidableEq Axis] [DecidableEq Gen]

theorem retained_mass_of_large_r (initial rounded : Matrix Axis Axis ℝ)
    (generators : Matrix Axis Gen ℝ) (weight : Gen → ℝ)
    {reg limit : ℝ} {radius : ℕ} (hreg : 0 < reg) (hlimit : 1 ≤ limit)
    (hweight : ∀ gen, 0 ≤ weight gen)
    (hceil : radius = ⌈limit + mass initial generators reg weight⌉₊)
    (hlarge : 4 * limit ≤ (radius : ℝ))
    {lift : Matrix (Index Axis Gen) Axis ℝ}
    (hright : enlarged rounded generators reg weight * lift = 1)
    (hres : fsq ((1 - lift * enlarged rounded generators reg weight) -
      (1 - rowProjection (enlarged initial generators reg weight))) ≤
        3 / 1023 * (limit + mass initial generators reg weight)) :
    (radius : ℝ) / 4 ≤ mass rounded generators reg weight := by
  have hround : (radius : ℝ) < limit + mass initial generators reg weight + 1 := by
    rw [hceil]
    exact Nat.ceil_lt_add_one (add_nonneg (by linarith only [hlimit])
      (mass_nonneg initial generators weight hreg hweight))
  have hhalf : (radius : ℝ) / 2 ≤ mass initial generators reg weight := by
    linarith only [hround, hlarge, hlimit]
  have hdom : limit ≤ mass initial generators reg weight := by
    linarith only [hhalf, hlarge, hlimit]
  refine le_trans ?_ (mass_lower_of_residual initial generators weight hreg hweight
    hright hdom hres)
  linarith only [hhalf]

theorem select_large_columns (rounded : Matrix Axis Axis ℝ) (generators : Matrix Axis Gen ℝ)
    (weight : Gen → ℝ) {reg limit threshold budget : ℝ} {radius count : ℕ}
    (hreg : 0 < reg) (hlimit : 0 < limit) (hthreshold : 0 < threshold) (hbudget : 0 < budget)
    (hweight : ∀ gen, 0 ≤ weight gen)
    (htrace : (diagonal weight).trace ≤ limit / (threshold * budget))
    (hmass : (radius : ℝ) / 4 ≤ mass rounded generators reg weight)
    (hcount : count ≤ ⌈(radius : ℝ) / 8⌉₊) :
    ∃ selected : Finset Gen, selected.card = count ∧ ∀ gen ∈ selected,
      threshold * radius * budget / (8 * limit) ≤
        generators.col gen ⬝ᵥ (inverseGram rounded generators reg weight *ᵥ generators.col gen) := by
  rw [Matrix.trace_diagonal] at htrace
  rw [mass_eq_sum] at hmass
  let cutoff := threshold * radius * budget / (8 * limit)
  have hcutoff : 0 ≤ cutoff := by unfold cutoff; positivity
  have hsmall : (∑ gen, weight gen) * cutoff ≤ (radius : ℝ) / 8 := by
    refine (mul_le_mul_of_nonneg_right htrace hcutoff).trans (le_of_eq ?_)
    unfold cutoff
    field_simp
  refine select_of_weighted_sum weight _ hweight ?_ hcutoff ?_ hcount
  · intro gen
    exact rowProjection_weighted_le_one (enlarged_dual rounded generators weight hreg)
      (hweight gen) (enlarged_last_col rounded generators weight reg gen)
  · exact le_trans (by linarith only [hsmall]) hmass

theorem selected_energy_lower (rounded grid : Matrix Axis Axis ℝ)
    (generators : Matrix Axis Gen ℝ) (weight : Gen → ℝ) {reg limit threshold budget : ℝ}
    (hreg : reg = limit / budget) (hlimit : 0 < limit)
    (hthreshold : 0 < threshold) (hbudget : 0 < budget)
    (hnear : 2 * fsq (grid - rounded) ≤ reg)
    {radius : ℕ} {selected : Finset Gen} (hcount : (radius : ℝ) / 16 ≤ selected.card)
    (hcols : ∀ gen ∈ selected, threshold * radius * budget / (8 * limit) ≤
      generators.col gen ⬝ᵥ (inverseGram rounded generators reg weight *ᵥ generators.col gen)) :
    threshold * (radius : ℝ) ^ 2 / 256 ≤
      ∑ gen ∈ selected, generators.col gen ⬝ᵥ
        ((reg • (grid * gridᵀ + reg • (1 : Matrix Axis Axis ℝ))⁻¹) *ᵥ generators.col gen) := by
  have hpos : 0 < reg := hreg.symm ▸ div_pos hlimit hbudget
  have hcomp := ridge_inverse_comparison rounded generators weight grid hpos hnear
  calc
    _ = ((radius : ℝ) / 16) * (threshold * radius / 16) := by ring
    _ ≤ (selected.card : ℝ) * (threshold * radius / 16) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∑ _gen ∈ selected, threshold * (radius : ℝ) / 16 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun gen hmem => ?_
      have hvec := hcomp.dotProduct_mulVec_nonneg (generators.col gen)
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec (reg / 2), dotProduct_smul, smul_eq_mul] at hvec
      refine le_trans ?_ (sub_nonneg.mp hvec)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hcols gen hmem)
        (show 0 ≤ reg / 2 by positivity))
      rw [hreg]
      field_simp
      ring

theorem large_r_selection (rounded grid : Matrix Axis Axis ℝ)
    (generators : Matrix Axis Gen ℝ) (weight : Gen → ℝ)
    {reg limit threshold budget extra : ℝ} {radius : ℕ}
    (hreg : reg = limit / budget) (hlimit : 0 < limit)
    (hthreshold : 0 < threshold) (hbudget : 0 < budget)
    (hweight : ∀ gen, 0 ≤ weight gen)
    (htrace : (diagonal weight).trace ≤ limit / (threshold * budget))
    (hhalf : (radius : ℝ) / 2 ≤ extra)
    (hmass : extra / 2 ≤ mass rounded generators reg weight)
    (hnear : 2 * fsq (grid - rounded) ≤ reg) :
    ∃ selected : Finset Gen, selected.card ≤ radius ∧
      threshold * (radius : ℝ) ^ 2 / 256 ≤
        ∑ gen ∈ selected, generators.col gen ⬝ᵥ
          ((reg • (grid * gridᵀ + reg • (1 : Matrix Axis Axis ℝ))⁻¹) *ᵥ generators.col gen) := by
  rcases Nat.eq_zero_or_pos radius with heq | hpos
  · exact ⟨∅, by simp [heq]⟩
  have hregpos : 0 < reg := hreg.symm ▸ div_pos hlimit hbudget
  obtain ⟨hle, hlo, hhi⟩ := selection_count hpos
  obtain ⟨selected, hcard, hcols⟩ := select_large_columns rounded generators weight
    hregpos hlimit hthreshold hbudget hweight htrace
    (show (radius : ℝ) / 4 ≤ _ by linarith only [hhalf, hmass]) hhi
  refine ⟨selected, hcard.le.trans hle, ?_⟩
  exact selected_energy_lower rounded grid generators weight hreg hlimit hthreshold hbudget
    hnear (by rw [hcard]; exact hlo) hcols

theorem large_r_selection_of_residual (initial rounded grid : Matrix Axis Axis ℝ)
    (generators : Matrix Axis Gen ℝ) (weight : Gen → ℝ)
    {reg limit threshold budget : ℝ} {radius : ℕ}
    (hreg : reg = limit / budget) (hlimit : 1 ≤ limit)
    (hthreshold : 0 < threshold) (hbudget : 0 < budget)
    (hweight : ∀ gen, 0 ≤ weight gen)
    (htrace : (diagonal weight).trace ≤ limit / (threshold * budget))
    (hceil : radius = ⌈limit + mass initial generators reg weight⌉₊)
    (hlarge : 4 * limit ≤ (radius : ℝ))
    {lift : Matrix (Index Axis Gen) Axis ℝ}
    (hright : enlarged rounded generators reg weight * lift = 1)
    (hres : fsq ((1 - lift * enlarged rounded generators reg weight) -
      (1 - rowProjection (enlarged initial generators reg weight))) ≤
        3 / 1023 * (limit + mass initial generators reg weight))
    (hnear : 2 * fsq (grid - rounded) ≤ reg) :
    ∃ selected : Finset Gen, selected.card ≤ radius ∧
      threshold * (radius : ℝ) ^ 2 / 256 ≤
        ∑ gen ∈ selected, generators.col gen ⬝ᵥ
          ((reg • (grid * gridᵀ + reg • (1 : Matrix Axis Axis ℝ))⁻¹) *ᵥ generators.col gen) := by
  have hpos : 0 < limit := lt_of_lt_of_le zero_lt_one hlimit
  have hregpos : 0 < reg := hreg.symm ▸ div_pos hpos hbudget
  have hmass := retained_mass_of_large_r initial rounded generators weight hregpos hlimit
    hweight hceil hlarge hright hres
  exact large_r_selection rounded grid generators weight hreg hpos hthreshold hbudget
    hweight htrace le_rfl (by linarith only [hmass]) hnear

end CubeRadius.Frame
end
