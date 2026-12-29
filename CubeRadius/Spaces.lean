module
public import CubeRadius.Main

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace CubeRadius.Spaces

def distortion {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {dim : ℕ} (iso : Space ≃L[ℝ] (Fin dim → ℝ)) : ℝ :=
  ‖iso.toContinuousLinearMap‖ * ‖iso.symm.toContinuousLinearMap‖

def bmDistance (Space : Type*) [NormedAddCommGroup Space] [NormedSpace ℝ Space] (dim : ℕ) : ℝ :=
  sInf (range (distortion (Space := Space) (dim := dim)))

def distances (dim : ℕ) : Set ℝ :=
  {value | ∃ (Space : Type) (_ : NormedAddCommGroup Space) (_ : NormedSpace ℝ Space),
    Module.finrank ℝ Space = dim ∧ value = bmDistance Space dim}

def radius (dim : ℕ) : ℝ := sSup (distances dim)

def rate (dim : ℕ) : ℝ :=
  (dim : ℝ) ^ (2 / 3 : ℝ) / (Real.log (dim : ℝ)) ^ (1 / 6 : ℝ)

def polar {dim : ℕ} (sample : Fin dim × Fin (2 * dim) → ℝ) : Set (Fin dim → ℝ) :=
  let column := fun col row => sample (row, col)
  {point | ∀ vertex ∈ convexHull ℝ (range column ∪ range (fun col => -column col)),
    vertex ⬝ᵥ point ≤ 1}

variable {dim : ℕ}

section Transport

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (coord : (Fin dim → ℝ) ≃ₗ[ℝ] Space)

theorem transported_norm : CubeRadius.Admissible (fun point => ‖coord point‖) := by
  refine ⟨continuous_norm.comp coord.toLinearMap.continuous_of_finiteDimensional,
    fun _ => norm_nonneg _, fun point => ?_, fun scalar point => ?_, fun left right => ?_⟩
  · simp
  · simp only [map_smul, norm_smul, Real.norm_eq_abs]
  · simp only [map_add]
    exact norm_add_le _ _

theorem fits_iff [FiniteDimensional ℝ Space] [Nontrivial Space] (bound : ℝ) :
    CubeRadius.Fits (fun point => ‖coord point‖) bound ↔
      ∃ iso : Space ≃L[ℝ] (Fin dim → ℝ), distortion iso ≤ bound := by
  constructor
  · rintro ⟨hone, basis, hb⟩
    let iso := (coord.symm.trans basis).toContinuousLinearEquiv
    have forward : ‖iso.toContinuousLinearMap‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro point
      change ‖basis (coord.symm point)‖ ≤ 1 * ‖point‖
      simpa using (hb (coord.symm point)).1
    have backward : ‖iso.symm.toContinuousLinearMap‖ ≤ bound := by
      apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hone)
      intro point
      change ‖coord (basis.symm point)‖ ≤ bound * ‖point‖
      simpa using (hb (basis.symm point)).2
    exact ⟨iso, (mul_le_mul forward backward (norm_nonneg _) zero_le_one).trans
      (one_mul bound).le⟩
  · rintro ⟨iso, hbound⟩
    let forward := ‖iso.toContinuousLinearMap‖
    have hpos : 0 < forward := iso.norm_pos
    let rescale : (Fin dim → ℝ) ≃ₗ[ℝ] (Fin dim → ℝ) :=
      LinearEquiv.smulOfUnit (Units.mk0 forward⁻¹ (inv_ne_zero hpos.ne'))
    refine ⟨iso.one_le_norm_mul_norm_symm.trans hbound,
      (coord.trans iso.toLinearEquiv).trans rescale, fun point => ?_⟩
    change ‖forward⁻¹ • iso (coord point)‖ ≤ ‖coord point‖ ∧
      ‖coord point‖ ≤ bound * ‖forward⁻¹ • iso (coord point)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    refine ⟨(inv_mul_le_iff₀ hpos).mpr (iso.toContinuousLinearMap.le_opNorm _), ?_⟩
    calc
      ‖coord point‖ = ‖iso.symm (iso (coord point))‖ := by rw [iso.symm_apply_apply]
      _ ≤ ‖iso.symm.toContinuousLinearMap‖ * ‖iso (coord point)‖ :=
        iso.symm.toContinuousLinearMap.le_opNorm _
      _ = distortion iso * (forward⁻¹ * ‖iso (coord point)‖) := by
        change _ = (forward * _) * _
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by positivity)

theorem distance_eq (hdim : 2 ≤ dim) :
    bmDistance Space dim = CubeRadius.distance (fun point => ‖coord point‖) := by
  have rank : Module.finrank ℝ Space = dim := by
    rw [← coord.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have positive : 0 < Module.finrank ℝ Space := by omega
  let := FiniteDimensional.of_finrank_pos positive
  let : Nontrivial Space := Module.finrank_pos_iff.mp positive
  let base := coord.symm.toContinuousLinearEquiv
  have feasible := (fits_iff coord (distortion base)).mpr ⟨base, le_rfl⟩
  apply le_antisymm
  · refine le_csInf ⟨_, feasible⟩ ?_
    intro bound hb
    obtain ⟨iso, hle⟩ := (fits_iff coord bound).mp hb
    have lower : BddBelow (range (distortion (Space := Space) (dim := dim))) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨other, rfl⟩
      exact other.one_le_norm_mul_norm_symm
    exact (csInf_le lower (mem_range_self iso)).trans hle
  · refine le_csInf ⟨_, mem_range_self base⟩ ?_
    rintro _ ⟨iso, rfl⟩
    exact ((fits_iff coord _).mpr ⟨iso, le_rfl⟩).distance_le

end Transport

theorem realize {gauge : (Fin dim → ℝ) → ℝ} (valid : CubeRadius.Admissible gauge) :
    ∃ (Space : Type) (_ : NormedAddCommGroup Space) (_ : NormedSpace ℝ Space)
      (coord : (Fin dim → ℝ) ≃ₗ[ℝ] Space), ∀ point, ‖coord point‖ = gauge point := by
  obtain ⟨_, nonneg, definite, hom, triangle⟩ := valid
  let : Norm (Fin dim → ℝ) := ⟨gauge⟩
  let core : NormedSpace.Core ℝ (Fin dim → ℝ) :=
    { norm_nonneg := nonneg
      norm_eq_zero_iff := definite
      norm_triangle := triangle
      norm_smul := fun scalar point => by
        rw [Real.norm_eq_abs]
        exact hom scalar point }
  let group := NormedAddCommGroup.ofCore core
  let space := @NormedSpace.ofCore ℝ (Fin dim → ℝ) _ group.toSeminormedAddCommGroup _ core
  exact ⟨(Fin dim → ℝ), group, space, LinearEquiv.refl ℝ _, fun _ => rfl⟩

theorem distances_eq (hdim : 2 ≤ dim) :
    distances dim = {value | ∃ gauge : CubeRadius.Vec dim → ℝ,
      CubeRadius.Admissible gauge ∧ value = CubeRadius.distance gauge} := by
  ext value
  constructor
  · rintro ⟨Space, group, space, rank, rfl⟩
    let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank ℝ Space by omega)
    let coord := LinearEquiv.ofFinrankEq (Fin dim → ℝ) Space
      (by rw [Module.finrank_pi, Fintype.card_fin, rank])
    exact ⟨_, transported_norm coord, distance_eq coord hdim⟩
  · rintro ⟨gauge, valid, rfl⟩
    obtain ⟨Space, group, space, coord, heq⟩ := realize valid
    refine ⟨Space, group, space, ?_, ?_⟩
    · rw [← coord.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    · rw [distance_eq coord hdim, funext heq]

theorem radius_eq (hdim : 2 ≤ dim) : radius dim = CubeRadius.radius dim := by
  rw [radius, distances_eq hdim]
  rfl

theorem operator_bounds :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ dim : ℕ, 2 ≤ dim →
      (∀ (Space : Type*) [NormedAddCommGroup Space] [NormedSpace ℝ Space],
        Module.finrank ℝ Space = dim →
        ∃ iso : Space ≃L[ℝ] (Fin dim → ℝ), distortion iso ≤ upper * rate dim) ∧
      (∃ (Space : Type) (_ : NormedAddCommGroup Space) (_ : NormedSpace ℝ Space),
        Module.finrank ℝ Space = dim ∧ Nonempty (Space ≃L[ℝ] (Fin dim → ℝ)) ∧
        ∀ iso : Space ≃L[ℝ] (Fin dim → ℝ), lower * rate dim ≤ distortion iso) := by
  obtain ⟨upper, hupper, hup⟩ := CubeRadius.universalUpper
  obtain ⟨lower, hlower, hlo⟩ := CubeRadius.witnessLower
  refine ⟨lower, upper, hlower, hupper, fun dim hdim => ⟨?_, ?_⟩⟩
  · intro Space group space rank
    have positive : 0 < Module.finrank ℝ Space := by omega
    let := FiniteDimensional.of_finrank_pos positive
    let : Nontrivial Space := Module.finrank_pos_iff.mp positive
    let coord := LinearEquiv.ofFinrankEq (Fin dim → ℝ) Space
      (by rw [Module.finrank_pi, Fintype.card_fin, rank])
    exact (fits_iff coord _).mp (hup dim hdim _ (transported_norm coord))
  · obtain ⟨gauge, valid, hmin⟩ := hlo dim hdim
    obtain ⟨Space, group, space, coord, heq⟩ := realize valid
    have rank : Module.finrank ℝ Space = dim := by
      rw [← coord.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have positive : 0 < Module.finrank ℝ Space := by omega
    let := FiniteDimensional.of_finrank_pos positive
    let : Nontrivial Space := Module.finrank_pos_iff.mp positive
    refine ⟨Space, group, space, rank, ⟨coord.symm.toContinuousLinearEquiv⟩, fun iso => ?_⟩
    have feasible := (fits_iff coord (distortion iso)).mpr ⟨iso, le_rfl⟩
    rw [funext heq] at feasible
    exact hmin _ feasible

theorem cube_ball (point : Fin dim → ℝ) :
    ‖point‖ ≤ 1 ↔ ∀ axis, |point axis| ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]

theorem polar_eq (sample : Fin dim × Fin (2 * dim) → ℝ) (point : Fin dim → ℝ) :
    point ∈ polar sample ↔ CubeRadius.polarGauge sample point ≤ 1 := by
  let column := fun col row => sample (row, col)
  let signed := range column ∪ range (fun col => -column col)
  rw [CubeRadius.polarGauge, cube_ball]
  change (∀ vertex ∈ convexHull ℝ signed, vertex ⬝ᵥ point ≤ 1) ↔
    ∀ col, |column col ⬝ᵥ point| ≤ 1
  constructor
  · intro hmem col
    have upper := hmem (column col) (subset_convexHull ℝ signed (.inl (mem_range_self col)))
    have lower := hmem (-column col) (subset_convexHull ℝ signed (.inr (mem_range_self col)))
    rw [neg_dotProduct] at lower
    exact abs_le.mpr ⟨by linarith, upper⟩
  · intro hcols
    have linear : IsLinearMap ℝ (fun vertex => vertex ⬝ᵥ point) :=
      ⟨fun left right => add_dotProduct left right point,
        fun scalar vertex => smul_dotProduct scalar vertex point⟩
    apply convexHull_min _ (convex_halfSpace_le linear 1)
    rintro _ (⟨col, rfl⟩ | ⟨col, rfl⟩)
    · exact (abs_le.mp (hcols col)).2
    · change -column col ⬝ᵥ point ≤ 1
      rw [neg_dotProduct]
      linarith [(abs_le.mp (hcols col)).1]

def RadiusAndGaussian : Prop :=
  ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ dim : ℕ, 2 ≤ dim →
    lower * rate dim ≤ radius dim ∧ radius dim ≤ upper * rate dim ∧
    ∃ good : Set (Fin dim × Fin (2 * dim) → ℝ), MeasurableSet good ∧
      1 - upper * Real.exp (-(lower * dim)) ≤
        (Measure.pi (fun _ : Fin dim × Fin (2 * dim) => gaussianReal 0 1)).real good ∧
      ∀ sample ∈ good, ∃ (Space : Type) (_ : NormedAddCommGroup Space)
        (_ : NormedSpace ℝ Space) (coord : (Fin dim → ℝ) ≃ₗ[ℝ] Space),
        Module.finrank ℝ Space = dim ∧
        (∀ point, ‖coord point‖ ≤ 1 ↔ point ∈ polar sample) ∧
        lower * rate dim ≤ bmDistance Space dim

theorem radius_and_gaussian : RadiusAndGaussian := by
  obtain ⟨hupper, _, hradius, hgauss⟩ := CubeRadius.main
  obtain ⟨coefficient, _, hfits⟩ := hupper
  obtain ⟨left, right, hleft, hright, hr⟩ := hradius
  obtain ⟨factor, decay, prefactor, hf, hd, hp, hg⟩ := hgauss
  let lower := min left (min factor decay)
  let upper := max right prefactor
  refine ⟨lower, upper, lt_min hleft (lt_min hf hd), lt_max_of_lt_left hright, ?_⟩
  intro dim hdim
  have hrate : 0 ≤ rate dim := (CubeRadius.scale_pos hdim).le
  obtain ⟨good, hm, hprob, hall⟩ := hg dim hdim
  rw [radius_eq hdim]
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hrate).trans (hr dim hdim).1,
    (hr dim hdim).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrate),
    good, hm, ?_, ?_⟩
  · have hfail : (CubeRadius.gaussianLaw dim).real goodᶜ ≤
        prefactor * Real.exp (-(decay * dim)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    rw [measureReal_compl hm] at hfail
    have hunit : (CubeRadius.gaussianLaw dim).real univ = 1 := by simp [Measure.real]
    rw [hunit] at hfail
    have hdecay : lower ≤ decay := (min_le_right _ _).trans (min_le_right _ _)
    have hcompare : prefactor * Real.exp (-(decay * dim)) ≤
        upper * Real.exp (-(lower * dim)) :=
      mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hdecay (Nat.cast_nonneg _))))
        (Real.exp_pos _).le (hp.le.trans (le_max_right _ _))
    change 1 - upper * Real.exp (-(lower * dim)) ≤ (CubeRadius.gaussianLaw dim).real good
    linarith
  · intro sample hsample
    obtain ⟨valid, hmin⟩ := hall sample hsample
    obtain ⟨Space, group, space, coord, heq⟩ := realize valid
    refine ⟨Space, group, space, coord, ?_, ?_, ?_⟩
    · rw [← coord.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    · intro point
      rw [heq, polar_eq]
    · rw [distance_eq coord hdim, funext heq]
      have hfactor : lower ≤ factor := (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hfactor hrate).trans
        ((hfits dim hdim _ valid).le_distance hmin)

end CubeRadius.Spaces
