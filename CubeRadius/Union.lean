module

public import CubeRadius.Scales
public import CubeRadius.MatrixBasics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ENNReal

namespace CubeRadius.Union

open Scales

variable {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def indices (n : ℕ) : Finset ℕ := Finset.Icc (lowerK n) (lowerK n + n + 1)

def tail (n r : ℕ) : ℝ := 8 * (n : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ (2 * r ^ 2)

theorem tail_nonneg (n r : ℕ) : 0 ≤ tail n r := by unfold tail; positivity

theorem record_union_bound (hr : Regime n) (μ : Measure Ω) {ι : ℕ → Type*}
    (records : ∀ r, Finset (ι r)) (bad : ∀ r, ι r → Set Ω)
    (hcard : ∀ r ∈ indices n, (records r).card ≤ recordBound n r)
    (hfixed : ∀ r ∈ indices n, ∀ recd ∈ records r,
      μ (bad r recd) ≤ ENNReal.ofReal (tail n r)) :
    μ (⋃ r ∈ indices n, ⋃ recd ∈ records r, bad r recd) ≤ ENNReal.ofReal (exp (-(n : ℝ))) := by
  apply le_trans (measure_biUnion_finset_le _ _)
  apply le_trans _ (ENNReal.ofReal_le_ofReal (total_record_cost hr))
  change _ ≤ ENNReal.ofReal (∑ r ∈ indices n, (recordBound n r : ℝ) * tail n r)
  rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) (tail_nonneg n r))]
  refine Finset.sum_le_sum (fun r hr' => ?_)
  apply le_trans (measure_biUnion_finset_le _ _)
  apply le_trans (Finset.sum_le_sum (hfixed r hr'))
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast hcard r hr') _

theorem fintype_union_bound (hr : Regime n) (μ : Measure Ω) {ι : ℕ → Type*}
    [∀ r, Fintype (ι r)] (bad : ∀ r, ι r → Set Ω)
    (hcard : ∀ r ∈ indices n, Fintype.card (ι r) ≤ recordBound n r)
    (hfixed : ∀ r ∈ indices n, ∀ recd, μ (bad r recd) ≤ ENNReal.ofReal (tail n r)) :
    μ (⋃ r ∈ indices n, ⋃ recd, bad r recd) ≤ ENNReal.ofReal (exp (-(n : ℝ))) := by
  simpa using record_union_bound hr μ (fun r => (Finset.univ : Finset (ι r))) bad
    (by simpa using hcard) (fun r hr' recd _ => hfixed r hr' recd)

theorem combine_failures (μ : Measure Ω) (first second : Set Ω) {C b : ℝ}
    (hC : 0 ≤ C)
    (hfirst : μ first ≤ ENNReal.ofReal (C * exp (-(b * (n : ℝ)))))
    (hsecond : μ second ≤ ENNReal.ofReal (exp (-(n : ℝ)))) :
    ∃ good : Set Ω, MeasurableSet good ∧
      μ goodᶜ ≤ ENNReal.ofReal ((C + 1) * exp (-(min b 1 * (n : ℝ)))) ∧
      ∀ sample ∈ good, sample ∉ first ∧ sample ∉ second := by
  refine ⟨(toMeasurable μ (first ∪ second))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    apply le_trans (measure_union_le _ _)
    apply le_trans (add_le_add hfirst hsecond)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul, one_mul]
    apply ENNReal.ofReal_le_ofReal
    have hmin : min b 1 * (n : ℝ) ≤ n := by
      simpa using mul_le_mul_of_nonneg_right (min_le_right b 1) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    gcongr
    exact min_le_left _ _
  · intro sample hsample
    have hnot : sample ∉ first ∪ second :=
      fun hmem => hsample (subset_toMeasurable μ _ hmem)
    exact ⟨fun hmem => hnot (Or.inl hmem), fun hmem => hnot (Or.inr hmem)⟩

abbrev Coeff (n : ℕ) := Matrix (Fin (2 * n)) (Fin n) ℝ
abbrev Location (n : ℕ) := Fin (2 * n) × Fin n
abbrev Digit (n : ℕ) := Fin (2 * n ^ 5 + 1)
abbrev Symbol (n : ℕ) := Option (Location n × Digit n)
abbrev Code (n r : ℕ) := (Fin (2 * n) → Bool) × (Fin (listLength n r) → Symbol n)
abbrev Record (n : ℕ) := Coeff n × Finset (Fin (2 * n))

theorem symbol_card (hn : 2 ≤ n) : Fintype.card (Symbol n) ≤ n ^ 10 := by
  simp only [Symbol, Location, Digit, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  convert alphabet_bound hn using 1
  ring

theorem code_card (hn : 2 ≤ n) (r : ℕ) : Fintype.card (Code n r) ≤ recordBound n r := by
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, recordBound]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (symbol_card hn) _)

def value (digit : Digit n) : ℝ := ((digit.val : ℝ) - (n : ℝ) ^ 5) / (n : ℝ) ^ 4

def contribution (loc : Location n) : Symbol n → ℝ
  | none => 0
  | some (pos, digit) => if pos = loc then value digit else 0

def decode (code : Code n r) : Record n :=
  (Matrix.of fun row col => ∑ slot, contribution (row, col) (code.2 slot),
   Finset.univ.filter fun idx => code.1 idx = true)

def records (n r : ℕ) : Finset (Record n) := by
  classical
  exact (Finset.univ.image (decode (n := n) (r := r))).filter fun recd =>
    fsq recd.1 ≤ t n ∧ recd.2.card ≤ r

theorem records_card (hn : 2 ≤ n) (r : ℕ) : (records n r).card ≤ recordBound n r := by
  classical
  exact (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans ((Finset.card_univ).le.trans (code_card hn r)))

theorem digit_approx (hn : 2 ≤ n) (x : ℝ) (hx : |x| ≤ n) :
    ∃ digit : Digit n, |value digit| ≤ |x| ∧ |value digit - x| ≤ 1 / (n : ℝ) ^ 4 := by
  have hdim := dim_pos hn
  have hp : 0 < (n : ℝ) ^ 4 := by positivity
  let mag := ⌊|x| * (n : ℝ) ^ 4⌋₊
  have hle : (mag : ℝ) ≤ |x| * (n : ℝ) ^ 4 := Nat.floor_le (by positivity)
  have hlt : |x| * (n : ℝ) ^ 4 < mag + 1 := Nat.lt_floor_add_one _
  have hmag : mag ≤ n ^ 5 := by
    have hcap : (mag : ℝ) ≤ (n : ℝ) ^ 5 := by
      rw [show (n : ℝ) ^ 5 = n * (n : ℝ) ^ 4 by ring]
      exact hle.trans (mul_le_mul_of_nonneg_right hx hp.le)
    exact_mod_cast hcap
  have hnonneg : 0 ≤ (mag : ℝ) / (n : ℝ) ^ 4 := by positivity
  have hlow : (mag : ℝ) / (n : ℝ) ^ 4 ≤ |x| := (div_le_iff₀ hp).2 hle
  have hdiff : |x| - (mag : ℝ) / (n : ℝ) ^ 4 ≤ 1 / (n : ℝ) ^ 4 := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith only [hlt]
  by_cases hx' : 0 ≤ x
  · let digit : Digit n := ⟨mag + n ^ 5, by omega⟩
    have hval : value digit = (mag : ℝ) / (n : ℝ) ^ 4 := by simp [value, digit]
    refine ⟨digit, ?_⟩
    rw [hval, abs_of_nonneg hnonneg]
    rw [abs_of_nonneg hx'] at hlow hdiff ⊢
    exact ⟨hlow, by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlow)]; exact hdiff⟩
  · let digit : Digit n := ⟨n ^ 5 - mag, by omega⟩
    have hval : value digit = -((mag : ℝ) / (n : ℝ) ^ 4) := by
      simp only [value, digit, Nat.cast_sub hmag, Nat.cast_pow]; ring
    refine ⟨digit, ?_⟩
    rw [hval, abs_neg, abs_of_nonneg hnonneg]
    rw [abs_of_neg (lt_of_not_ge hx')] at hlow hdiff ⊢
    refine ⟨hlow, ?_⟩
    rw [abs_of_nonneg (by linarith only [hlow])]
    linarith only [hdiff]

def support (coeff : Coeff n) : Finset (Location n) := by
  classical
  exact Finset.univ.filter fun loc => coeff loc.1 loc.2 ≠ 0

theorem mem_support (coeff : Coeff n) (loc : Location n) :
    loc ∈ support coeff ↔ coeff loc.1 loc.2 ≠ 0 := by
  classical
  simp [support]

def grid (digits : Location n → Digit n) : Coeff n :=
  Matrix.of fun row col => value (digits (row, col))

theorem encode_sparse (digits : Location n → Digit n) (chosen : Finset (Fin (2 * n)))
    (size : (support (grid digits)).card ≤ listLength n r) :
    ∃ code : Code n r, decode code = (grid digits, chosen) := by
  classical
  let entries := support (grid digits)
  let slot : entries → Fin (listLength n r) := fun pos => Fin.castLE size (entries.equivFin pos)
  have hinj : Function.Injective slot :=
    (Fin.castLE_injective size).comp entries.equivFin.injective
  let sym : entries → Symbol n := fun pos => some (pos.val, digits pos.val)
  let padded : Fin (listLength n r) → Symbol n := Function.extend slot sym (fun _ => none)
  refine ⟨(fun idx => decide (idx ∈ chosen), padded), ?_⟩
  apply Prod.ext
  · ext row col
    let loc : Location n := (row, col)
    change (∑ idx, contribution loc (padded idx)) = value (digits loc)
    have hsum : (∑ pos : entries, if pos.val = loc then value (digits pos.val) else 0) =
        ∑ idx, contribution loc (padded idx) := by
      apply Fintype.sum_of_injective slot hinj
      · intro idx hidx
        rw [show padded idx = none from Function.extend_apply' sym (fun _ => none) idx hidx]
        rfl
      · intro pos
        rw [show padded (slot pos) = sym pos from hinj.extend_apply sym (fun _ => none) pos]
        rfl
    rw [← hsum]
    have hattach := Finset.sum_attach entries
      (fun pos => if pos = loc then value (digits pos) else 0)
    rw [Finset.sum_ite_eq'] at hattach
    change (∑ pos ∈ entries.attach, if pos.val = loc then value (digits pos.val) else 0) = _
    rw [hattach]
    split
    · rfl
    · next hnot =>
      exact (not_not.mp (mt (mem_support _ _).mpr hnot)).symm
  · ext idx
    simp [decode]

theorem grid_mem_records (digits : Location n → Digit n) (chosen : Finset (Fin (2 * n)))
    (size : (support (grid digits)).card ≤ listLength n r)
    (hmass : fsq (grid digits) ≤ t n) (hchosen : chosen.card ≤ r) :
    (grid digits, chosen) ∈ records n r := by
  classical
  obtain ⟨code, hcode⟩ := encode_sparse digits chosen size
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨code, Finset.mem_univ _, hcode⟩,
    hmass, hchosen⟩

theorem grid_rounding (hn : 2 ≤ n) (ht : t n ≤ n)
    (coeff : Coeff n) (hmass : fsq coeff ≤ t n) :
    ∃ digits : Location n → Digit n,
      support (grid digits) ⊆ support coeff ∧ fsq (grid digits) ≤ fsq coeff ∧
      fsq (grid digits - coeff) ≤ 2 / (n : ℝ) ^ 6 := by
  have hdim := dim_pos hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hentry : ∀ loc : Location n, |coeff loc.1 loc.2| ≤ n := by
    intro loc
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hdim.le
    rw [sq_abs]
    calc
      _ ≤ ∑ col, coeff loc.1 col ^ 2 :=
        Finset.single_le_sum (fun col _ => sq_nonneg _) (Finset.mem_univ loc.2)
      _ ≤ fsq coeff := Finset.single_le_sum
        (fun row _ => Finset.sum_nonneg fun col _ => sq_nonneg _) (Finset.mem_univ loc.1)
      _ ≤ _ := hmass.trans (ht.trans (le_self_pow₀ hn1 (by decide)))
  choose digits hval herr using fun loc : Location n =>
    digit_approx hn (coeff loc.1 loc.2) (hentry loc)
  refine ⟨digits, ?_, ?_, ?_⟩
  · intro loc hloc
    rw [mem_support] at hloc ⊢
    intro hz
    have hsmall := hval loc
    rw [hz, abs_zero] at hsmall
    exact hloc (abs_nonpos_iff.mp hsmall)
  · refine Finset.sum_le_sum (fun row _ => Finset.sum_le_sum (fun col _ => ?_))
    exact sq_le_sq.mpr (hval (row, col))
  · calc
      _ ≤ ∑ _row : Fin (2 * n), ∑ _col : Fin n, (1 / (n : ℝ) ^ 4) ^ 2 := by
        refine Finset.sum_le_sum (fun row _ => Finset.sum_le_sum (fun col _ => ?_))
        exact sq_le_sq.mpr ((herr (row, col)).trans (le_abs_self _))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

def recordIndex (n : ℕ) (d : ℝ) : ℕ := ⌈(lowerK n : ℝ) + d⌉₊

theorem recordIndex_mem {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ n) :
    recordIndex n d ∈ indices n := by
  have hlow : (lowerK n : ℝ) + d ≤ recordIndex n d := Nat.le_ceil _
  have hhigh : (recordIndex n d : ℝ) < (lowerK n : ℝ) + d + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [indices, Finset.mem_Icc]
  constructor
  · exact_mod_cast (show (lowerK n : ℝ) ≤ recordIndex n d by linarith)
  · exact_mod_cast (show (recordIndex n d : ℝ) ≤ (lowerK n : ℝ) + n + 1 by linarith)

theorem support_budget {d : ℝ} {coeff : Coeff n}
    (hsize : ((support coeff).card : ℝ) ≤
      12 * (n : ℝ) + 6200 * B₀ * t n ^ 2 * d / lowerK n) :
    (support coeff).card ≤ listLength n (recordIndex n d) := by
  have hlow : (lowerK n : ℝ) + d ≤ recordIndex n d := Nat.le_ceil _
  have hle : d ≤ recordIndex n d :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hlow
  have hb : 0 < B₀ := by norm_num [B₀]
  rw [← Nat.cast_le (α := ℝ)]
  apply hsize.trans
  apply le_trans _ (Nat.le_ceil (12 * (n : ℝ) +
    6200 * B₀ * t n ^ 2 * recordIndex n d / lowerK n))
  gcongr

theorem records_valid {recd : Record n} (hrec : recd ∈ records n r) :
    fsq recd.1 ≤ t n ∧ recd.2.card ≤ r := by
  classical
  exact (Finset.mem_filter.mp hrec).2

theorem grid_cover (hn : 2 ≤ n) (ht : t n ≤ n) (coeff : Coeff n)
    (hmass : fsq coeff ≤ t n) (hsize : (support coeff).card ≤ listLength n r) :
    ∃ rounded : Coeff n, fsq rounded ≤ fsq coeff ∧ fsq (rounded - coeff) ≤ 2 / (n : ℝ) ^ 6 ∧
      ∀ chosen : Finset (Fin (2 * n)), chosen.card ≤ r → (rounded, chosen) ∈ records n r := by
  obtain ⟨digits, hsupp, hnorm, herr⟩ := grid_rounding hn ht coeff hmass
  exact ⟨grid digits, hnorm, herr, fun chosen hchosen =>
    grid_mem_records digits chosen ((Finset.card_le_card hsupp).trans hsize) (hnorm.trans hmass)
      hchosen⟩

def failure (n : ℕ) (bad : ℕ → Coeff n → Finset (Fin (2 * n)) → Set Ω) : Set Ω :=
  ⋃ r ∈ indices n, ⋃ recd ∈ records n r, bad r recd.1 recd.2

theorem grid_union_bound (hr : Regime n) (μ : Measure Ω)
    (bad : ℕ → Coeff n → Finset (Fin (2 * n)) → Set Ω)
    (hfixed : ∀ r ∈ indices n, ∀ coeff : Coeff n, fsq coeff ≤ t n →
      ∀ chosen : Finset (Fin (2 * n)), chosen.card ≤ r →
      μ (bad r coeff chosen) ≤ ENNReal.ofReal (tail n r)) :
    μ (failure n bad) ≤ ENNReal.ofReal (exp (-(n : ℝ))) :=
  record_union_bound hr μ (records n) (fun r recd => bad r recd.1 recd.2)
    (fun r _ => records_card hr.dim r)
    (fun r hr' recd hrec => hfixed r hr' recd.1 (records_valid hrec).1
      recd.2 (records_valid hrec).2)

omit [MeasurableSpace Ω] in
theorem outside_failure {bad : ℕ → Coeff n → Finset (Fin (2 * n)) → Set Ω}
    {sample : Ω} (hsample : sample ∉ failure n bad) (hr : r ∈ indices n)
    {coeff : Coeff n} {chosen : Finset (Fin (2 * n))} (hrec : (coeff, chosen) ∈ records n r) :
    sample ∉ bad r coeff chosen := by
  intro hbad
  apply hsample
  exact Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion₂.mpr ⟨(coeff, chosen), hrec, hbad⟩⟩

def testFailure (trace : Coeff n → Sample n → ℝ)
    (energy : Coeff n → Finset (Fin (2 * n)) → Sample n → ℝ)
    (r : ℕ) (coeff : Coeff n) (chosen : Finset (Fin (2 * n))) : Set (Sample n) :=
  {sample | trace coeff sample ≤ 16 * r ∧ 600 * (r : ℝ) ^ 2 < energy coeff chosen sample}

theorem gaussian_grid_good (hr : Regime n) (ht : t n ≤ n)
    (trace : Coeff n → Sample n → ℝ) (energy : Coeff n → Finset (Fin (2 * n)) → Sample n → ℝ)
    (hfixed : ∀ r ∈ indices n, ∀ coeff : Coeff n, fsq coeff ≤ t n →
      ∀ chosen : Finset (Fin (2 * n)), chosen.card ≤ r →
      gaussianLaw n (testFailure trace energy r coeff chosen) ≤ ENNReal.ofReal (tail n r))
    (exception : Set (Sample n)) {C b : ℝ} (hC : 0 ≤ C)
    (hexception : gaussianLaw n exception ≤ ENNReal.ofReal (C * exp (-(b * (n : ℝ))))) :
    ∃ good : Set (Sample n), MeasurableSet good ∧
      gaussianLaw n goodᶜ ≤ ENNReal.ofReal ((C + 1) * exp (-(min b 1 * (n : ℝ)))) ∧
      ∀ sample ∈ good, sample ∉ exception ∧
        ∀ d : ℝ, 0 ≤ d → d ≤ n → ∀ coeff : Coeff n, fsq coeff ≤ t n →
          ((support coeff).card : ℝ) ≤ 12 * (n : ℝ) + 6200 * B₀ * t n ^ 2 * d / lowerK n →
          ∃ rounded : Coeff n, fsq rounded ≤ fsq coeff ∧
            fsq (rounded - coeff) ≤ 2 / (n : ℝ) ^ 6 ∧
            ∀ chosen : Finset (Fin (2 * n)), chosen.card ≤ recordIndex n d →
              trace rounded sample ≤ 16 * recordIndex n d →
              energy rounded chosen sample ≤ 600 * (recordIndex n d : ℝ) ^ 2 := by
  have hbound := grid_union_bound hr (gaussianLaw n) (testFailure trace energy) hfixed
  obtain ⟨good, hmeas, hprob, hgood⟩ :=
    combine_failures (gaussianLaw n) exception _ hC hexception hbound
  refine ⟨good, hmeas, hprob, fun sample hsample => ⟨(hgood sample hsample).1, ?_⟩⟩
  intro d hd hd' coeff hmass hsize
  obtain ⟨rounded, hnorm, herr, hrecords⟩ :=
    grid_cover hr.dim ht coeff hmass (support_budget hsize)
  refine ⟨rounded, hnorm, herr, ?_⟩
  intro chosen hchosen htrace
  have hnot := outside_failure (hgood sample hsample).2 (recordIndex_mem hd hd')
    (hrecords chosen hchosen)
  exact le_of_not_gt (fun hgt => hnot ⟨htrace, hgt⟩)

open Matrix Filter

def DesignBound (sample : Matrix (Fin n) (Fin (2 * n)) ℝ) (C : ℝ) : Prop :=
  ∀ vec : Fin (2 * n) → ℝ, ∑ row, (sample *ᵥ vec) row ^ 2 ≤
    C * n * ∑ idx, vec idx ^ 2

theorem DesignBound.fsq_mul {sample : Matrix (Fin n) (Fin (2 * n)) ℝ} {C : ℝ}
    (hsample : DesignBound sample C) (coeff : Coeff n) :
    fsq (sample * coeff) ≤ C * n * fsq coeff := by
  rw [fsq, fsq, Finset.sum_comm, Finset.sum_comm (f := fun idx col => coeff idx col ^ 2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun col _ => hsample (fun idx => coeff idx col)

theorem DesignBound.grid_error (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    {sample : Matrix (Fin n) (Fin (2 * n)) ℝ} (hsample : DesignBound sample C)
    {coeff rounded : Coeff n} (herr : fsq (rounded - coeff) ≤ 2 / (n : ℝ) ^ 6) :
    fsq (sample * rounded - sample * coeff) ≤ 2 * C / (n : ℝ) ^ 5 := by
  have hdim := dim_pos hn
  rw [← Matrix.mul_sub]
  apply (hsample.fsq_mul _).trans
  apply (mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ C * n)).trans
  exact le_of_eq (by field_simp)

theorem grid_residual (trial orig current : Matrix (Fin n) (Fin n) ℝ)
    (htrial : fsq trial ≤ 6 * t n) (hres : fsq (1 - trial * orig) ≤ 4 * r)
    (hdelta : √(6 * t n) * √(fsq (current - orig)) ≤ 1) (hr : 1 ≤ r) :
    fsq (1 - trial * current) ≤ 9 * r := by
  have hpos := (fsq_nonneg trial).trans htrial
  have hprod : fsq (trial * (current - orig)) ≤ 1 := by
    apply (fsq_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right htrial (fsq_nonneg _)).trans
    have hs := pow_le_pow_left₀ (by positivity) hdelta 2
    rwa [mul_pow, sq_sqrt hpos, sq_sqrt (fsq_nonneg _), one_pow] at hs
  have hdiff : 1 - trial * orig - (1 - trial * current) = trial * (current - orig) := by
    rw [Matrix.mul_sub, sub_sub_sub_cancel_left]
  have hle := fsq_le_of_sub (1 - trial * current) (1 - trial * orig)
  rw [hdiff] at hle
  linarith only [hle, hprod, hres, show (1 : ℝ) ≤ r by exact_mod_cast hr]

theorem eventual_grid_trace {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ sample : Matrix (Fin n) (Fin (2 * n)) ℝ, DesignBound sample C →
      ∀ r ∈ indices n, ∀ coeff rounded : Coeff n, fsq (rounded - coeff) ≤ 2 / (n : ℝ) ^ 6 →
      ∀ trial : Matrix (Fin n) (Fin n) ℝ, fsq trial ≤ 6 * t n →
      fsq (1 - trial * (sample * coeff)) ≤ 4 * r →
      2 * fsq (sample * rounded - sample * coeff) ≤ lam n ∧
        (lam n • ((sample * rounded) * (sample * rounded)ᵀ +
          lam n • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).trace ≤ 15 * r := by
  filter_upwards [eventually_ge_atTop 2, eventual_lower_parameters, eventual_grid_error (2 * C)]
    with n hn hparams herror sample hsample r hr coeff rounded herr trial htrial hres
  have hkr : lowerK n ≤ r := (Finset.mem_Icc.mp hr).1
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 16) (hparams.2.1.trans hkr)
  have hd := hsample.grid_error hn hC herr
  have he := herror (√(fsq (sample * rounded - sample * coeff)))
    (by rw [sq_sqrt (fsq_nonneg _)]; exact hd)
  rw [sq_sqrt (fsq_nonneg _)] at he
  refine ⟨he.1, ridge_trace_le_fifteen _ (lam_pos hn)
    (grid_residual _ _ _ htrial hres he.2 hr1) htrial ?_⟩
  rw [lam_mul_t hn]
  exact_mod_cast hkr
