module

public import CubeRadius.Rounding
public import CubeRadius.Frame
public import CubeRadius.Union
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace CubeRadius.Rounding

open Finset Matrix

def tolerance : ℝ := 1 / 1024
def surcharge : ℝ := 1 / 1023

theorem tolerance_pos : 0 < tolerance := by norm_num [tolerance]
theorem surcharge_pos : 0 < surcharge := by norm_num [surcharge]

theorem surcharge_eq : (1 + surcharge) * tolerance = surcharge := by
  norm_num [surcharge, tolerance]

variable {Ω Rows Cols : Type*} [Fintype Ω] {weight : Ω → ℝ}

def expect (weight value : Ω → ℝ) : ℝ := ∑ out, weight out * value out

theorem expect_const (hw : IsProb weight) (value : ℝ) :
    expect weight (fun _ => value) = value := by
  rw [expect, ← sum_mul, hw.total, one_mul]

theorem expect_add (weight left right : Ω → ℝ) :
    expect weight (fun out => left out + right out) =
      expect weight left + expect weight right := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_mul (weight value : Ω → ℝ) (coeff : ℝ) :
    expect weight (fun out => coeff * value out) = coeff * expect weight value := by
  simp only [expect, mul_sum, mul_left_comm coeff]

theorem expect_div (weight value : Ω → ℝ) (coeff : ℝ) :
    expect weight (fun out => value out / coeff) = expect weight value / coeff := by
  simp only [expect, sum_div, mul_div_assoc]

theorem expect_sum {Index : Type*} (weight : Ω → ℝ) (indices : Finset Index)
    (value : Ω → Index → ℝ) :
    expect weight (fun out => ∑ idx ∈ indices, value out idx) =
      ∑ idx ∈ indices, expect weight (fun out => value out idx) := by
  simp only [expect, mul_sum]
  rw [sum_comm]

theorem exists_le_expect (hw : IsProb weight) (value : Ω → ℝ) :
    ∃ out, 0 < weight out ∧ value out ≤ expect weight value := by
  by_contra! hbad
  have hpos : ∃ out, 0 < weight out := by
    by_contra! hnone
    have hzero := sum_eq_zero (s := univ) (fun out _ => le_antisymm (hnone out) (hw.nonneg out))
    exact one_ne_zero (hw.total.symm.trans hzero)
  obtain ⟨chosen, hchosen⟩ := hpos
  have hlt : expect weight (fun _ => expect weight value) < expect weight value := by
    apply sum_lt_sum
    · intro out _
      rcases (hw.nonneg out).eq_or_lt with hzero | hpositive
      · simp [← hzero]
      · exact mul_le_mul_of_nonneg_left (hbad out hpositive).le hpositive.le
    · exact ⟨chosen, mem_univ _, mul_lt_mul_of_pos_left (hbad chosen hchosen) hchosen⟩
  rw [expect_const hw] at hlt
  exact lt_irrefl _ hlt

variable [Fintype Rows] [Fintype Cols]

structure Centered (weight : Ω → ℝ) (shift : Ω → Rows → ℝ) : Prop where
  prob : IsProb weight
  mean : ∀ row, ∑ out, weight out * shift out row = 0
  bound : ∑ out, weight out * (∑ row, shift out row ^ 2) ≤ tolerance

def mass (rows : Finset Rows) (mat : Matrix Rows Cols ℝ) : ℝ :=
  ∑ row ∈ rows, ∑ col, mat row col ^ 2

def potentialJ (pending : Finset Rows) (mat reference : Matrix Rows Cols ℝ) : ℝ :=
  mass univ (mat - reference) + surcharge * mass pending mat

def potentialH (pending : Finset Rows) (mat : Matrix Rows Cols ℝ) : ℝ :=
  mass univ mat + surcharge * mass pending mat

omit [Fintype Rows] in
theorem mass_nonneg (rows : Finset Rows) (mat : Matrix Rows Cols ℝ) :
    0 ≤ mass rows mat := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem mass_le_H (rows : Finset Rows) (mat : Matrix Rows Cols ℝ) :
    mass univ mat ≤ potentialH rows mat :=
  le_add_of_nonneg_right (mul_nonneg surcharge_pos.le (mass_nonneg _ _))

theorem mass_sub_le_J (rows : Finset Rows) (mat reference : Matrix Rows Cols ℝ) :
    mass univ (mat - reference) ≤ potentialJ rows mat reference :=
  le_add_of_nonneg_right (mul_nonneg surcharge_pos.le (mass_nonneg _ _))

variable {shift : Ω → Rows → ℝ}

theorem Centered.square (hc : Centered weight shift) (row : Rows) (start coeff : ℝ) :
    expect weight (fun out => (start - shift out row * coeff) ^ 2) =
      start ^ 2 + expect weight (fun out => shift out row ^ 2) * coeff ^ 2 := by
  have hexpand (out : Ω) :
      weight out * (start - shift out row * coeff) ^ 2 =
        weight out * start ^ 2 - weight out * shift out row * (2 * start * coeff) +
          weight out * shift out row ^ 2 * coeff ^ 2 := by ring
  simp only [expect, hexpand, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    hc.mean, hc.prob.total, zero_mul, one_mul, sub_zero]

theorem Centered.partial_bound (hc : Centered weight shift) (rows : Finset Rows) :
    expect weight (fun out => ∑ row ∈ rows, shift out row ^ 2) ≤ tolerance := by
  apply le_trans _ hc.bound
  apply sum_le_sum
  intro out _
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (hc.prob.nonneg out)

variable [DecidableEq Rows] {pending : Finset Rows} {fixed : Rows}

def shear (fixed : Rows) (shift : Rows → ℝ) : Matrix Rows Rows ℝ :=
  1 - vecMulVec shift (Pi.single fixed 1)

omit [Fintype Cols] in
theorem shear_apply (fixed : Rows) (shift : Rows → ℝ) (mat : Matrix Rows Cols ℝ)
    (row : Rows) (col : Cols) :
    (shear fixed shift * mat) row col = mat row col - shift row * mat fixed col := by
  rw [shear, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul]
  rfl

theorem Centered.mass_eq (hc : Centered weight shift) (fixed : Rows)
    (rows : Finset Rows) (mat reference : Matrix Rows Cols ℝ) :
    expect weight (fun out => mass rows (shear fixed (shift out) * mat - reference)) =
      mass rows (mat - reference) +
      expect weight (fun out => ∑ row ∈ rows, shift out row ^ 2) *
        ∑ col, mat fixed col ^ 2 := by
  simp only [mass, Matrix.sub_apply, shear_apply, sub_right_comm (mat _ _) (_ * _) (reference _ _),
    expect_sum, hc.square, sum_add_distrib, ← mul_sum, ← sum_mul]

theorem Centered.mass_le (hc : Centered weight shift) (fixed : Rows)
    (rows : Finset Rows) (mat reference : Matrix Rows Cols ℝ) :
    expect weight (fun out => mass rows (shear fixed (shift out) * mat - reference)) ≤
      mass rows (mat - reference) + tolerance * ∑ col, mat fixed col ^ 2 := by
  rw [hc.mass_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc.partial_bound rows)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem Centered.decreaseJ (hc : Centered weight shift) (hfixed : fixed ∈ pending)
    (mat reference : Matrix Rows Cols ℝ) :
    expect weight (fun out =>
      potentialJ (pending.erase fixed) (shear fixed (shift out) * mat) reference) ≤
      potentialJ pending mat reference := by
  have hfull := hc.mass_le fixed univ mat reference
  have hrest := hc.mass_le fixed (pending.erase fixed) mat 0
  simp only [sub_zero] at hrest
  have hsplit : mass (pending.erase fixed) mat + (∑ col, mat fixed col ^ 2) =
      mass pending mat := sum_erase_add _ _ hfixed
  simp only [potentialJ, expect_add, expect_mul]
  apply (add_le_add hfull (mul_le_mul_of_nonneg_left hrest surcharge_pos.le)).trans
  rw [← hsplit]
  linarith only [congrArg (fun coeff => coeff * ∑ col, mat fixed col ^ 2) surcharge_eq]

theorem Centered.decreaseH (hc : Centered weight shift) (hfixed : fixed ∈ pending)
    (mat : Matrix Rows Cols ℝ) :
    expect weight (fun out => potentialH (pending.erase fixed) (shear fixed (shift out) * mat)) ≤
      potentialH pending mat := by
  simpa only [potentialJ, potentialH, sub_zero] using hc.decreaseJ hfixed mat 0

section Work

variable {Gen : Type*} [Fintype Gen]

def oneCol (image : Matrix Rows Gen ℝ) (idx : Gen) : Matrix Rows Unit ℝ :=
  Matrix.of fun row _ => image row idx

omit [DecidableEq Rows] [Fintype Gen] in
theorem oneCol_mul (left : Matrix Rows Rows ℝ) (image : Matrix Rows Gen ℝ) (idx : Gen) :
    oneCol (left * image) idx = left * oneCol image idx := by
  ext row col
  rfl

structure Plan (Rows : Type*) (Cols : Type*) (Gen : Type*) [Fintype Gen] where
  generators : Matrix Cols Gen ℝ
  cost : Rows → ℝ
  sign : Rows → Gen → ℝ
  prob : Rows → Gen → ℝ
  valid : ∀ idx, IsProb (prob idx)
  signs : ∀ idx gen, |sign idx gen| ≤ 1

variable (plan : Plan Rows Cols Gen)

def Plan.charge (plan : Plan Rows Cols Gen) (pending : Finset Rows)
    (lift : Matrix Rows Cols ℝ) (idx : Rows) : ℝ :=
  2 + tolerance⁻¹ * plan.cost idx ^ 2 *
    ∑ gen, plan.prob idx gen * potentialH pending (oneCol (lift * plan.generators) gen)

def Plan.remaining (plan : Plan Rows Cols Gen) (pending : Finset Rows)
    (lift : Matrix Rows Cols ℝ) : ℝ :=
  ∑ idx ∈ pending, plan.charge pending lift idx

def Plan.draws (plan : Plan Rows Cols Gen) (lift : Matrix Rows Cols ℝ) (idx : Rows) : ℕ :=
  drawCount (plan.prob idx) (lift * plan.generators) (plan.cost idx) tolerance

omit [DecidableEq Rows] in
theorem Plan.draws_le (pending : Finset Rows) (lift : Matrix Rows Cols ℝ) (idx : Rows) :
    (plan.draws lift idx : ℝ) ≤ plan.charge pending lift idx := by
  apply (drawCount_le (plan.valid idx) (lift * plan.generators) (plan.cost idx) tolerance_pos).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr tolerance_pos.le) (sq_nonneg _))
  apply sum_le_sum
  intro gen _
  apply mul_le_mul_of_nonneg_left _ ((plan.valid idx).nonneg gen)
  apply le_trans _ (mass_le_H pending _)
  simp [mass, oneCol]

theorem Centered.charge_le (hc : Centered weight shift) (hfixed : fixed ∈ pending)
    (lift : Matrix Rows Cols ℝ) (idx : Rows) :
    expect weight (fun out => plan.charge (pending.erase fixed)
      (shear fixed (shift out) * lift) idx) ≤ plan.charge pending lift idx := by
  simp only [Plan.charge, Matrix.mul_assoc, oneCol_mul (shear _ _), expect_add,
    expect_const hc.prob, expect_mul, expect_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr tolerance_pos.le) (sq_nonneg _))
  exact sum_le_sum fun gen _ =>
    mul_le_mul_of_nonneg_left (hc.decreaseH hfixed _) ((plan.valid idx).nonneg gen)

theorem Centered.decreaseS (hc : Centered weight shift) (hfixed : fixed ∈ pending)
    (lift : Matrix Rows Cols ℝ) (spent : ℕ) :
    expect weight (fun out => ((spent + plan.draws lift fixed : ℕ) : ℝ) +
      plan.remaining (pending.erase fixed) (shear fixed (shift out) * lift)) ≤
      spent + plan.remaining pending lift := by
  simp only [Plan.remaining, expect_add, expect_const hc.prob, expect_sum, Nat.cast_add]
  rw [add_assoc, ← sum_erase_add pending (plan.charge pending lift) hfixed, add_comm
    (∑ idx ∈ pending.erase fixed, plan.charge pending lift idx)]
  exact add_le_add le_rfl (add_le_add (plan.draws_le pending lift fixed)
    (sum_le_sum fun idx _ => hc.charge_le plan hfixed lift idx))

structure Limits (Rows : Type*) where
  reference : Matrix Rows Rows ℝ
  initial : ℝ
  time : ℝ
  rank : ℝ
  initial_pos : 0 < initial
  time_pos : 0 < time
  rank_pos : 0 < rank

def Plan.score (plan : Plan Rows Cols Gen) (limits : Limits Rows) (pending : Finset Rows)
    (spent : ℕ) (lift : Matrix Rows Cols ℝ) (residual : Matrix Rows Rows ℝ) : ℝ :=
  (spent + plan.remaining pending lift) / limits.initial +
    potentialH pending lift / (2 * limits.time) +
    potentialJ pending residual limits.reference / (surcharge * limits.rank)

theorem Centered.decrease (hc : Centered weight shift) (limits : Limits Rows)
    (hfixed : fixed ∈ pending) (spent : ℕ) (lift : Matrix Rows Cols ℝ)
    (residual : Matrix Rows Rows ℝ) :
    expect weight (fun out => plan.score limits (pending.erase fixed)
      (spent + plan.draws lift fixed) (shear fixed (shift out) * lift)
      (shear fixed (shift out) * residual)) ≤
      plan.score limits pending spent lift residual := by
  unfold Plan.score
  rw [expect_add, expect_add, expect_div, expect_div, expect_div]
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right (hc.decreaseS plan hfixed lift spent) limits.initial_pos.le)
    (div_le_div_of_nonneg_right (hc.decreaseH hfixed lift)
      (mul_pos zero_lt_two limits.time_pos).le))
    (div_le_div_of_nonneg_right (hc.decreaseJ hfixed residual _)
      (mul_pos surcharge_pos limits.rank_pos).le)

variable [DecidableEq Cols] {frame : Matrix Cols Rows ℝ} {lift : Matrix Rows Cols ℝ}

def Plan.input (plan : Plan Rows Cols Gen) (idx : Rows) : Gen → ℝ :=
  column (plan.cost idx) (plan.sign idx) (plan.prob idx)

theorem Plan.choose (limits : Limits Rows) (hfixed : fixed ∈ pending) (spent : ℕ)
    (hright : frame * lift = 1)
    (hcol : frame.col fixed = plan.generators *ᵥ plan.input fixed) :
    ∃ (coeff : Gen → ℝ) (next : Matrix Rows Cols ℝ),
      (support coeff).card ≤ 2 * plan.draws lift fixed ∧
      (∑ gen, |coeff gen|) ≤ |plan.cost fixed| ∧
      let updated := frame.updateCol fixed (plan.generators *ᵥ coeff)
      updated * next = 1 ∧
      plan.score limits (pending.erase fixed) (spent + plan.draws lift fixed)
        next (1 - next * updated) ≤
          plan.score limits pending spent lift (1 - lift * frame) := by
  obtain ⟨law, hzero, hmean, hbound⟩ := exists_rounding (plan.valid fixed)
    (lift * plan.generators) fixed (plan.cost fixed) (plan.signs fixed) tolerance_pos
  let shifts := fun out => step (lift * plan.generators) (plan.cost fixed)
    (plan.sign fixed) (plan.prob fixed) (law.draw out)
  have hc : Centered law.weight shifts := ⟨law.prob, hmean, hbound⟩
  let value := fun out => plan.score limits (pending.erase fixed)
    (spent + plan.draws lift fixed) (shear fixed (shifts out) * lift)
    (shear fixed (shifts out) * (1 - lift * frame))
  obtain ⟨out, _, hchosen⟩ := exists_le_expect law.prob value
  have hle := hchosen.trans (hc.decrease plan limits hfixed spent lift (1 - lift * frame))
  let coeff := column (plan.cost fixed) (plan.sign fixed) (law.draw out)
  let delta := plan.generators *ᵥ (coeff - plan.input fixed)
  have hshift : shifts out = lift *ᵥ delta := step_mul _ _ _ _ _ _
  have hfixedzero : (lift *ᵥ delta) fixed = 0 := by rw [← hshift]; exact hzero out
  have hadd : frame.col fixed + delta = plan.generators *ᵥ coeff := by
    rw [hcol, show delta = _ from Matrix.mulVec_sub _ _ _, add_sub_cancel]
  have hupdate := frame_update hright fixed delta hfixedzero
  dsimp only at hupdate
  rw [hadd, ← hshift] at hupdate
  refine ⟨coeff, shear fixed (shifts out) * lift,
    (card_le_card (support_column _ _ _)).trans (law.sparse out),
    column_l1_le (law.draw_prob out) _ (plan.signs fixed), hupdate.1, ?_⟩
  dsimp only [shear]
  rw [hupdate.2]
  exact hle

theorem Plan.iterate (limits : Limits Rows) (pending : Finset Rows) (spent : ℕ)
    (hright : frame * lift = 1)
    (hcol : ∀ idx ∈ pending, frame.col idx = plan.generators *ᵥ plan.input idx) :
    ∃ (final : Matrix Cols Rows ℝ) (last : Matrix Rows Cols ℝ)
      (coeff : Rows → Gen → ℝ) (total : ℕ),
      final * last = 1 ∧
      (∀ idx ∈ pending, final.col idx = plan.generators *ᵥ coeff idx ∧
        (∑ gen, |coeff idx gen|) ≤ |plan.cost idx|) ∧
      (∀ idx ∉ pending, final.col idx = frame.col idx) ∧
      (∑ idx ∈ pending, (support (coeff idx)).card) + 2 * spent ≤ 2 * total ∧
      plan.score limits ∅ total last (1 - last * final) ≤
        plan.score limits pending spent lift (1 - lift * frame) := by
  induction pending using Finset.induction_on generalizing frame lift spent with
  | empty =>
    exact ⟨frame, lift, plan.input, spent, hright, by simp, fun _ _ => rfl, by simp, le_rfl⟩
  | @insert fixed rest hnot ih =>
    have hfixed := mem_insert_self fixed rest
    obtain ⟨chosen, next, hsparse, hcost, hnext, hscore⟩ :=
      plan.choose limits hfixed spent hright (hcol fixed hfixed)
    rw [erase_insert hnot] at hscore
    let updated := frame.updateCol fixed (plan.generators *ᵥ chosen)
    have hsame (idx : Rows) (hne : idx ≠ fixed) : updated.col idx = frame.col idx := by
      funext row
      exact Matrix.updateCol_ne hne
    have hrest (idx : Rows) (hidx : idx ∈ rest) :
        updated.col idx = plan.generators *ᵥ plan.input idx :=
      (hsame idx (ne_of_mem_of_not_mem hidx hnot)).trans
        (hcol idx (mem_insert_of_mem hidx))
    obtain ⟨final, last, coeff, total, hright', hcols, hother, hsize, hle⟩ :=
      ih (spent + plan.draws lift fixed) hnext hrest
    refine ⟨final, last, Function.update coeff fixed chosen, total, hright', ?_, ?_, ?_,
      hle.trans hscore⟩
    · intro idx hidx
      rcases mem_insert.mp hidx with heq | hmem
      · subst idx
        rw [Function.update_self, hother _ hnot]
        exact ⟨by ext row; simp [Matrix.col], hcost⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hmem hnot)]
        exact hcols idx hmem
    · intro idx hidx
      simp only [mem_insert, not_or] at hidx
      exact (hother idx hidx.2).trans (hsame idx hidx.1)
    · rw [sum_insert hnot, Function.update_self]
      have heq : ∑ idx ∈ rest, (support (Function.update coeff fixed chosen idx)).card =
          ∑ idx ∈ rest, (support (coeff idx)).card := by
        apply sum_congr rfl
        intro idx hidx
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hidx hnot)]
      rw [heq]
      omega

omit [DecidableEq Rows] [DecidableEq Cols] in
theorem potentialH_le (pending : Finset Rows) (mat : Matrix Rows Cols ℝ) :
    potentialH pending mat ≤ (1 + surcharge) * fsq mat := by
  have hsub : mass pending mat ≤ fsq mat :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub surcharge_pos.le)

def Plan.budget (plan : Plan Rows Cols Gen) (pending : Finset Rows)
    (lift : Matrix Rows Cols ℝ) : ℝ :=
  ∑ idx ∈ pending, plan.cost idx ^ 2 * energy (plan.prob idx) (lift * plan.generators)

omit [DecidableEq Rows] [DecidableEq Cols] in
theorem Plan.budget_nonneg (pending : Finset Rows) (lift : Matrix Rows Cols ℝ) :
    0 ≤ plan.budget pending lift :=
  sum_nonneg fun idx _ => mul_nonneg (sq_nonneg _) (energy_nonneg (plan.valid idx) _)

omit [DecidableEq Rows] [DecidableEq Cols] in
theorem Plan.charge_bound (pending : Finset Rows) (lift : Matrix Rows Cols ℝ) (idx : Rows) :
    plan.charge pending lift idx ≤
      2 + 1026 * (plan.cost idx ^ 2 * energy (plan.prob idx) (lift * plan.generators)) := by
  let image := lift * plan.generators
  have hsum : (∑ gen, plan.prob idx gen * potentialH pending (oneCol image gen)) ≤
      (1 + surcharge) * energy (plan.prob idx) image := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro gen _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ((plan.valid idx).nonneg gen)
    simpa only [fsq, oneCol, Matrix.of_apply, Fintype.sum_unique] using
      potentialH_le pending (oneCol image gen)
  unfold Plan.charge
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (inv_nonneg.mpr tolerance_pos.le) (sq_nonneg (plan.cost idx)))).trans
  have hfactor : tolerance⁻¹ * (1 + surcharge) ≤ 1026 := by
    norm_num [tolerance, surcharge]
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right hfactor
    (mul_nonneg (sq_nonneg _) (energy_nonneg (plan.valid idx) _))

omit [DecidableEq Rows] [DecidableEq Cols] in
theorem Plan.remaining_le (pending : Finset Rows) (lift : Matrix Rows Cols ℝ) :
    plan.remaining pending lift ≤ 2 * pending.card + 1026 * plan.budget pending lift := by
  apply (sum_le_sum fun idx (_ : idx ∈ pending) => plan.charge_bound pending lift idx).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm, Plan.budget]

omit [DecidableEq Rows] [DecidableEq Cols] in
theorem Plan.initial_le (limits : Limits Rows) (pending : Finset Rows)
    (hwork : plan.remaining pending lift ≤ limits.initial)
    (htime : fsq lift ≤ limits.time)
    (hrank : mass pending limits.reference ≤ limits.rank) :
    plan.score limits pending 0 lift limits.reference ≤ 3 := by
  have hfirst : ((0 : ℕ) + plan.remaining pending lift) / limits.initial ≤ 1 :=
    (div_le_one limits.initial_pos).mpr (by simpa using hwork)
  have hsecond : potentialH pending lift / (2 * limits.time) ≤ 1 := by
    apply (div_le_one (mul_pos zero_lt_two limits.time_pos)).mpr
    apply (potentialH_le pending lift).trans
    exact mul_le_mul (by norm_num [surcharge]) htime (fsq_nonneg _) zero_lt_two.le
  have hthird : potentialJ pending limits.reference limits.reference /
      (surcharge * limits.rank) ≤ 1 := by
    apply (div_le_one (mul_pos surcharge_pos limits.rank_pos)).mpr
    rw [potentialJ, sub_self, show mass univ (0 : Matrix Rows Rows ℝ) = 0 from fsq_zero,
      zero_add]
    exact mul_le_mul_of_nonneg_left hrank surcharge_pos.le
  unfold Plan.score
  linarith only [hfirst, hsecond, hthird]

omit [DecidableEq Rows] [DecidableEq Cols] in
theorem Plan.final_bounds (limits : Limits Rows) (total : ℕ) (last : Matrix Rows Cols ℝ)
    (residual : Matrix Rows Rows ℝ)
    (hscore : plan.score limits ∅ total last residual ≤ 3) :
    (total : ℝ) ≤ 3 * limits.initial ∧ fsq last ≤ 6 * limits.time ∧
      fsq (residual - limits.reference) ≤ 3 * surcharge * limits.rank := by
  have hfirst := div_nonneg (Nat.cast_nonneg total) limits.initial_pos.le
  have hsecond := div_nonneg (fsq_nonneg last) (mul_pos zero_lt_two limits.time_pos).le
  have hthird := div_nonneg (fsq_nonneg (residual - limits.reference))
    (mul_pos surcharge_pos limits.rank_pos).le
  have heq : plan.score limits ∅ total last residual =
      total / limits.initial + fsq last / (2 * limits.time) +
        fsq (residual - limits.reference) / (surcharge * limits.rank) := by
    simp [Plan.score, Plan.remaining, potentialH, potentialJ, mass, fsq]
  rw [heq] at hscore
  refine ⟨(div_le_iff₀ limits.initial_pos).mp ?_, ?_, ?_⟩
  · linarith only [hscore, hsecond, hthird]
  · rw [show 6 * limits.time = 3 * (2 * limits.time) by ring,
      ← div_le_iff₀ (mul_pos zero_lt_two limits.time_pos)]
    linarith only [hscore, hfirst, hthird]
  · rw [mul_assoc, ← div_le_iff₀ (mul_pos surcharge_pos limits.rank_pos)]
    linarith only [hscore, hfirst, hsecond]

theorem Plan.round (pending : Finset Rows) (hne : pending.Nonempty)
    {time rank : ℝ} (ht : 0 < time) (hr : 0 < rank)
    (hright : frame * lift = 1)
    (hcol : ∀ idx ∈ pending, frame.col idx = plan.generators *ᵥ plan.input idx)
    (hcost : ∑ idx ∈ pending, plan.cost idx ^ 2 ≤ time)
    (htime : fsq lift ≤ time) (hrank : mass pending (1 - lift * frame) ≤ rank) :
    ∃ (final : Matrix Cols Rows ℝ) (last : Matrix Rows Cols ℝ) (coeff : Matrix Gen Rows ℝ),
      final * last = 1 ∧
      (∀ idx ∈ pending, final.col idx = plan.generators *ᵥ coeff.col idx) ∧
      (∀ idx ∉ pending, final.col idx = frame.col idx) ∧
      ((∑ idx ∈ pending, (support (coeff.col idx)).card : ℕ) : ℝ) ≤
        12 * pending.card + 6200 * plan.budget pending lift ∧
      (∑ idx ∈ pending, (∑ gen, |coeff gen idx|) ^ 2) ≤ time ∧
      fsq last ≤ 6 * time ∧
      fsq ((1 - last * final) - (1 - lift * frame)) ≤ 3 * surcharge * rank := by
  have hb := plan.budget_nonneg pending lift
  have hcard : (0 : ℝ) < pending.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  let limits : Limits Rows := {
    reference := 1 - lift * frame
    initial := 2 * pending.card + 1026 * plan.budget pending lift
    time := time
    rank := rank
    initial_pos := by linarith only [hcard, hb]
    time_pos := ht
    rank_pos := hr }
  obtain ⟨final, last, cols, total, hlast, hcols, hrest, hsize, hle⟩ :=
    plan.iterate limits pending 0 hright hcol
  have hstart := plan.initial_le limits pending (plan.remaining_le pending lift) htime hrank
  obtain ⟨hcount, hnorm, herror⟩ := plan.final_bounds limits total last (1 - last * final)
    (hle.trans hstart)
  refine ⟨final, last, Matrix.of (fun gen idx => cols idx gen), hlast,
    fun idx hidx => (hcols idx hidx).1, hrest, ?_, ?_, hnorm, herror⟩
  · simp only [mul_zero, add_zero] at hsize
    have hcast := (Nat.cast_le (α := ℝ)).mpr hsize
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    apply hcast.trans
    change (total : ℝ) ≤ 3 * (2 * pending.card + 1026 * plan.budget pending lift) at hcount
    linarith only [hcount, hb]
  · apply le_trans _ hcost
    apply sum_le_sum
    intro idx hidx
    rw [← sq_abs (plan.cost idx)]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hcols idx hidx).2 _

end Work

section Enlarged

variable {Axis Gen : Type*} [Fintype Axis] [Fintype Gen]

def matrixSupport (coeff : Matrix Gen Axis ℝ) : Finset (Gen × Axis) :=
  univ.filter fun loc => coeff loc.1 loc.2 ≠ 0

theorem matrixSupport_card (coeff : Matrix Gen Axis ℝ) :
    (matrixSupport coeff).card = ∑ idx, (support (coeff.col idx)).card := by
  unfold matrixSupport support
  rw [card_filter, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro idx _
  rw [card_filter]
  rfl

variable [DecidableEq Axis] [DecidableEq Gen] [Nonempty Axis]

theorem round_enlarged (generators : Matrix Axis Gen ℝ) (coeff : Matrix Gen Axis ℝ)
    {reg limit factor budget : ℝ} (hreg : 0 < reg) (hlimit : 0 < limit)
    (hfactor : 0 < factor) (hbudget : 0 < budget) (hscale : reg * budget ≤ limit)
    (hunit : IsUnit (generators * coeff))
    (hcost : (∑ idx, (∑ gen, |coeff gen idx|) ^ 2) ≤ budget)
    (hnorm : fsq (generators * coeff)⁻¹ ≤ budget) :
    let weight := Frame.weights coeff limit factor budget
    let initial := Frame.enlarged (generators * coeff) generators reg weight
    let extra := Frame.mass (generators * coeff) generators reg weight
    ∃ (rounded : Matrix Gen Axis ℝ) (lift : Matrix (Frame.Index Axis Gen) Axis ℝ),
      let final := Frame.enlarged (generators * rounded) generators reg weight
      final * lift = 1 ∧
      ((matrixSupport rounded).card : ℝ) ≤
        12 * Fintype.card Axis + 6200 * (factor * budget ^ 2 * extra / limit) ∧
      (∑ idx, (∑ gen, |rounded gen idx|) ^ 2) ≤ budget ∧
      fsq lift ≤ 6 * budget ∧
      fsq ((1 - lift * final) - (1 - rowProjection initial)) ≤
        3 / 1023 * (limit + extra) := by
  let weight := Frame.weights coeff limit factor budget
  let initial := Frame.enlarged (generators * coeff) generators reg weight
  let extra := Frame.mass (generators * coeff) generators reg weight
  let first : Axis → Frame.Index Axis Gen := Sum.inl
  have hinj : Function.Injective first := Sum.inl_injective
  let pending := univ.image first
  let axis : Frame.Index Axis Gen → Axis := Sum.elim id (fun _ => Classical.arbitrary Axis)
  let plan : Plan (Frame.Index Axis Gen) Axis Gen := {
    generators := generators
    cost := fun idx => Frame.cost coeff (axis idx)
    sign := fun idx => Frame.sign coeff (axis idx)
    prob := fun idx => Frame.prob coeff (axis idx)
    valid := fun idx => ⟨Frame.prob_nonneg coeff (axis idx), Frame.prob_sum hunit (axis idx)⟩
    signs := fun idx gen => (Frame.sign_abs coeff (axis idx) gen).le }
  have hpending : pending.Nonempty := univ_nonempty.image first
  have hweight : ∀ gen, 0 ≤ weight gen :=
    Frame.weights_nonneg coeff hlimit.le hfactor.le
  have hextra : 0 ≤ extra := Frame.mass_nonneg _ _ weight hreg hweight
  have hright : initial * dualFrame initial = 1 := Frame.enlarged_dual _ _ weight hreg
  have hcol : ∀ idx ∈ pending, initial.col idx = generators *ᵥ plan.input idx := by
    intro idx hidx
    obtain ⟨orig, _, rfl⟩ := mem_image.mp hidx
    change generators *ᵥ coeff.col orig = _
    rw [Frame.column_eq hunit]
    rfl
  have hsum : ∑ idx ∈ pending, plan.cost idx ^ 2 ≤ budget := by
    rw [sum_image hinj.injOn]
    exact hcost
  have hrank : mass pending (1 - dualFrame initial * initial) ≤ limit + extra := by
    rw [mass, sum_image hinj.injOn]
    exact Frame.residual_row_mass_le _ _ weight hreg hweight hunit hnorm hscale
  have henergy : plan.budget pending (dualFrame initial) =
      factor * budget ^ 2 * extra / limit := by
    rw [Plan.budget, sum_image hinj.injOn]
    exact Frame.sampling_energy _ _ coeff hreg hlimit hfactor hbudget
  obtain ⟨final, lift, cols, hlast, hcols, hrest, hsize, hcost', hnorm', hres⟩ :=
    plan.round pending hpending hbudget (add_pos_of_pos_of_nonneg hlimit hextra)
      hright hcol hsum (Frame.dualFrame_fsq_le _ _ weight hreg hunit hnorm) hrank
  let rounded := cols.submatrix id first
  have hfinal : final = Frame.enlarged (generators * rounded) generators reg weight := by
    ext row idx
    cases idx with
    | inl orig =>
      exact congrFun (hcols (first orig) (mem_image_of_mem first (mem_univ orig))) row
    | inr other =>
      have hnot : Sum.inr other ∉ pending := by simp [pending, first]
      exact congrFun (hrest _ hnot) row
  rw [hfinal] at hlast hres
  refine ⟨rounded, lift, hlast, ?_, ?_, hnorm', ?_⟩
  · rw [matrixSupport_card]
    rw [sum_image hinj.injOn, henergy, card_image_of_injective _ hinj, card_univ] at hsize
    exact hsize
  · rw [sum_image hinj.injOn] at hcost'
    exact hcost'
  · rw [show (3 : ℝ) / 1023 = 3 * surcharge by norm_num [surcharge]]
    exact hres

end Enlarged

theorem fsq_le_column_cost {Axis Gen : Type*} [Fintype Axis] [Fintype Gen]
    (coeff : Matrix Gen Axis ℝ) :
    fsq coeff ≤ ∑ idx, (∑ gen, |coeff gen idx|) ^ 2 := by
  rw [fsq, sum_comm]
  apply sum_le_sum
  intro idx _
  rw [sq, sum_mul]
  apply sum_le_sum
  intro gen _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun other _ => abs_nonneg (coeff other idx)) (mem_univ gen)) (abs_nonneg _)

section Records

open Scales

variable {n : ℕ} {point : Matrix (Fin n) (Fin (2 * n)) ℝ}

structure PostRounding (point : Matrix (Fin n) (Fin (2 * n)) ℝ) where
  dim : 2 ≤ n
  d : ℝ
  coeff : Union.Coeff n
  trial : Matrix (Fin n) (Fin n) ℝ
  weight : Fin (2 * n) → ℝ
  d_nonneg : 0 ≤ d
  d_le : d ≤ n
  norm : fsq coeff ≤ t n
  size : ((Union.support coeff).card : ℝ) ≤
    12 * (n : ℝ) + 6200 * B₀ * t n ^ 2 * d / lowerK n
  trial_le : fsq trial ≤ 6 * t n
  residual_le : fsq (1 - trial * (point * coeff)) ≤ 4 * Union.recordIndex n d
  weight_nonneg : ∀ gen, 0 ≤ weight gen
  trace_le : (diagonal weight).trace ≤ (lowerK n : ℝ) / (B₀ * t n)
  mass_lower : (lowerK n : ℝ) ≤ d →
    d / 2 ≤ Frame.mass (point * coeff) point (lam n) weight

theorem post_rounding (hn : 2 ≤ n) {coeff : Union.Coeff n}
    (hunit : IsUnit (point * coeff))
    (hcost : (∑ idx, (∑ gen, |coeff gen idx|) ^ 2) ≤ t n)
    (hnorm : fsq (point * coeff)⁻¹ ≤ t n) :
    Nonempty (PostRounding point) := by
  let : NeZero n := ⟨by omega⟩
  have hreg := lam_pos hn
  have hlimit := lowerK_pos hn
  have hfactor : 0 < B₀ := by norm_num [B₀]
  have hbudget := t_pos hn
  have hscale := (lam_mul_t hn).le
  let weight := Frame.weights coeff (lowerK n) B₀ (t n)
  let extra := Frame.mass (point * coeff) point (lam n) weight
  have hw : ∀ gen, 0 ≤ weight gen := Frame.weights_nonneg coeff hlimit.le hfactor.le
  have hd : 0 ≤ extra := Frame.mass_nonneg (point * coeff) point weight hreg hw
  have hd' : extra ≤ n := by
    simpa only [Fintype.card_fin] using
      Frame.mass_le_card (point * coeff) point weight hreg hw
  have hradius : (lowerK n : ℝ) + extra ≤ Union.recordIndex n extra := Nat.le_ceil _
  obtain ⟨rounded, lift, hright, hsize, hcost', hlift, hres⟩ :=
    round_enlarged point coeff hreg hlimit hfactor hbudget hscale hunit hcost hnorm
  refine ⟨{
    dim := hn
    d := extra
    coeff := rounded
    trial := lift.toRows₁
    weight := weight
    d_nonneg := hd
    d_le := hd'
    norm := (fsq_le_column_cost rounded).trans hcost'
    size := ?_
    trial_le := (Frame.first_lift_le lift).trans hlift
    residual_le := Frame.first_residual_le (point * coeff) point weight hreg hw hunit
      hnorm hscale hradius (point * rounded) lift hres
    weight_nonneg := hw
    trace_le := Frame.trace_weights_le hunit hcost hlimit.le hfactor hbudget
    mass_lower := fun hlarge =>
      Frame.mass_lower_of_residual (point * coeff) point weight hreg hw hright hlarge hres
  }⟩
  rw [Fintype.card_fin] at hsize
  change ((matrixSupport rounded).card : ℝ) ≤
    12 * (n : ℝ) + 6200 * B₀ * t n ^ 2 * extra / lowerK n
  apply hsize.trans
  apply le_of_eq
  change 12 * (n : ℝ) + 6200 * (B₀ * t n ^ 2 * extra / lowerK n) = _
  ring

theorem PostRounding.index_mem (out : PostRounding point) :
    Union.recordIndex n out.d ∈ Union.indices n :=
  Union.recordIndex_mem out.d_nonneg out.d_le

theorem PostRounding.index_pos (out : PostRounding point) :
    0 < (Union.recordIndex n out.d : ℝ) :=
  (lowerK_pos out.dim).trans_le (Nat.cast_le.mpr (mem_Icc.mp out.index_mem).1)

theorem PostRounding.large (out : PostRounding point)
    (hlarge : 4 * (lowerK n : ℝ) ≤ Union.recordIndex n out.d) :
    (lowerK n : ℝ) ≤ out.d ∧ (Union.recordIndex n out.d : ℝ) / 2 ≤ out.d ∧
      out.d / 2 ≤ Frame.mass (point * out.coeff) point (lam n) out.weight := by
  have hpos : 0 < lowerK n := Nat.cast_pos.mp (lowerK_pos out.dim)
  have hone : (1 : ℝ) ≤ lowerK n := by exact_mod_cast hpos
  have hceil : (Union.recordIndex n out.d : ℝ) < lowerK n + out.d + 1 :=
    Nat.ceil_lt_add_one (add_nonneg (Nat.cast_nonneg _) out.d_nonneg)
  have hkd : (lowerK n : ℝ) ≤ out.d := by linarith only [hone, hceil, hlarge]
  exact ⟨hkd, by linarith only [hone, hceil, hlarge], out.mass_lower hkd⟩

theorem PostRounding.retained_mass (out : PostRounding point)
    (hlarge : 4 * (lowerK n : ℝ) ≤ Union.recordIndex n out.d) :
    (Union.recordIndex n out.d : ℝ) / 4 ≤
      Frame.mass (point * out.coeff) point (lam n) out.weight := by
  obtain ⟨_, hhalf, hmass⟩ := out.large hlarge
  linarith only [hhalf, hmass]

end Records

end CubeRadius.Rounding
