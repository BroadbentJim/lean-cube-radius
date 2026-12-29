module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace CubeRadius.Rounding

open Finset

universe u

variable {J : Type u} [Fintype J] {p a : J → ℝ}

structure IsProb (p : J → ℝ) : Prop where
  nonneg : ∀ idx, 0 ≤ p idx
  total : ∑ idx, p idx = 1

def support (p : J → ℝ) : Finset J := univ.filter fun idx => p idx ≠ 0

structure Law (p a : J → ℝ) (budget : ℕ) where
  Ω : Type u
  [finite : Fintype Ω]
  weight : Ω → ℝ
  prob : IsProb weight
  draw : Ω → J → ℝ
  draw_prob : ∀ out, IsProb (draw out)
  supported : ∀ out, support (draw out) ⊆ support p
  sparse : ∀ out, (support (draw out)).card ≤ budget
  preserve : ∀ out, ∑ idx, draw out idx * a idx = ∑ idx, p idx * a idx
  mean : ∀ idx, ∑ out, weight out * draw out idx = p idx

attribute [instance] Law.finite

private theorem sum_positive_subtype {Ω : Type u} [Fintype Ω] (mass value : Ω → ℝ)
    (hzero : ∀ out, value out ≠ 0 → 0 < mass out) :
    ∑ out : {out // 0 < mass out}, value out.val = ∑ out, value out := by
  rw [← sum_subtype (univ.filter fun out => 0 < mass out) (by simp) value]
  exact sum_filter_of_ne fun out _ => hzero out

private def normalize {Ω : Type u} [Fintype Ω] (hp : IsProb p) (mass : Ω → J → ℝ)
    (hnonneg : ∀ out idx, 0 ≤ mass out idx)
    (hmarginal : ∀ idx, ∑ out, mass out idx = p idx)
    (hbalance : ∀ out, ∑ idx, mass out idx * a idx =
      (∑ idx, mass out idx) * ∑ idx, p idx * a idx)
    (hsparse : ∀ out, (support (mass out)).card ≤ 2) : Law p a 2 := by
  let total := fun out => ∑ idx, mass out idx
  have hle (out : Ω) (idx : J) : mass out idx ≤ total out :=
    single_le_sum (fun other _ => hnonneg out other) (mem_univ idx)
  have hpos (out : Ω) (idx : J) (hne : mass out idx ≠ 0) : 0 < mass out idx :=
    lt_of_le_of_ne (hnonneg out idx) (Ne.symm hne)
  have hsub (out : Ω) :
      support (fun idx => mass out idx / total out) ⊆ support (mass out) := by
    intro idx hmem
    simp only [support, mem_filter, mem_univ, true_and] at *
    exact fun heq => hmem (by rw [heq, zero_div])
  refine {
    Ω := {out // 0 < total out}
    weight := fun out => total out.val
    prob := ⟨fun out => out.property.le, ?_⟩
    draw := fun out idx => mass out.val idx / total out.val
    draw_prob := fun out => ⟨fun idx =>
      div_nonneg (hnonneg out.val idx) out.property.le, ?_⟩
    supported := ?_
    sparse := fun out => (card_le_card (hsub out.val)).trans (hsparse out.val)
    preserve := ?_
    mean := ?_ }
  · rw [sum_positive_subtype total total (fun out hne =>
        lt_of_le_of_ne (sum_nonneg fun idx _ => hnonneg out idx) (Ne.symm hne))]
    simp only [total, sum_comm (γ := Ω), hmarginal, hp.total]
  · rw [← sum_div]
    exact div_self out.property.ne'
  · intro out
    apply Subset.trans (hsub out.val)
    intro idx hmem
    simp only [support, mem_filter, mem_univ, true_and] at hmem ⊢
    rw [← hmarginal idx]
    exact ne_of_gt ((hpos out.val idx hmem).trans_le
      (single_le_sum (fun other _ => hnonneg other idx) (mem_univ out.val)))
  · intro out
    simp only [div_mul_eq_mul_div, ← sum_div, hbalance]
    exact mul_div_cancel_left₀ _ out.property.ne'
  · intro idx
    calc
      _ = ∑ out : {out // 0 < total out}, mass out.val idx := by
        apply sum_congr rfl
        intro out _
        exact mul_div_cancel₀ _ out.property.ne'
      _ = p idx := by
        rw [sum_positive_subtype total (fun out => mass out idx)
          (fun out hne => (hpos out idx hne).trans_le (hle out idx)), hmarginal]

private def pairLaw (hp : IsProb p) (left right : J → J → ℝ)
    (hleft : ∀ row col, 0 ≤ left row col)
    (hright : ∀ row col, 0 ≤ right row col)
    (hmarginal : ∀ idx, (∑ col, left idx col) + (∑ row, right row idx) = p idx)
    (hbalance : ∀ row col, left row col * a row + right row col * a col =
      (left row col + right row col) * ∑ idx, p idx * a idx) : Law p a 2 := by
  classical
  let mass := fun out : J × J => fun idx =>
    (if out.1 = idx then left out.1 out.2 else 0) +
    (if out.2 = idx then right out.1 out.2 else 0)
  apply normalize hp mass
  · intro out idx
    unfold mass
    apply add_nonneg
    · split <;> first | exact hleft _ _ | exact le_rfl
    · split <;> first | exact hright _ _ | exact le_rfl
  · intro idx
    unfold mass
    rw [sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type,
      ← hmarginal idx]
    simp
  · rintro ⟨row, col⟩
    simpa [mass, add_mul, ite_mul, sum_add_distrib] using hbalance row col
  · rintro ⟨row, col⟩
    have hsub : support (mass (row, col)) ⊆ {row, col} := by
      intro idx hmem
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      simp [support, mass, Ne.symm hnot.1, Ne.symm hnot.2] at hmem
    apply (card_le_card hsub).trans
    rcases card_pair_eq_one_or_two (a := row) (b := col) with heq | heq
    · rw [heq]; decide
    · rw [heq]

private def partner (p gap : J → ℝ) (amount : ℝ) (idx : J) : ℝ :=
  if amount = 0 then p idx else gap idx / amount

private theorem partner_prob (hp : IsProb p) {gap : J → ℝ} {amount : ℝ}
    (hnonneg : ∀ idx, 0 ≤ gap idx) (hsum : ∑ idx, gap idx = amount) :
    IsProb (partner p gap amount) := by
  by_cases hzero : amount = 0
  · rw [show partner p gap amount = p by funext idx; simp [partner, hzero]]
    exact hp
  have hpos : 0 ≤ amount := hsum ▸ sum_nonneg (fun idx _ => hnonneg idx)
  refine ⟨fun idx => ?_, ?_⟩
  · simpa [partner, hzero] using div_nonneg (hnonneg idx) hpos
  · simp only [partner, ite_eq_right hzero, ← sum_div, hsum, div_self hzero]

theorem exists_twoPointLaw (hp : IsProb p) (a : J → ℝ) : Nonempty (Law p a 2) := by
  refine ⟨?_⟩
  let μ := ∑ idx, p idx * a idx
  let low := fun idx => if a idx ≤ μ then p idx else 0
  let high := fun idx => if a idx ≤ μ then 0 else p idx
  have hsplit (idx : J) : low idx + high idx = p idx := by
    unfold low high
    split <;> simp
  have hlow (idx : J) : 0 ≤ low idx := by unfold low; split <;> simp [hp.nonneg]
  have hhigh (idx : J) : 0 ≤ high idx := by unfold high; split <;> simp [hp.nonneg]
  let deficit := fun idx => low idx * (μ - a idx)
  let excess := fun idx => high idx * (a idx - μ)
  have hd (idx : J) : 0 ≤ deficit idx := by
    by_cases hle : a idx ≤ μ
    · exact mul_nonneg (hlow idx) (sub_nonneg.mpr hle)
    · simp [deficit, low, hle]
  have he (idx : J) : 0 ≤ excess idx := by
    by_cases hle : a idx ≤ μ
    · simp [excess, high, hle]
    · exact mul_nonneg (hhigh idx) (sub_nonneg.mpr (le_of_not_ge hle))
  let amount := ∑ idx, deficit idx
  have heq : ∑ idx, excess idx = amount := by
    apply sub_eq_zero.mp
    unfold amount
    rw [← sum_sub_distrib]
    calc
      _ = ∑ idx, (p idx * a idx - p idx * μ) := by
        apply sum_congr rfl
        intro idx _
        rw [← hsplit idx]
        unfold excess deficit
        ring
      _ = 0 := by rw [sum_sub_distrib, ← sum_mul, hp.total, one_mul, sub_self]
  have hrow := partner_prob hp hd (show ∑ idx, deficit idx = amount from rfl)
  have hcol := partner_prob hp he heq
  apply pairLaw hp (fun row col => low row * partner p excess amount col)
    (fun row col => high col * partner p deficit amount row)
    (fun row col => mul_nonneg (hlow row) (hcol.nonneg col))
    (fun row col => mul_nonneg (hhigh col) (hrow.nonneg row))
  · intro idx
    rw [← mul_sum, ← mul_sum, hcol.total, hrow.total, mul_one, mul_one, hsplit]
  · intro row col
    have hmatch : deficit row * partner p excess amount col =
        excess col * partner p deficit amount row := by
      by_cases hzero : amount = 0
      · have hdz := (sum_eq_zero_iff_of_nonneg (fun idx _ => hd idx)).mp
          hzero row (mem_univ row)
        have hez := (sum_eq_zero_iff_of_nonneg (fun idx _ => he idx)).mp
          (heq.trans hzero) col (mem_univ col)
        rw [hdz, hez, zero_mul, zero_mul]
      · simp only [partner, ite_eq_right hzero]
        ring
    unfold deficit excess at hmatch
    change _ = _ * μ
    linarith only [hmatch]

section Independent

variable {Ω : Type u} [Fintype Ω] {weight : Ω → ℝ} {count : ℕ}

def productWeight (weight : Ω → ℝ) (sample : Fin count → Ω) : ℝ :=
  ∏ pos, weight (sample pos)

theorem IsProb.product (hw : IsProb weight) (count : ℕ) :
    IsProb (productWeight (count := count) weight) := by
  refine ⟨fun sample => prod_nonneg (fun pos _ => hw.nonneg (sample pos)), ?_⟩
  unfold productWeight
  rw [← Fintype.prod_sum (fun _ : Fin count => weight)]
  simp [hw.total]

private theorem factor (weight : Ω → ℝ) (test : Fin count → Ω → ℝ) :
    ∑ sample : Fin count → Ω, productWeight weight sample *
        ∏ pos, test pos (sample pos) =
      ∏ pos, ∑ out, weight out * test pos out := by
  rw [Fintype.prod_sum]
  simp only [productWeight, prod_mul_distrib]

theorem IsProb.product_mean (hw : IsProb weight) (value : Ω → ℝ) (fixed : Fin count) :
    ∑ sample : Fin count → Ω, productWeight weight sample * value (sample fixed) =
      ∑ out, weight out * value out := by
  let test := fun (pos : Fin count) (out : Ω) => if pos = fixed then value out else 1
  have hmean (pos : Fin count) :
      ∑ out, weight out * test pos out = if pos = fixed then ∑ out, weight out * value out else 1 := by
    by_cases heq : pos = fixed <;> simp [test, heq, hw.total]
  have heq := factor weight test
  simp only [hmean, prod_ite_eq', mem_univ, ↓reduceIte] at heq
  simpa [test] using heq

private theorem zero_cross (value : Ω → ℝ)
    (hzero : ∑ out, weight out * value out = 0)
    {first second : Fin count} (hne : first ≠ second) :
    ∑ sample : Fin count → Ω, productWeight weight sample *
      (value (sample first) * value (sample second)) = 0 := by
  let test := fun (pos : Fin count) (out : Ω) =>
    (if pos = first then value out else 1) * (if pos = second then value out else 1)
  have hprod (sample : Fin count → Ω) :
      ∏ pos, test pos (sample pos) = value (sample first) * value (sample second) := by
    simp only [test, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [← hprod]
  rw [factor]
  apply prod_eq_zero (mem_univ first)
  simpa [test, hne] using hzero

theorem IsProb.product_sum_sq (hw : IsProb weight) (value : Ω → ℝ)
    (hzero : ∑ out, weight out * value out = 0) (count : ℕ) :
    ∑ sample : Fin count → Ω, productWeight weight sample *
        (∑ pos, value (sample pos)) ^ 2 =
      (count : ℝ) * ∑ out, weight out * (value out) ^ 2 := by
  calc
    _ = ∑ first : Fin count, ∑ second : Fin count, ∑ sample : Fin count → Ω,
          productWeight weight sample * (value (sample first) * value (sample second)) := by
      simp only [sq, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro first _
      rw [sum_comm]
    _ = ∑ _ : Fin count, ∑ out, weight out * (value out) ^ 2 := by
      apply sum_congr rfl
      intro first _
      rw [sum_eq_single_of_mem first (mem_univ first)]
      · simp only [← sq]
        exact hw.product_mean (fun out => (value out) ^ 2) first
      · intro second _ hne
        exact zero_cross value hzero hne.symm
    _ = _ := by simp

end Independent

variable {budget count : ℕ}

theorem average_const (hcount : 0 < count) (value : ℝ) :
    (∑ _ : Fin count, value) / (count : ℝ) = value := by
  have hne : (count : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcount.ne'
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

def Law.average (law : Law p a budget) (hcount : 0 < count) : Law p a (budget * count) := by
  classical
  let avg := fun (sample : Fin count → law.Ω) (idx : J) =>
    (∑ pos, law.draw (sample pos) idx) / (count : ℝ)
  have hsub (sample : Fin count → law.Ω) :
      support (avg sample) ⊆ univ.biUnion (fun pos => support (law.draw (sample pos))) := by
    intro idx hmem
    by_contra hnone
    simp only [mem_biUnion, mem_univ, support, mem_filter, true_and, not_exists, not_not]
      at hnone
    simp [support, avg, hnone] at hmem
  refine {
    Ω := Fin count → law.Ω
    weight := productWeight law.weight
    prob := law.prob.product count
    draw := avg
    draw_prob := fun sample => ⟨fun idx =>
      div_nonneg (sum_nonneg fun pos _ => (law.draw_prob (sample pos)).nonneg idx)
        (Nat.cast_nonneg _), ?_⟩
    supported := ?_
    sparse := ?_
    preserve := ?_
    mean := ?_ }
  · unfold avg
    rw [← sum_div, sum_comm]
    simp only [(law.draw_prob _).total, average_const hcount]
  · intro sample idx hmem
    obtain ⟨pos, _, hpos⟩ := mem_biUnion.mp (hsub sample hmem)
    exact law.supported (sample pos) hpos
  · intro sample
    calc
      _ ≤ _ := card_le_card (hsub sample)
      _ ≤ ∑ pos, (support (law.draw (sample pos))).card := card_biUnion_le
      _ ≤ ∑ _ : Fin count, budget := sum_le_sum fun pos _ => law.sparse (sample pos)
      _ = _ := by simp [Nat.mul_comm]
  · intro sample
    simp only [avg, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    simp only [law.preserve, average_const hcount]
  · intro idx
    simp only [avg, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    have hpos (pos : Fin count) :
        ∑ sample : Fin count → law.Ω, productWeight law.weight sample *
          law.draw (sample pos) idx = p idx :=
      (law.prob.product_mean (fun out => law.draw out idx) pos).trans (law.mean idx)
    simp only [hpos, average_const hcount]

theorem IsProb.variance (hp : IsProb p) (value : J → ℝ) :
    ∑ idx, p idx * (value idx - ∑ other, p other * value other) ^ 2 =
      (∑ idx, p idx * (value idx) ^ 2) - (∑ idx, p idx * value idx) ^ 2 := by
  let μ := ∑ idx, p idx * value idx
  have expand (idx : J) : p idx * (value idx - μ) ^ 2 =
      p idx * (value idx) ^ 2 - p idx * value idx * (2 * μ) + p idx * μ ^ 2 := by ring
  change ∑ idx, p idx * (value idx - μ) ^ 2 = _ - μ ^ 2
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp.total]
  unfold μ
  ring

theorem IsProb.sq_mean_le (hp : IsProb p) (value : J → ℝ) :
    (∑ idx, p idx * value idx) ^ 2 ≤ ∑ idx, p idx * (value idx) ^ 2 := by
  apply sub_nonneg.mp
  rw [← hp.variance]
  exact sum_nonneg fun idx _ => mul_nonneg (hp.nonneg idx) (sq_nonneg _)

def discrepancy (p draw value : J → ℝ) : ℝ :=
  (∑ idx, draw idx * value idx) - ∑ idx, p idx * value idx

theorem Law.expected_value (law : Law p a budget) (value : J → ℝ) :
    ∑ out, law.weight out * (∑ idx, law.draw out idx * value idx) = ∑ idx, p idx * value idx := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, law.mean]

theorem Law.mean_discrepancy (law : Law p a budget) (value : J → ℝ) :
    ∑ out, law.weight out * discrepancy p (law.draw out) value = 0 := by
  simp only [discrepancy, mul_sub, sum_sub_distrib, law.expected_value, ← sum_mul,
    law.prob.total, one_mul, sub_self]

theorem Law.discrepancy_sq_le (law : Law p a budget) (value : J → ℝ) :
    ∑ out, law.weight out * (discrepancy p (law.draw out) value) ^ 2 ≤
      (∑ idx, p idx * (value idx) ^ 2) - (∑ idx, p idx * value idx) ^ 2 := by
  have hvar := law.prob.variance (fun out => ∑ idx, law.draw out idx * value idx)
  simp only [law.expected_value] at hvar
  unfold discrepancy
  rw [hvar]
  refine sub_le_sub ?_ le_rfl
  rw [← law.expected_value (fun idx => (value idx) ^ 2)]
  exact sum_le_sum fun out _ =>
    mul_le_mul_of_nonneg_left ((law.draw_prob out).sq_mean_le value) (law.prob.nonneg out)

theorem Law.average_discrepancy (law : Law p a budget) (hcount : 0 < count)
    (value : J → ℝ) (sample : Fin count → law.Ω) :
    discrepancy p ((law.average hcount).draw sample) value =
      (∑ pos, discrepancy p (law.draw (sample pos)) value) / count := by
  change discrepancy p (fun idx => (∑ pos, law.draw (sample pos) idx) / (count : ℝ)) value = _
  simp only [discrepancy, div_mul_eq_mul_div, ← sum_div, sum_mul, sum_sub_distrib, sub_div,
    average_const hcount]
  rw [sum_comm]

theorem Law.average_variance (law : Law p a budget) (hcount : 0 < count) (value : J → ℝ) :
    ∑ sample, (law.average hcount).weight sample *
        (discrepancy p ((law.average hcount).draw sample) value) ^ 2 =
      (∑ out, law.weight out * (discrepancy p (law.draw out) value) ^ 2) / count := by
  let centered := fun out => discrepancy p (law.draw out) value
  change ∑ sample : Fin count → law.Ω, productWeight law.weight sample *
    (discrepancy p ((law.average hcount).draw sample) value) ^ 2 =
      (∑ out, law.weight out * (centered out) ^ 2) / count
  simp only [law.average_discrepancy hcount, div_pow, ← mul_div_assoc, ← sum_div]
  rw [law.prob.product_sum_sq centered (law.mean_discrepancy value), sq]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hcount.ne')

theorem Law.average_variance_le (law : Law p a budget) (hcount : 0 < count) (value : J → ℝ) :
    ∑ sample, (law.average hcount).weight sample *
        (discrepancy p ((law.average hcount).draw sample) value) ^ 2 ≤
      (∑ idx, p idx * (value idx) ^ 2) / count := by
  rw [law.average_variance hcount]
  exact div_le_div_of_nonneg_right
    ((law.discrepancy_sq_le value).trans (sub_le_self _ (sq_nonneg _))) (Nat.cast_nonneg _)

section Column

open scoped Matrix

variable {I K : Type*} {sign : J → ℝ}

def column (cost : ℝ) (sign p : J → ℝ) : J → ℝ :=
  fun idx => cost * p idx * sign idx

theorem support_column (cost : ℝ) (sign p : J → ℝ) :
    support (column cost sign p) ⊆ support p := by
  intro idx hmem
  simp only [support, mem_filter, mem_univ, true_and] at hmem ⊢
  intro hzero
  exact hmem (by simp [column, hzero])

theorem column_l1_le (hp : IsProb p) (cost : ℝ) (hsign : ∀ idx, |sign idx| ≤ 1) :
    ∑ idx, |column cost sign p idx| ≤ |cost| := by
  calc
    _ ≤ ∑ idx, |cost| * p idx := by
      apply sum_le_sum
      intro idx _
      rw [column, abs_mul, abs_mul, abs_of_nonneg (hp.nonneg idx)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hp.nonneg idx)) (hsign idx)
    _ = _ := by rw [← mul_sum, hp.total, mul_one]

def testRow (image : Matrix I J ℝ) (sign : J → ℝ) (row : I) : J → ℝ :=
  fun idx => sign idx * image row idx

def step (image : Matrix I J ℝ) (cost : ℝ) (sign p draw : J → ℝ) : I → ℝ :=
  image *ᵥ (column cost sign draw - column cost sign p)

theorem step_mul [Fintype K] (frame : Matrix I K ℝ) (generators : Matrix K J ℝ)
    (cost : ℝ) (sign p draw : J → ℝ) :
    step (frame * generators) cost sign p draw =
      frame *ᵥ (generators *ᵥ (column cost sign draw - column cost sign p)) :=
  (Matrix.mulVec_mulVec _ _ _).symm

theorem step_apply (image : Matrix I J ℝ) (cost : ℝ) (sign p draw : J → ℝ) (row : I) :
    step image cost sign p draw row = cost * discrepancy p draw (testRow image sign row) := by
  simp only [step, Matrix.mulVec_apply_eq_sum, Pi.sub_apply, column, discrepancy, testRow,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro idx _
  ring

theorem Law.step_zero (image : Matrix I J ℝ) (cost : ℝ) (sign : J → ℝ) (fixed : I)
    (law : Law p (testRow image sign fixed) budget) (out : law.Ω) :
    step image cost sign p (law.draw out) fixed = 0 := by
  rw [step_apply, discrepancy, law.preserve, sub_self, mul_zero]

theorem Law.mean_step (law : Law p a budget) (image : Matrix I J ℝ)
    (cost : ℝ) (sign : J → ℝ) (row : I) :
    ∑ out, law.weight out * step image cost sign p (law.draw out) row = 0 := by
  simp only [step_apply, mul_left_comm (law.weight _) cost, ← mul_sum, law.mean_discrepancy,
    mul_zero]

variable [Fintype I]

def energy (p : J → ℝ) (image : Matrix I J ℝ) : ℝ :=
  ∑ idx, p idx * ∑ row, (image row idx) ^ 2

theorem energy_nonneg (hp : IsProb p) (image : Matrix I J ℝ) : 0 ≤ energy p image :=
  sum_nonneg fun idx _ => mul_nonneg (hp.nonneg idx) (sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype J] [Fintype I] in
private theorem testRow_sq_le (image : Matrix I J ℝ) (hsign : ∀ idx, |sign idx| ≤ 1)
    (row : I) (idx : J) : (testRow image sign row idx) ^ 2 ≤ (image row idx) ^ 2 := by
  have hsq : (sign idx) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hsign idx) 2
  rw [testRow, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

theorem Law.average_step_sq_le (law : Law p a budget) (hp : IsProb p)
    (hcount : 0 < count) (image : Matrix I J ℝ) (cost : ℝ) (hsign : ∀ idx, |sign idx| ≤ 1) :
    ∑ sample, (law.average hcount).weight sample *
        (∑ row, (step image cost sign p ((law.average hcount).draw sample) row) ^ 2) ≤
      cost ^ 2 * energy p image / count := by
  simp only [step_apply, mul_pow, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ row, cost ^ 2 * ((∑ idx, p idx * (image row idx) ^ 2) / count) := by
      apply sum_le_sum
      intro row _
      simp only [mul_left_comm ((law.average hcount).weight _) (cost ^ 2), ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (law.average_variance_le hcount (testRow image sign row)).trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun idx _ =>
        mul_le_mul_of_nonneg_left (testRow_sq_le image hsign row idx) (hp.nonneg idx)
    _ = _ := by
      rw [← mul_sum, ← sum_div, sum_comm, mul_div_assoc]
      simp only [energy, mul_sum]

def drawCount (p : J → ℝ) (image : Matrix I J ℝ) (cost ε : ℝ) : ℕ :=
  1 + ⌈ε⁻¹ * cost ^ 2 * energy p image⌉₊

theorem drawCount_pos (p : J → ℝ) (image : Matrix I J ℝ) (cost ε : ℝ) :
    0 < drawCount p image cost ε :=
  Nat.add_pos_left Nat.one_pos _

theorem drawCount_le (hp : IsProb p) (image : Matrix I J ℝ) (cost : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (drawCount p image cost ε : ℝ) ≤ 2 + ε⁻¹ * cost ^ 2 * energy p image := by
  have hnonneg := mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg cost))
    (energy_nonneg hp image)
  rw [drawCount, Nat.cast_add, Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one hnonneg]

theorem drawCount_sufficient (p : J → ℝ) (image : Matrix I J ℝ) (cost : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    cost ^ 2 * energy p image / (drawCount p image cost ε : ℝ) ≤ ε := by
  have hpos : (0 : ℝ) < drawCount p image cost ε := Nat.cast_pos.mpr (drawCount_pos _ _ _ _)
  rw [div_le_iff₀ hpos, ← inv_mul_le_iff₀ hε, ← mul_assoc, drawCount, Nat.cast_add]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem exists_rounding (hp : IsProb p) (image : Matrix I J ℝ) (fixed : I)
    (cost : ℝ) (hsign : ∀ idx, |sign idx| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ law : Law p (testRow image sign fixed) (2 * drawCount p image cost ε),
      (∀ out, step image cost sign p (law.draw out) fixed = 0) ∧
      (∀ row, ∑ out, law.weight out * step image cost sign p (law.draw out) row = 0) ∧
      ∑ out, law.weight out * (∑ row, (step image cost sign p (law.draw out) row) ^ 2) ≤ ε := by
  obtain ⟨single⟩ := exists_twoPointLaw hp (testRow image sign fixed)
  have hcount := drawCount_pos p image cost ε
  let law := single.average hcount
  exact ⟨law, law.step_zero image cost sign fixed, law.mean_step image cost sign,
    (single.average_step_sq_le hp hcount image cost hsign).trans
      (drawCount_sufficient p image cost hε)⟩

end Column

end CubeRadius.Rounding
