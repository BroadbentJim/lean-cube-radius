module
public import CubeRadius.Budget
public import CubeRadius.Correlation
public import CubeRadius.Fourth
public import CubeRadius.Moments
public import CubeRadius.Realize

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real

namespace CubeRadius.Upper
open Scales

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def penalty (n : ℕ) (rows : Matrix κ ι ℝ) (weights : κ → ℝ) (sample : ι → ℝ) : ℝ :=
  R n * ((∑ i, sample i ^ 2) / n + θ n * Correlation.cost (a n) rows weights sample ^ 2)

abbrev normal (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

theorem group_estimates (hn : 2 ≤ n) (rows : Matrix κ ι ℝ)
    (scale : Matrix (Fin n) ι ℝ) (offset : Vec n) {weights : κ → ℝ}
    (hw : ∀ i, 0 ≤ weights i) (hsum : ∑ i, weights i = 1)
    {op : ℝ} (hop : ∀ vec, ∑ row, (rows *ᵥ vec) row ^ 2 ≤ op * ∑ i, vec i ^ 2) :
    let first := Correlation.groupError (a n) rows scale offset
    let second := Fourth.deviation scale
    let cost := penalty n rows weights
    Centered (normal ι) first ∧ Centered (normal ι) second ∧ Integrable cost (normal ι) ∧
    (∫ x, fsq (first x) ∂normal ι) + (∫ x, fsq (second x) ∂normal ι) +
      (∫ x, cost x ∂normal ι) ≤
      allowance n (Fintype.card ι) (fsq rows) (fsq scale) (∑ i, offset i ^ 2) op := by
  classical
  intro first second cost
  have ha := a_pos hn
  have hx := Correlation.error_entry ha.le rows scale offset
  have hx2 := Correlation.error_second_moment ha.le rows scale offset
  have hy2 := Fourth.integrable_fsq scale
  have hsq : Integrable (fun x : ι → ℝ => ∑ i, x i ^ 2) (normal ι) :=
    integrable_finsetSum _ fun i _ => Moments.integrable_coord_pow i 2
  obtain ⟨hc, hc'⟩ := Correlation.cost_second_moment ha rows hw hsum hop
  have hp := (hsq.div_const (n : ℝ)).add (hc.const_mul (θ n))
  refine ⟨⟨fun i j => (hx i j).1, fun i j => (hx i j).2, hx2.1⟩,
    ⟨Fourth.integrable_entry scale, Fourth.integral_entry scale, hy2⟩,
    hp.const_mul (R n), add_le_add (add_le_add hx2.2 (Fourth.integral_fsq_le scale)) ?_⟩
  unfold cost penalty
  rw [integral_const_mul, integral_add (hsq.div_const _) (hc.const_mul _), integral_div,
    integral_finsetSum _ fun i _ => Moments.integrable_coord_pow i 2, integral_const_mul]
  have he : (∑ i : ι, ∫ x : ι → ℝ, x i ^ 2 ∂normal ι) = Fintype.card ι := by
    simp [normal, Moments.integral_coord_sq]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' (θ_pos hn).le)) (R_pos hn).le

theorem Ready.draw (ready : Ready n) {I : Fin (q n) → Type} [∀ i, Fintype (I i)]
    (rows : ∀ i, Matrix κ (I i) ℝ) (scale : ∀ i, Matrix (Fin n) (I i) ℝ)
    (offset : Fin (q n) → Vec n) (bias : Matrix κ (Fin n) ℝ)
    {weights : κ → ℝ} (hw : ∀ i, 0 ≤ weights i) (hsum : ∑ i, weights i = 1)
    {op : Fin (q n) → ℝ} (hop : ∀ i, 0 ≤ op i) (hop' : (∑ i, op i) ≤ q n * β n + √(k n))
    (hoperator : ∀ i, ∀ vec, ∑ row, (rows i *ᵥ vec) row ^ 2 ≤ op i * ∑ j, vec j ^ 2)
    (hbias : fsq bias ≤ 2 * q n * β n)
    (hcount : (∑ i, (Fintype.card (I i) : ℝ)) ≤ n)
    (hdiag : ∀ i, fsq (rows i) ≤ h n * β n) (hmass : (∑ i, fsq (rows i)) ≤ k n)
    (htest : ∀ i, fsq (scale i) ≤ 1 / (h n : ℝ) ^ 2)
    (hf : (∑ i, (fsq (scale i) + ∑ j, offset i j ^ 2)) ≤ 10 * k n * L n ^ 2) :
    ∃ (p : ∀ i, I i → ℝ) (z : Fin (q n) → κ → ℝ),
      fsq ((∑ i, (vecMulVec (z i) (scale i *ᵥ p i + offset i) - rows i * (scale i)ᵀ)) - bias) +
      fsq (∑ i, (vecMulVec (scale i *ᵥ p i) (scale i *ᵥ p i) - scale i * (scale i)ᵀ)) +
      R n * ((∑ i, ∑ j, p i j ^ 2) / n +
        θ n * ∑ i, (∑ j, √(weights j) * |z i j|) ^ 2) ≤ 10004 * R n := by
  have hgroup := fun i => group_estimates ready.regime.dim (rows i) (scale i) (offset i)
    hw hsum (hoperator i)
  obtain ⟨p, hp⟩ := realize_joint (μ := fun i => normal (I i)) (fun i => (hgroup i).1)
    (fun i => (hgroup i).2.1) (fun i => (hgroup i).2.2.1) bias Finset.univ
  refine ⟨p, fun i => Correlation.groupCorrection (a n) (rows i) (p i), ?_⟩
  have htot := ready.total (fun i => Fintype.card (I i)) (fun i => fsq (rows i))
    (fun i => fsq (scale i)) (fun i => ∑ j, offset i j ^ 2) op hf hcount
    (fun _ => fsq_nonneg _) hdiag hmass (fun _ => fsq_nonneg _) htest
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) rfl hop hop'
  have h := hp.trans ((add_le_add hbias (Finset.sum_le_sum fun i _ => (hgroup i).2.2.2)).trans htot)
  unfold penalty at h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h
  exact h

end CubeRadius.Upper
end
