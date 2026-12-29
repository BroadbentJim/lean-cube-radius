module

public import CubeRadius.Partition
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace CubeRadius.Recombine

open Finset Matrix
open scoped MatrixOrder

variable {n q : ℕ} {Contacts Rows : Type*}
variable {reserved : Fin q ↪ Fin n} {groups : Fin q → Finset (Fin n)}

def E (reserved : Fin q ↪ Fin n) : Matrix (Fin n) (Fin q) ℝ :=
  Matrix.of fun idx block => (Pi.single (reserved block) 1 : Fin n → ℝ) idx

def P (groups : Fin q → Finset (Fin n)) (p : ∀ block, groups block → ℝ) :
    Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun block idx => if hidx : idx ∈ groups block then p block ⟨idx, hidx⟩ else 0

def Z (z : Fin q → Contacts → ℝ) : Matrix Contacts (Fin q) ℝ :=
  Matrix.of fun contact block => z block contact

def V (reserved : Fin q ↪ Fin n) (groups : Fin q → Finset (Fin n))
    (p : ∀ block, groups block → ℝ) (z : Fin q → Contacts → ℝ)
    (J : Matrix Contacts (Fin n) ℝ) : Matrix Contacts (Fin n) ℝ :=
  Z z * (P groups p + (E reserved)ᵀ) - J

abbrev groupCols (groups : Fin q → Finset (Fin n))
    (mat : Matrix Rows (Fin n) ℝ) (block : Fin q) : Matrix Rows (groups block) ℝ :=
  mat.submatrix id (fun idx : groups block => idx.val)

theorem E_eq_selector (reserved : Fin q ↪ Fin n) : E reserved = Partition.selector reserved := by
  ext idx block
  simp [E, Partition.selector, Pi.single_apply]

theorem E_orthonormal (reserved : Fin q ↪ Fin n) : (E reserved)ᵀ * E reserved = 1 := by
  rw [E_eq_selector, Partition.selector_orthonormal]

theorem mul_E (mat : Matrix Rows (Fin n) ℝ) (reserved : Fin q ↪ Fin n) :
    mat * E reserved = mat.submatrix id reserved := by
  rw [E_eq_selector, Partition.mul_selector]

theorem P_apply_mem (p : ∀ block, groups block → ℝ) (block : Fin q) (idx : groups block) :
    P groups p block idx.val = p block idx := by simp [P, idx.property]

theorem P_apply_notMem (p : ∀ block, groups block → ℝ) (block : Fin q)
    (idx : Fin n) (hidx : idx ∉ groups block) : P groups p block idx = 0 := by simp [P, hidx]

theorem P_mul_E (havoid : ∀ block other, reserved other ∉ groups block)
    (p : ∀ block, groups block → ℝ) : P groups p * E reserved = 0 := by
  rw [E_eq_selector]
  exact Partition.mul_selector_zero havoid _ (P_apply_notMem p)

theorem P_column (hcover : ∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block))
    (p : ∀ block, groups block → ℝ) (idx : Fin n) :
    ∃ block : Fin q, ∀ other, other ≠ block → P groups p other idx = 0 := by
  obtain ⟨block, _, hunique⟩ := hcover idx
  exact ⟨block, fun other hne =>
    P_apply_notMem p other idx fun hmem => hne (hunique other (mem_insert_of_mem hmem))⟩

theorem P_column_sparse
    (hcover : ∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block))
    (p : ∀ block, groups block → ℝ) (idx : Fin n) :
    (univ.filter fun block => P groups p block idx ≠ 0).card ≤ 1 := by
  obtain ⟨block, hsingle⟩ := P_column hcover p idx
  apply le_trans _ (card_singleton block).le
  apply card_le_card
  intro other hother
  exact mem_singleton.mpr (by_contra fun hne => (mem_filter.mp hother).2 (hsingle other hne))

private theorem sum_to_subtype (indices : Finset (Fin n)) (term : Fin n → ℝ)
    (hzero : ∀ idx ∉ indices, term idx = 0) :
    ∑ idx, term idx = ∑ idx : indices, term idx.val := by
  rw [← sum_subtype indices (fun _ => Iff.rfl) term]
  exact (sum_subset (subset_univ _) (fun idx _ hnot => hzero idx hnot)).symm

theorem fsq_P (groups : Fin q → Finset (Fin n)) (p : ∀ block, groups block → ℝ) :
    fsq (P groups p) = ∑ block, ∑ idx, p block idx ^ 2 := by
  apply sum_congr rfl
  intro block _
  rw [sum_to_subtype (groups block) _ (fun idx hnot => by simp [P_apply_notMem p block idx hnot])]
  simp only [P_apply_mem]

theorem sum_cover (hcover : ∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block))
    (havoid : ∀ block other, reserved other ∉ groups block) (term : Fin n → ℝ) :
    ∑ block, ((∑ idx : groups block, term idx.val) + term (reserved block)) =
      ∑ idx, term idx := by
  calc
    _ = ∑ block, ∑ idx, if idx ∈ insert (reserved block) (groups block) then term idx else 0 := by
      apply sum_congr rfl
      intro block _
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_insert (havoid block block),
        ← sum_subtype (groups block) (fun _ => Iff.rfl) term, add_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro idx _
      obtain ⟨block, hmem, hunique⟩ := hcover idx
      rw [sum_eq_single_of_mem block (mem_univ _), ite_eq_left hmem]
      intro other _ hne
      exact ite_eq_right (fun hin => hne (hunique other hin))

section Decomposition

variable (hcover : ∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block))
    (havoid : ∀ block other, reserved other ∉ groups block)

include hcover havoid

theorem sum_cross_gram (left : Matrix Contacts (Fin n) ℝ) (right : Matrix Rows (Fin n) ℝ) :
    (∑ block, groupCols groups left block * (groupCols groups right block)ᵀ) +
      left * E reserved * (right * E reserved)ᵀ = left * rightᵀ := by
  rw [mul_E, mul_E]
  ext row col
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, ← sum_add_distrib]
  exact sum_cover hcover havoid (fun idx => left row idx * right col idx)

theorem sum_gram_le {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) :
    (∑ block, groupCols groups G block * (groupCols groups G block)ᵀ) ≤ G * G := by
  have hsplit := sum_cross_gram hcover havoid G G
  rw [hG] at hsplit
  apply le_trans _ hsplit.le
  apply le_add_of_nonneg_right
  rw [Matrix.nonneg_iff_posSemidef, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

theorem sum_fsq_groups_add [Fintype Rows] (mat : Matrix Rows (Fin n) ℝ) :
    (∑ block, (fsq (groupCols groups mat block) + ∑ row, mat row (reserved block) ^ 2)) =
      fsq mat := by
  rw [← fsq_transpose mat]
  simp only [fsq, Matrix.transpose_apply]
  apply Eq.trans _ (sum_cover hcover havoid (fun idx => ∑ row, mat row idx ^ 2))
  apply sum_congr rfl
  intro block _
  rw [sum_comm]
  rfl

theorem sum_fsq_groups_le [Fintype Rows] (mat : Matrix Rows (Fin n) ℝ) :
    ∑ block, fsq (groupCols groups mat block) ≤ fsq mat := by
  apply le_trans _ (sum_fsq_groups_add hcover havoid mat).le
  exact sum_le_sum fun _ _ => le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end Decomposition

theorem fsq_Z [Fintype Contacts] (z : Fin q → Contacts → ℝ) :
    fsq (Z z) = ∑ block, ∑ idx, z block idx ^ 2 := by
  rw [fsq, sum_comm]
  rfl

theorem P_mul_transpose (groups : Fin q → Finset (Fin n)) (p : ∀ block, groups block → ℝ)
    (mat : Matrix Rows (Fin n) ℝ) (block : Fin q) (row : Rows) :
    (P groups p * matᵀ) block row = (groupCols groups mat block *ᵥ p block) row := by
  rw [Matrix.mul_apply, sum_to_subtype (groups block) _ (fun idx hnot => by
    rw [P_apply_notMem p block idx hnot, zero_mul]), Matrix.mulVec_apply_eq_sum]
  apply sum_congr rfl
  intro idx _
  rw [P_apply_mem, Matrix.transpose_apply, mul_comm]
  rfl

theorem mul_P_transpose (groups : Fin q → Finset (Fin n)) (p : ∀ block, groups block → ℝ)
    (mat : Matrix Rows (Fin n) ℝ) (row : Rows) (block : Fin q) :
    (mat * (P groups p)ᵀ) row block = (groupCols groups mat block *ᵥ p block) row := by
  rw [← P_mul_transpose, ← Matrix.transpose_apply (M := mat * _), Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem P_mul_G (groups : Fin q → Finset (Fin n)) (p : ∀ block, groups block → ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (block : Fin q) (idx : Fin n) :
    (P groups p * G) block idx = (groupCols groups G block *ᵥ p block) idx := by
  rw [← P_mul_transpose, hG]

theorem E_transpose_mul_G (reserved : Fin q ↪ Fin n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (block : Fin q) (idx : Fin n) :
    ((E reserved)ᵀ * G) block idx = G.col (reserved block) idx := by
  have heq : (E reserved)ᵀ * G = (G * E reserved)ᵀ := by rw [Matrix.transpose_mul, hG]
  rw [heq, mul_E]
  rfl

theorem correction_mul_G (reserved : Fin q ↪ Fin n) (groups : Fin q → Finset (Fin n))
    (p : ∀ block, groups block → ℝ) (z : Fin q → Contacts → ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) :
    Z z * (P groups p + (E reserved)ᵀ) * G =
      ∑ block, vecMulVec (z block)
        (groupCols groups G block *ᵥ p block + G.col (reserved block)) := by
  rw [Matrix.mul_assoc, Matrix.add_mul]
  ext row idx
  rw [Matrix.sum_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro block _
  rw [Matrix.add_apply, P_mul_G groups p hG, E_transpose_mul_G reserved hG]
  rfl

theorem V_mul_G
    (hcover : ∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block))
    (havoid : ∀ block other, reserved other ∉ groups block)
    (p : ∀ block, groups block → ℝ) (z : Fin q → Contacts → ℝ)
    (J : Matrix Contacts (Fin n) ℝ) {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) :
    V reserved groups p z J * G =
      (∑ block, (vecMulVec (z block) (groupCols groups G block *ᵥ p block +
          G.col (reserved block)) -
        groupCols groups J block * (groupCols groups G block)ᵀ)) -
      J * E reserved * (E reserved)ᵀ * G := by
  have hsplit := sum_cross_gram hcover havoid J G
  rw [Matrix.transpose_mul, hG, ← Matrix.mul_assoc] at hsplit
  rw [V, Matrix.sub_mul, correction_mul_G reserved groups p z hG, ← hsplit,
    sum_sub_distrib, sub_add_eq_sub_sub]

theorem gram_error (groups : Fin q → Finset (Fin n)) (p : ∀ block, groups block → ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) :
    G * (P groups p)ᵀ * P groups p * G -
        (∑ block, groupCols groups G block * (groupCols groups G block)ᵀ) =
      ∑ block, (vecMulVec (groupCols groups G block *ᵥ p block)
          (groupCols groups G block *ᵥ p block) -
        groupCols groups G block * (groupCols groups G block)ᵀ) := by
  rw [sum_sub_distrib, Matrix.mul_assoc]
  congr 1
  ext row idx
  rw [Matrix.mul_apply, Matrix.sum_apply]
  apply sum_congr rfl
  intro block _
  rw [mul_P_transpose, P_mul_G groups p hG, vecMulVec_apply]

section Bounds

variable {β : ℝ} {h : ℕ}

theorem sum_card_le
    (hcover : ∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block))
    (havoid : ∀ block other, reserved other ∉ groups block) :
    (∑ block, ((groups block).card : ℝ)) ≤ n := by
  have heq := sum_cover hcover havoid (fun _ => 1)
  simp only [sum_const, card_univ, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sum_add_distrib] at heq
  exact (le_add_of_nonneg_right (Nat.cast_nonneg q)).trans heq.le

theorem fsq_groupCols [Fintype Rows] (groups : Fin q → Finset (Fin n))
    (mat : Matrix Rows (Fin n) ℝ) (block : Fin q) :
    fsq (groupCols groups mat block) = ∑ idx : groups block, ∑ row, mat row idx.val ^ 2 := by
  rw [fsq, sum_comm]
  rfl

theorem fsq_groupCols_le [Fintype Rows] (mat : Matrix Rows (Fin n) ℝ)
    (block : Fin q) (hsize : (groups block).card ≤ h) (hbeta : 0 ≤ β)
    (hdiag : ∀ idx ∈ groups block, ∑ row, mat row idx ^ 2 ≤ β) :
    fsq (groupCols groups mat block) ≤ h * β := by
  rw [fsq_groupCols]
  calc
    _ ≤ ∑ _idx : groups block, β := sum_le_sum fun idx _ => hdiag idx.val idx.property
    _ = (groups block).card * β := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) hbeta

theorem fsq_Jg_le [Fintype Contacts] (J : Matrix Contacts (Fin n) ℝ)
    (hsize : ∀ block, (groups block).card ≤ h) (hbeta : 0 ≤ β)
    (hdiag : ∀ idx, ∑ row, J row idx ^ 2 ≤ β) (block : Fin q) :
    fsq (groupCols groups J block) ≤ h * β :=
  fsq_groupCols_le J block (hsize block) hbeta (fun idx _ => hdiag idx)

theorem fsq_Gg_le (G : Matrix (Fin n) (Fin n) ℝ) (hpos : 0 < h)
    (hsize : ∀ block, (groups block).card ≤ h)
    (hlight : ∀ block idx, idx ∈ groups block → ∑ row, G row idx ^ 2 ≤ ((h : ℝ) ^ 3)⁻¹)
    (block : Fin q) :
    fsq (groupCols groups G block) ≤ 1 / (h : ℝ) ^ 2 := by
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr hpos
  apply (fsq_groupCols_le G block (hsize block) (inv_nonneg.mpr (pow_nonneg hh.le 3))
    (hlight block)).trans
  exact le_of_eq (by field_simp)

theorem fsq_mul_E_le [Fintype Contacts] (reserved : Fin q ↪ Fin n)
    (J : Matrix Contacts (Fin n) ℝ) (hdiag : ∀ idx, ∑ row, J row idx ^ 2 ≤ β) :
    fsq (J * E reserved) ≤ q * β := by
  rw [mul_E, fsq, sum_comm]
  apply le_trans (b := ∑ _ : Fin q, β)
  · exact sum_le_sum fun block _ => hdiag (reserved block)
  · simp

theorem fsq_mul_G_le [Fintype Rows] (mat : Matrix Rows (Fin n) ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (hbound : G * G ≤ (2 : ℝ) • 1) :
    fsq (mat * G) ≤ 2 * fsq mat := by
  have htrace := ((Matrix.le_iff.mp hbound).mul_mul_conjTranspose_same mat).trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg] at htrace
  rw [fsq_eq_trace, fsq_eq_trace, Matrix.transpose_mul, hG, ← Matrix.mul_assoc,
    Matrix.mul_assoc mat G G]
  exact htrace

theorem fsq_reserved_le [Fintype Contacts] (reserved : Fin q ↪ Fin n)
    (J : Matrix Contacts (Fin n) ℝ) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hbound : G * G ≤ (2 : ℝ) • 1)
    (hdiag : ∀ idx, ∑ row, J row idx ^ 2 ≤ β) :
    fsq (J * E reserved * (E reserved)ᵀ * G) ≤ 2 * q * β := by
  apply (fsq_mul_G_le _ hG hbound).trans
  have hiso : (E reserved)ᵀ * ((E reserved)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose, E_orthonormal]
  rw [fsq_mul_of_mul_transpose_eq_one _ hiso, mul_assoc]
  exact mul_le_mul_of_nonneg_left (fsq_mul_E_le reserved J hdiag) zero_le_two

end Bounds

end CubeRadius.Recombine
