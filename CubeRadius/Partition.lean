module

public import CubeRadius.MatrixBasics
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace CubeRadius.Partition

open Finset Matrix

variable {Index : Type*} [Fintype Index] {count slots : ℕ}

def fiber (label : Index → Fin count) (block : Fin count) : Finset Index :=
  univ.filter fun idx => label idx = block

theorem mem_fiber {label : Index → Fin count} {block : Fin count} {idx : Index} :
    idx ∈ fiber label block ↔ label idx = block := by simp [fiber]

def cyclic (hcount : 0 < count) (idx : Index) : Fin count :=
  ⟨(Fintype.equivFin Index idx).val % count, Nat.mod_lt _ hcount⟩

theorem cyclic_card (hcount : 0 < count) (hslots : Fintype.card Index ≤ count * slots)
    (block : Fin count) : (fiber (cyclic (Index := Index) hcount) block).card ≤ slots := by
  let num := fun idx : Index => (Fintype.equivFin Index idx).val
  let place := fun idx => num idx / count
  have hplace (idx : Index) : place idx ∈ range slots := by
    rw [mem_range, show place idx = num idx / count from rfl, Nat.div_lt_iff_lt_mul hcount,
      Nat.mul_comm]
    exact (Fintype.equivFin Index idx).isLt.trans_le hslots
  have hsplit (idx : Index) (hidx : idx ∈ fiber (cyclic hcount) block) :
      block.val + count * place idx = num idx := by
    rw [← mem_fiber.mp hidx]
    exact Nat.mod_add_div _ _
  have hinj : Set.InjOn place ↑(fiber (cyclic (Index := Index) hcount) block) := by
    intro left hleft right hright heq
    apply (Fintype.equivFin Index).injective
    apply Fin.ext
    exact (hsplit left hleft).symm.trans (by rw [heq, hsplit right hright])
  rw [← card_range slots]
  exact card_le_card_of_injOn place (fun idx _ => hplace idx) hinj

theorem fiber_card_comp (label : Index → Fin count) (perm : Equiv.Perm Index)
    (block : Fin count) : (fiber (label ∘ perm) block).card = (fiber label block).card := by
  unfold fiber
  rw [card_filter, card_filter]
  exact Equiv.sum_comp perm (fun idx => if label idx = block then (1 : ℕ) else 0)

variable [DecidableEq Index]

def collision (label : Index → Fin count) (left right : Index) : ℝ :=
  if left ≠ right ∧ label left = label right then 1 else 0

theorem collision_sum (label : Index → Fin count) (left : Index) :
    ∑ right, collision label left right =
      (((fiber label (label left)).card - 1 : ℕ) : ℝ) := by
  have hmem : left ∈ fiber label (label left) := mem_fiber.mpr rfl
  have heq : (univ.filter fun right => left ≠ right ∧ label left = label right) =
      (fiber label (label left)).erase left := by
    ext right
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_fiber, ne_comm, eq_comm]
  rw [← card_erase_of_mem hmem, ← heq, natCast_card_filter]
  rfl

theorem cyclic_collisions (hcount : 0 < count) (perm : Equiv.Perm Index) (left : Index) :
    (count : ℝ) * (∑ right, collision (cyclic hcount ∘ perm) left right) ≤
      ((Fintype.card Index - 1 : ℕ) : ℝ) := by
  let rest := Fintype.card Index - 1
  have hslots : Fintype.card Index ≤ count * (rest / count + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hsplit := Nat.mod_add_div rest count
    have hmod := Nat.mod_lt rest hcount
    unfold rest at *
    omega
  rw [collision_sum, fiber_card_comp, ← Nat.cast_mul, Nat.cast_le]
  apply le_trans _ (Nat.mul_div_le rest count)
  apply Nat.mul_le_mul_left
  exact Nat.sub_le_iff_le_add.mpr (cyclic_card hcount hslots _)

private theorem collision_symmetry (label : Index → Fin count) {left right other : Index}
    (hne : left ≠ right) (hother : left ≠ other) :
    ∑ perm : Equiv.Perm Index, collision (label ∘ perm) left right =
      ∑ perm : Equiv.Perm Index, collision (label ∘ perm) left other := by
  let swap := Equiv.swap right other
  have heq := Equiv.sum_comp (Equiv.mulRight swap)
    (fun perm : Equiv.Perm Index => collision (label ∘ perm) left right)
  rw [← heq]
  apply sum_congr rfl
  intro perm _
  simp [collision, hne, hother, swap,
    Equiv.swap_apply_of_ne_of_ne hne hother]

theorem collision_bound (hcount : 0 < count) (left right : Index) :
    (count : ℝ) * (∑ perm : Equiv.Perm Index,
      collision (cyclic hcount ∘ perm) left right) ≤ Fintype.card (Equiv.Perm Index) := by
  by_cases heq : left = right
  · simp [heq, collision]
  let label := cyclic (Index := Index) hcount
  let rest := Fintype.card Index - 1
  have hrest : (0 : ℝ) < rest := by
    have htwo : 1 < Fintype.card Index := Fintype.one_lt_card_iff.mpr ⟨left, right, heq⟩
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt htwo)
  have heqsum : (rest : ℝ) * (∑ perm : Equiv.Perm Index, collision (label ∘ perm) left right) =
      ∑ perm : Equiv.Perm Index, ∑ other, collision (label ∘ perm) left other := by
    rw [sum_comm, ← sum_erase_add _ _ (mem_univ left)]
    simp only [show ∀ perm : Equiv.Perm Index, collision (label ∘ perm) left left = 0 by
      intro perm; simp [collision], sum_const_zero, add_zero]
    have hcard : (univ.erase left).card = rest := by simp [rest]
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun other hother =>
      collision_symmetry label heq (mem_erase.mp hother).1.symm
  apply le_of_mul_le_mul_left _ hrest
  rw [mul_left_comm, heqsum, mul_sum, mul_comm (rest : ℝ)]
  apply (sum_le_sum fun perm _ => cyclic_collisions hcount perm left).trans
  simp [rest]

def offBlock (label : Index → Fin count) (block : Fin count) (gram : Matrix Index Index ℝ) :
    Matrix Index Index ℝ :=
  Matrix.of fun left right =>
    if label left = block then collision label left right * gram left right else 0

omit [Fintype Index] in
theorem offBlock_entry (label : Index → Fin count) (gram : Matrix Index Index ℝ)
    (left right : Index) :
    ∑ block, offBlock label block gram left right ^ 2 =
      collision label left right * gram left right ^ 2 := by
  rw [sum_eq_single_of_mem (label left) (mem_univ _)]
  · unfold offBlock collision
    simp only [Matrix.of_apply, ↓reduceIte]
    split <;> simp
  · intro block _ hne
    simp [offBlock, Ne.symm hne]

theorem offBlock_total (label : Index → Fin count) (gram : Matrix Index Index ℝ) :
    ∑ block, fsq (offBlock label block gram) =
      ∑ left, ∑ right, collision label left right * gram left right ^ 2 := by
  unfold fsq
  rw [sum_comm]
  apply sum_congr rfl
  intro left _
  rw [sum_comm]
  simp only [offBlock_entry]

theorem sum_perms_le (hcount : 0 < count) (gram : Matrix Index Index ℝ) :
    ∑ perm : Equiv.Perm Index, (count : ℝ) *
        ∑ block, fsq (offBlock (cyclic hcount ∘ perm) block gram) ≤
      ∑ _perm : Equiv.Perm Index, fsq gram := by
  simp only [offBlock_total, mul_sum]
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, fsq, mul_sum]
  apply sum_le_sum
  intro left _
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro right _
  simp only [← mul_assoc, ← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (collision_bound hcount left right) (sq_nonneg _)

theorem exists_perm_le (hcount : 0 < count) (gram : Matrix Index Index ℝ) :
    ∃ perm : Equiv.Perm Index,
      (count : ℝ) * (∑ block, fsq (offBlock (cyclic hcount ∘ perm) block gram)) ≤ fsq gram := by
  obtain ⟨perm, _, hle⟩ := exists_le_of_sum_le univ_nonempty (sum_perms_le hcount gram)
  exact ⟨perm, hle⟩

theorem exists_partition (hcount : 0 < count) (hslots : Fintype.card Index ≤ count * slots)
    (gram : Matrix Index Index ℝ) :
    ∃ label : Index → Fin count, (∀ block, (fiber label block).card ≤ slots) ∧
      ∑ block, Real.sqrt (fsq (offBlock label block gram)) ≤ Real.sqrt (fsq gram) := by
  obtain ⟨perm, hle⟩ := exists_perm_le hcount gram
  let label := cyclic hcount ∘ perm
  refine ⟨label, fun block => ?_, Real.le_sqrt_of_sq_le (le_trans ?_ hle)⟩
  · rw [fiber_card_comp]
    exact cyclic_card hcount hslots block
  · have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin count => (1 : ℝ))
      (fun block => Real.sqrt (fsq (offBlock label block gram)))
    simpa [Real.sq_sqrt (fsq_nonneg _)] using hcs

section Operators

variable {Rows : Type*} [Fintype Rows] {beta budget : ℝ}

omit [DecidableEq Index] in
theorem quadratic_le (mat : Matrix Index Index ℝ) (vec : Index → ℝ) :
    vec ⬝ᵥ (mat *ᵥ vec) ≤ Real.sqrt (fsq mat) * ∑ idx, vec idx ^ 2 := by
  have heq : vec ⬝ᵥ (mat *ᵥ vec) = (mat * (vecMulVec vec vec)ᵀ).trace := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, mul_sum, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, vecMulVec_apply]
    apply sum_congr rfl
    intro left _
    apply sum_congr rfl
    intro right _
    ring
  rw [heq]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [mul_pow, Real.sq_sqrt (fsq_nonneg _), sq (∑ idx, vec idx ^ 2), ← fsq_vecMulVec]
  exact trace_mul_transpose_sq_le _ _

omit [DecidableEq Index] in
theorem gram_energy (mat : Matrix Rows Index ℝ) (vec : Index → ℝ) :
    ∑ row, (mat *ᵥ vec) row ^ 2 = vec ⬝ᵥ ((matᵀ * mat) *ᵥ vec) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

theorem energy_of_gram_split (mat : Matrix Rows Index ℝ) (diag : Index → ℝ)
    (off : Matrix Index Index ℝ) (heq : matᵀ * mat = diagonal diag + off)
    (hdiag : ∀ idx, diag idx ≤ beta) (vec : Index → ℝ) :
    ∑ row, (mat *ᵥ vec) row ^ 2 ≤
      (beta + Real.sqrt (fsq off)) * ∑ idx, vec idx ^ 2 := by
  rw [gram_energy, heq, Matrix.add_mulVec, dotProduct_add, add_mul]
  refine add_le_add ?_ (quadratic_le off vec)
  rw [dotProduct, mul_sum]
  apply sum_le_sum
  intro idx _
  rw [Matrix.mulVec_diagonal, mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_right (hdiag idx) (sq_nonneg _)

def columns (mat : Matrix Rows Index ℝ) (indices : Finset Index) : Matrix Rows indices ℝ :=
  mat.submatrix id Subtype.val

theorem block_gram (mat : Matrix Rows Index ℝ) (label : Index → Fin count) (block : Fin count) :
    let part := columns mat (fiber label block)
    partᵀ * part = diagonal (fun idx => (matᵀ * mat) idx.val idx.val) +
      (offBlock label block (matᵀ * mat)).submatrix Subtype.val Subtype.val := by
  dsimp only
  ext left right
  change (matᵀ * mat) left.val right.val =
    diagonal _ left right + offBlock label block (matᵀ * mat) left.val right.val
  have hleft := mem_fiber.mp left.property
  have hright := mem_fiber.mp right.property
  by_cases heq : left = right
  · subst right
    simp [offBlock, collision]
  · have hne : left.val ≠ right.val := fun hval => heq (Subtype.ext hval)
    simp [offBlock, collision, diagonal_apply_ne _ heq, hleft, hright, hne]

def blockBound (mat : Matrix Rows Index ℝ) (beta : ℝ) (label : Index → Fin count)
    (block : Fin count) : ℝ :=
  beta + Real.sqrt (fsq (offBlock label block (matᵀ * mat)))

theorem block_bound (mat : Matrix Rows Index ℝ) (hdiag : ∀ idx, (matᵀ * mat) idx idx ≤ beta)
    (label : Index → Fin count) (block : Fin count) (vec : fiber label block → ℝ) :
    ∑ row, (columns mat (fiber label block) *ᵥ vec) row ^ 2 ≤
      blockBound mat beta label block * ∑ idx, vec idx ^ 2 := by
  apply (energy_of_gram_split _ _ _ (block_gram mat label block)
    (fun idx => hdiag idx.val) vec).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact add_le_add le_rfl (Real.sqrt_le_sqrt
    (fsq_submatrix_le _ Subtype.val_injective Subtype.val_injective))

omit [DecidableEq Index] in
theorem gram_fsq_le (mat : Matrix Rows Index ℝ)
    (hcontract : ∀ vec : Index → ℝ, ∑ row, (mat *ᵥ vec) row ^ 2 ≤ ∑ idx, vec idx ^ 2) :
    fsq (matᵀ * mat) ≤ fsq mat := by
  have hswap : fsq (matᵀ * mat) = fsq (mat * matᵀ) := by
    rw [fsq_eq_trace, fsq_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ mat,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hswap, fsq, sum_comm, fsq]
  exact sum_le_sum fun row _ => hcontract (mat row)

theorem exists_blocks_of_gram (hcount : 0 < count) (hslots : Fintype.card Index ≤ count * slots)
    (mat : Matrix Rows Index ℝ) (hdiag : ∀ idx, (matᵀ * mat) idx idx ≤ beta)
    (hgram : fsq (matᵀ * mat) ≤ budget) :
    ∃ (label : Index → Fin count) (bound : Fin count → ℝ),
      (∀ block, (fiber label block).card ≤ slots) ∧
      (∀ block, beta ≤ bound block) ∧
      (∑ block, bound block) ≤ count * beta + Real.sqrt budget ∧
      ∀ block, ∀ vec : fiber label block → ℝ,
        ∑ row, (columns mat (fiber label block) *ᵥ vec) row ^ 2 ≤
          bound block * ∑ idx, vec idx ^ 2 := by
  obtain ⟨label, hsize, hsum⟩ := exists_partition hcount hslots (matᵀ * mat)
  refine ⟨label, blockBound mat beta label, hsize,
    fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_, block_bound mat hdiag label⟩
  simp only [blockBound, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add le_rfl (hsum.trans (Real.sqrt_le_sqrt hgram))

end Operators

section Reserved

variable {Rows : Type*} [Fintype Rows] {beta budget : ℝ}

structure Groups (reserved : Finset Index) (count slots : ℕ) where
  group : Fin count → Finset Index
  size : ∀ block, (group block).card ≤ slots
  disjoint : Pairwise fun left right => Disjoint (group left) (group right)
  cover : univ.biUnion group = reservedᶜ

variable {reserved : Finset Index}

theorem Groups.avoids (groups : Groups reserved count slots) (block : Fin count)
    {idx : Index} (hidx : idx ∈ groups.group block) : idx ∉ reserved := by
  apply mem_compl.mp
  rw [← groups.cover]
  exact mem_biUnion.mpr ⟨block, mem_univ _, hidx⟩

theorem Groups.unique_block (groups : Groups reserved count slots)
    {idx : Index} (hidx : idx ∉ reserved) : ∃! block, idx ∈ groups.group block := by
  have hcover := mem_compl.mpr hidx
  rw [← groups.cover] at hcover
  obtain ⟨block, _, hmem⟩ := mem_biUnion.mp hcover
  refine ⟨block, hmem, fun other hother => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (groups.disjoint hne) hother hmem

def embed (remaining : Finset Index) : remaining ↪ Index :=
  ⟨Subtype.val, Subtype.val_injective⟩

def liftGroups (reserved : Finset Index) (label : ↥(reservedᶜ : Finset Index) → Fin count)
    (hsize : ∀ block, (fiber label block).card ≤ slots) : Groups reserved count slots := by
  refine {
    group := fun block => (fiber label block).map (embed reservedᶜ)
    size := fun block => by rw [card_map]; exact hsize block
    disjoint := ?_
    cover := ?_ }
  · intro left right hne
    apply Finset.disjoint_left.mpr
    intro idx hleft hright
    obtain ⟨src, hsrc, rfl⟩ := mem_map.mp hleft
    obtain ⟨dst, hdst, heq⟩ := mem_map.mp hright
    have hsame := (embed reservedᶜ).injective heq
    subst dst
    exact hne ((mem_fiber.mp hsrc).symm.trans (mem_fiber.mp hdst))
  · ext idx
    constructor
    · intro hidx
      obtain ⟨block, _, hmem⟩ := mem_biUnion.mp hidx
      obtain ⟨src, _, rfl⟩ := mem_map.mp hmem
      exact src.property
    · intro hidx
      let src : ↥(reservedᶜ : Finset Index) := ⟨idx, hidx⟩
      exact mem_biUnion.mpr ⟨label src, mem_univ _,
        mem_map.mpr ⟨src, mem_fiber.mpr rfl, rfl⟩⟩

omit [Fintype Index] [DecidableEq Index] in
theorem columns_map_bound (mat : Matrix Rows Index ℝ) (remaining : Finset Index)
    (indices : Finset remaining) {bound : ℝ}
    (hle : ∀ vec : indices → ℝ,
      ∑ row, (columns (columns mat remaining) indices *ᵥ vec) row ^ 2 ≤
        bound * ∑ idx, vec idx ^ 2)
    (vec : indices.map (embed remaining) → ℝ) :
    ∑ row, (columns mat (indices.map (embed remaining)) *ᵥ vec) row ^ 2 ≤
      bound * ∑ idx, vec idx ^ 2 := by
  let equiv := Finset.equivMap (embed remaining) indices
  have heq : columns mat (indices.map (embed remaining)) *ᵥ vec =
      columns (columns mat remaining) indices *ᵥ (vec ∘ equiv) := by
    funext row
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    exact (Equiv.sum_comp equiv
      (fun idx => columns mat (indices.map (embed remaining)) row idx * vec idx)).symm
  rw [heq, ← Equiv.sum_comp equiv (fun idx => vec idx ^ 2)]
  exact hle _

structure Bound (groups : Groups reserved count slots) (mat : Matrix Rows Index ℝ)
    (beta budget : ℝ) where
  value : Fin count → ℝ
  lower : ∀ block, beta ≤ value block
  total : ∑ block, value block ≤ count * beta + Real.sqrt budget
  operator : ∀ block, ∀ vec : groups.group block → ℝ,
    ∑ row, (columns mat (groups.group block) *ᵥ vec) row ^ 2 ≤
      value block * ∑ idx, vec idx ^ 2

theorem exists_groups_of_gram (reserved : Finset Index) (hcount : 0 < count)
    (hslots : Fintype.card Index - reserved.card ≤ count * slots)
    (mat : Matrix Rows Index ℝ)
    (hdiag : ∀ idx ∉ reserved, ∑ row, mat row idx ^ 2 ≤ beta)
    (hgram : fsq (matᵀ * mat) ≤ budget) :
    ∃ groups : Groups reserved count slots, Nonempty (Bound groups mat beta budget) := by
  let remaining : Finset Index := reservedᶜ
  have hsize : Fintype.card remaining ≤ count * slots := by
    simpa [remaining] using hslots
  let part := columns mat remaining
  have heq : partᵀ * part = (matᵀ * mat).submatrix Subtype.val Subtype.val := by
    ext left right
    rfl
  have hd (idx : remaining) : (partᵀ * part) idx idx ≤ beta := by
    rw [heq, Matrix.submatrix_apply, Matrix.mul_apply]
    simpa only [Matrix.transpose_apply, sq] using hdiag idx.val (mem_compl.mp idx.property)
  have hpart : fsq (partᵀ * part) ≤ budget := by
    rw [heq]
    exact (fsq_submatrix_le _ Subtype.val_injective Subtype.val_injective).trans hgram
  obtain ⟨label, value, hcard, hlower, htotal, hop⟩ :=
    exists_blocks_of_gram hcount hsize part hd hpart
  exact ⟨liftGroups reserved label hcard, ⟨⟨value, hlower, htotal,
    fun block => columns_map_bound mat remaining (fiber label block) (hop block)⟩⟩⟩

theorem exists_groups (reserved : Finset Index) (hcount : 0 < count)
    (hslots : Fintype.card Index - reserved.card ≤ count * slots)
    (mat : Matrix Rows Index ℝ)
    (hdiag : ∀ idx, ∑ row, mat row idx ^ 2 ≤ beta)
    (hcontract : ∀ vec : Index → ℝ, ∑ row, (mat *ᵥ vec) row ^ 2 ≤ ∑ idx, vec idx ^ 2)
    (hnorm : fsq mat ≤ budget) :
    ∃ groups : Groups reserved count slots, Nonempty (Bound groups mat beta budget) :=
  exists_groups_of_gram reserved hcount hslots mat (fun idx _ => hdiag idx)
    ((gram_fsq_le mat hcontract).trans hnorm)

end Reserved

section Selection

variable {Width Rows : Type*} [Fintype Width] [Fintype Rows] {n q h : ℕ}

omit [DecidableEq Index] in
theorem exists_reservation (capacity : count ≤ Fintype.card Index)
    (cover : Fintype.card Index ≤ count * (slots + 1))
    (ellipsoid : Matrix Width Index ℝ)
    (hsmall : fsq ellipsoid * (slots : ℝ) ^ 3 ≤ count) :
    ∃ chosen : Finset Index, chosen.card = count ∧
      ∀ idx ∉ chosen, ∑ row, ellipsoid row idx ^ 2 ≤ ((slots : ℝ) ^ 3)⁻¹ := by
  classical
  let heavy := univ.filter fun idx => ((slots : ℝ) ^ 3)⁻¹ < ∑ row, ellipsoid row idx ^ 2
  have hcard : heavy.card ≤ count := by
    by_cases hzero : slots = 0
    · exact (card_le_univ _).trans (by simpa [hzero] using cover)
    have hpos : 0 < (slots : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) _
    rw [← Nat.cast_le (α := ℝ)]
    apply le_of_mul_le_mul_right _ (inv_pos.mpr hpos)
    calc
      _ = ∑ _idx ∈ heavy, ((slots : ℝ) ^ 3)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ idx ∈ heavy, ∑ row, ellipsoid row idx ^ 2 :=
        sum_le_sum fun _ hmem => (mem_filter.mp hmem).2.le
      _ ≤ fsq ellipsoid := by
        rw [← fsq_transpose, fsq]
        simp only [Matrix.transpose_apply]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by rw [← div_eq_mul_inv, le_div_iff₀ hpos]; exact hsmall
  obtain ⟨chosen, hsub, _, hsize⟩ := exists_subsuperset_card_eq (subset_univ heavy)
    hcard (by simpa using capacity)
  exact ⟨chosen, hsize, fun idx hnot => le_of_not_gt fun hgt =>
    hnot (hsub (mem_filter.mpr ⟨mem_univ idx, hgt⟩))⟩

omit [DecidableEq Index] [Fintype Index] in
theorem enumerate (chosen : Finset Index) (hsize : chosen.card = count) :
    ∃ reserved : Fin count ↪ Index, ∀ idx, idx ∈ chosen ↔ ∃ block, reserved block = idx := by
  let equiv : Fin count ≃ chosen := (Fintype.equivFinOfCardEq (by simpa using hsize)).symm
  refine ⟨equiv.toEmbedding.trans (embed chosen), fun idx => ⟨fun hidx => ?_, ?_⟩⟩
  · obtain ⟨block, heq⟩ := equiv.surjective ⟨idx, hidx⟩
    exact ⟨block, congrArg Subtype.val heq⟩
  · rintro ⟨block, rfl⟩
    exact (equiv block).property

theorem Groups.with_reserved {chosen : Finset Index} (groups : Groups chosen count slots)
    (reserved : Fin count ↪ Index) (hrange : ∀ idx, idx ∈ chosen ↔ ∃ block, reserved block = idx) :
    (∀ idx : Index, ∃! block, idx ∈ insert (reserved block) (groups.group block)) ∧
      ∀ block other, reserved other ∉ groups.group block := by
  have hmem (block : Fin count) : reserved block ∈ chosen :=
    (hrange _).mpr ⟨block, rfl⟩
  have havoid (block other : Fin count) : reserved other ∉ groups.group block :=
    fun hin => groups.avoids block hin (hmem other)
  refine ⟨fun idx => ?_, havoid⟩
  by_cases hidx : idx ∈ chosen
  · obtain ⟨block, rfl⟩ := (hrange idx).mp hidx
    refine ⟨block, mem_insert_self _ _, fun other hin => ?_⟩
    exact reserved.injective ((mem_insert.mp hin).resolve_right (havoid other block)).symm
  · obtain ⟨block, hblock, hunique⟩ := groups.unique_block hidx
    refine ⟨block, mem_insert_of_mem hblock, fun other hin => ?_⟩
    exact hunique other ((mem_insert.mp hin).resolve_left (ne_of_mem_of_not_mem (hmem other) hidx).symm)

theorem exists_reserved_partition {β k : ℝ} (hq : 0 < q) (hqn : q ≤ n)
    (hcover : n ≤ q * (h + 1)) (G : Matrix Width (Fin n) ℝ) (J : Matrix Rows (Fin n) ℝ)
    (hG : fsq G * (h : ℝ) ^ 3 ≤ q)
    (hcontract : ∀ vec : Fin n → ℝ, ∑ row, (J *ᵥ vec) row ^ 2 ≤ ∑ idx, vec idx ^ 2)
    (hnorm : fsq J ≤ k) (hbeta : 0 ≤ β) (hdiag : ∀ idx, ∑ row, J row idx ^ 2 ≤ β) :
    ∃ (reserved : Fin q ↪ Fin n) (groups : Fin q → Finset (Fin n)) (d : Fin q → ℝ),
      (∀ block, 0 ≤ d block) ∧
      (∀ block, (groups block).card ≤ h) ∧
      (∀ block idx, idx ∈ groups block → ∑ row, G row idx ^ 2 ≤ ((h : ℝ) ^ 3)⁻¹) ∧
      (∑ block, d block) ≤ q * β + Real.sqrt k ∧
      (∀ block, ∀ vec : groups block → ℝ,
        ∑ row, (J.submatrix id (fun idx : groups block => idx.val) *ᵥ vec) row ^ 2 ≤
          d block * ∑ idx, vec idx ^ 2) ∧
      (∀ idx : Fin n, ∃! block, idx ∈ insert (reserved block) (groups block)) ∧
      (∀ block other, reserved other ∉ groups block) := by
  obtain ⟨chosen, hsize, hlight⟩ := exists_reservation (count := q) (slots := h)
    (by simpa using hqn) (by simpa using hcover) G hG
  have hslots : Fintype.card (Fin n) - chosen.card ≤ q * h := by
    rw [Fintype.card_fin, hsize, Nat.sub_le_iff_le_add]
    simpa [Nat.mul_add] using hcover
  obtain ⟨reserved, hrange⟩ := enumerate chosen hsize
  obtain ⟨groups, ⟨bound⟩⟩ := exists_groups chosen hq hslots J hdiag hcontract hnorm
  exact ⟨reserved, groups.group, bound.value, fun block => hbeta.trans (bound.lower block), groups.size,
    fun block idx hidx => hlight idx (groups.avoids block hidx), bound.total, bound.operator,
    groups.with_reserved reserved hrange⟩

end Selection

section Selector

variable {reserved : Fin count ↪ Index} {groups : Fin count → Finset Index}

def selector (reserved : Fin count ↪ Index) : Matrix Index (Fin count) ℝ :=
  Matrix.of fun idx block => if idx = reserved block then 1 else 0

omit [Fintype Index] in
theorem selector_col (reserved : Fin count ↪ Index) (block : Fin count) :
    (selector reserved).col block = Pi.single (reserved block) 1 := by
  funext idx
  simp [Matrix.col, selector, Pi.single_apply]

omit [Fintype Index] in
theorem selector_mulVec_single (reserved : Fin count ↪ Index) (block : Fin count) :
    selector reserved *ᵥ Pi.single block 1 = Pi.single (reserved block) 1 := by
  rw [Matrix.mulVec_single_one, selector_col]

theorem mul_selector {Rows : Type*} (mat : Matrix Rows Index ℝ) (reserved : Fin count ↪ Index) :
    mat * selector reserved = mat.submatrix id reserved := by
  ext row block
  simp [Matrix.mul_apply, selector, mul_ite]

theorem selector_orthonormal (reserved : Fin count ↪ Index) :
    (selector reserved)ᵀ * selector reserved = 1 := by
  rw [mul_selector]
  ext left right
  rw [Matrix.submatrix_apply, Matrix.transpose_apply]
  simp [selector, Matrix.one_apply, eq_comm]

theorem mul_selector_zero (havoid : ∀ block other, reserved other ∉ groups block)
    (weights : Matrix (Fin count) Index ℝ)
    (hsupport : ∀ block idx, idx ∉ groups block → weights block idx = 0) :
    weights * selector reserved = 0 := by
  rw [mul_selector]
  ext block other
  exact hsupport block (reserved other) (havoid block other)

def projector (indices : Finset Index) : Matrix Index Index ℝ :=
  diagonal fun idx => if idx ∈ indices then 1 else 0

theorem projector_mulVec (indices : Finset Index) (vec : Index → ℝ) (idx : Index) :
    (projector indices *ᵥ vec) idx = if idx ∈ indices then vec idx else 0 := by
  rw [projector, Matrix.mulVec_diagonal]
  split <;> simp

omit [Fintype Index] in
private theorem projector_insert (block : Fin count) (havoid : reserved block ∉ groups block)
    (left right : Index) :
    projector (groups block) left right +
      selector reserved left block * (selector reserved)ᵀ block right =
        projector (insert (reserved block) (groups block)) left right := by
  by_cases hsame : left = right
  · subst right
    by_cases hleft : left = reserved block
    · subst left
      simp [projector, selector, havoid]
    · simp [projector, selector, hleft]
  · simp only [projector, diagonal_apply_ne _ hsame, zero_add, Matrix.transpose_apply,
      selector, Matrix.of_apply]
    by_cases hleft : left = reserved block
    · subst left
      simp [Ne.symm hsame]
    · simp [hleft]

omit [Fintype Index] in
theorem sum_projectors
    (hcover : ∀ idx, ∃! block, idx ∈ insert (reserved block) (groups block))
    (havoid : ∀ block other, reserved other ∉ groups block) :
    (∑ block, projector (groups block)) = 1 - selector reserved * (selector reserved)ᵀ := by
  apply eq_sub_of_add_eq
  ext left right
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, ← sum_add_distrib]
  simp_rw [fun block => projector_insert block (havoid block block)]
  by_cases heq : left = right
  · subst right
    obtain ⟨block, hmem, hunique⟩ := hcover left
    rw [sum_eq_single_of_mem block (mem_univ block)]
    · rw [projector, diagonal_apply_eq, ite_eq_left hmem, Matrix.one_apply_eq]
    · intro other _ hne
      have hnot : left ∉ insert (reserved other) (groups other) := fun hin => hne (hunique other hin)
      rw [projector, diagonal_apply_eq, ite_eq_right hnot]
  · simp [projector, heq]

end Selector

end CubeRadius.Partition
