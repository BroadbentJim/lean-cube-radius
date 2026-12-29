module
public import CubeRadius.Draw
public import CubeRadius.Costs
public import CubeRadius.Recombine
public import CubeRadius.Deletion
public import CubeRadius.Certificate

@[expose] public section
noncomputable section
open Matrix Real
open scoped MatrixOrder

namespace CubeRadius.Upper
open Scales Recombine

variable {n : ℕ} {ι : Type} [Fintype ι] {body : Set (Vec n)}

theorem separate_errors {first second test price radius : ℝ}
    (hr : 0 < radius) (hf : 0 ≤ first) (hs : 0 ≤ second) (ht : 0 ≤ test) (hp : 0 ≤ price)
    (hjoint : first + second + radius * (test + price) ≤ 10004 * radius) :
    4 * first + second / 4 ≤ 40016 * radius ∧ 1 + √test + √price ≤ 203 := by
  have hnon := mul_nonneg hr.le (add_nonneg ht hp)
  have hle : test + price ≤ 10004 :=
    le_of_mul_le_mul_left (by linarith only [hjoint, hf, hs]) hr
  have htest : √test ≤ 101 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hprice : √price ≤ 101 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  constructor <;> linarith

theorem Ready.cover (ready : Ready n) (hb : CostBody body)
    {basis root : Square n} (hcols : basis ∈ columns body)
    {weights : ι → ℝ} {points : ι → Vec n}
    {block : Matrix (Fin n) ι ℝ} {corr : Matrix ι (Fin n) ℝ}
    (hw : ∀ i, 0 ≤ weights i) (hsum : ∑ i, weights i = 1)
    (hmem : ∀ i, points i ∈ body)
    (hcol : ∀ i, block.col i = √(θ n * weights i) • points i)
    (hbase : basis + block * corr = 1)
    (hcontract : ∀ vec, ∑ row, (corr *ᵥ vec) row ^ 2 ≤ ∑ idx, vec idx ^ 2)
    (hnorm : fsq corr ≤ k n) (hdiag : ∀ i, ∑ row, corr row i ^ 2 ≤ β n)
    (hroot : root.PosDef) (hupper : root * root ≤ (2 : ℝ) • (1 : Square n))
    (htrace : fsq root ≤ 10 * k n * L n ^ 2) (hblock : block * blockᵀ ≤ root * root)
    (hbody : ∀ y ∈ body, euclidean (root⁻¹ *ᵥ y) ≤ 4 * R n) :
    ∃ (mat : Square n) (space : Submodule ℝ (Vec n)),
      CostCertificate body mat 203 ∧ (Module.finrank ℝ space : ℝ) ≤ 40016 * R n ∧
      ∀ y ∈ body, ∃ v, euclidean v ≤ 32 * R n ∧ y - mat *ᵥ v ∈ space := by
  have hn := ready.regime.dim
  have : NeZero n := ⟨by omega⟩
  have hsymm : rootᵀ = root := by simpa using hroot.isHermitian.eq
  have hbeta := (β_pos hn).le
  obtain ⟨hq, hqn, hcover⟩ := ready.q_sizes
  obtain ⟨reserved, groups, op, hop, hsize, hlight, hsumop, hbound, hall, havoid⟩ :=
    Partition.exists_reserved_partition hq hqn hcover root corr (ready.reserve _ htrace)
      hcontract hnorm hbeta hdiag
  have hh : 0 < h n := Nat.cast_pos.mp (zero_lt_one.trans_le (h_one_le hn))
  have hcard : (∑ i, (Fintype.card (groups i) : ℝ)) ≤ n := by
    simpa using sum_card_le hall havoid
  have hf := (sum_fsq_groups_add hall havoid root).trans_le htrace
  obtain ⟨draw, z, hjoint⟩ := ready.draw (I := fun i => ↥(groups i))
    (groupCols groups corr) (groupCols groups root) (fun i => root.col (reserved i))
    (corr * E reserved * (E reserved)ᵀ * root)
    hw hsum hop hsumop hbound (fsq_reserved_le reserved corr hsymm hupper hdiag) hcard
    (fsq_Jg_le corr hsize hbeta hdiag) ((sum_fsq_groups_le hall havoid corr).trans hnorm)
    (fsq_Gg_le root hh hsize hlight) hf
  rw [← V_mul_G hall havoid draw z corr hsymm, ← gram_error groups draw hsymm,
    ← fsq_P groups draw] at hjoint
  have hθ := θ_pos hn
  obtain ⟨herror, hcost⟩ := separate_errors (R_pos hn) (fsq_nonneg _) (fsq_nonneg _)
    (div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg hθ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hjoint
  have hiso := E_orthonormal reserved
  have hzero := P_mul_E havoid draw
  have he := shear_basis (Z z) hbase hiso hzero
  rw [shear_inverse (shear_sq_zero hzero)] at he
  obtain ⟨space, hdim, hspace⟩ := deterministic_inversion hiso he hroot.isUnit hsymm
    hupper hblock hbody ((sum_gram_le hall havoid hsymm).trans hupper) (R_pos hn)
  have hsparse : ∀ col left right, P groups draw left col ≠ 0 →
      P groups draw right col ≠ 0 → left = right := by
    intro col left right hl hr
    obtain ⟨idx, hidx⟩ := P_column hall draw col
    exact (not_not.mp (mt (hidx left) hl)).trans (not_not.mp (mt (hidx right) hr)).symm
  have hc := shear_cost (embed := E reserved) hb hcols reserved (fun i => rfl) hsparse
    hθ.le hw hmem hcol (Z z)
  exact ⟨_, space, hc.mono (by positivity) hcost, hdim.trans herror, hspace⟩

theorem fits_of_cover [NeZero n] {p : Vec n → ℝ} (hp : Admissible p)
    {change mat : Square n} (hu : IsUnit change) (hr : 0 < R n)
    {space : Submodule ℝ (Vec n)}
    (hc : CostCertificate (change.mulVec '' dualBall p) mat 203)
    (hd : (Module.finrank ℝ space : ℝ) ≤ 40016 * R n)
    (hcover : ∀ y ∈ change.mulVec '' dualBall p,
      ∃ v, euclidean v ≤ 32 * R n ∧ y - mat *ᵥ v ∈ space) :
    Fits p (100000 * R n) := by
  obtain ⟨corrected, price, hm, hprice, hcert, hinv, hbound⟩ :=
    exceptional_frame_transformed hp space hu (show 0 < 32 * R n by positivity)
      (by norm_num) hc hcover
  apply (fits_transformed hp hu hm hcert hprice (by positivity) hinv).mono
  have hle : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  linarith only [hd, hbound, mul_le_mul_of_nonneg_right hle hr.le, hr]

end CubeRadius.Upper
end
