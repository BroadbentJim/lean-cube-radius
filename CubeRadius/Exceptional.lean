module

public import CubeRadius.Polar
import CubeRadius.Projection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Matrix Real
open scoped MatrixOrder

namespace CubeRadius.Upper

variable {n : ℕ} {p : Vec n → ℝ} {mat : Square n} {Λ : ℝ}

def CostCertificate (body : Set (Vec n)) (mat : Square n) (Λ : ℝ) : Prop :=
  ∃ (cost : Vec n) (y : Fin n → Vec n), (∀ i, y i ∈ body) ∧ (∀ i, 0 ≤ cost i) ∧
    (∀ i, mat.col i = cost i • y i) ∧ (∑ i, cost i ^ 2) ≤ Λ ^ 2

theorem CostCertificate.map {body target : Set (Vec n)} {change : Square n}
    (hc : CostCertificate body mat Λ) (hm : Set.MapsTo change.mulVec body target) :
    CostCertificate target (change * mat) Λ := by
  obtain ⟨cost, y, hy, hpos, hcol, hsq⟩ := hc
  refine ⟨cost, fun i => change *ᵥ y i, fun i => hm (hy i), hpos, fun i => ?_, hsq⟩
  rw [col_mul_eq_mulVec_col, hcol, mulVec_smul]

private theorem edot (vec : Vec n) : vec ⬝ᵥ vec = euclidean vec ^ 2 := by
  rw [euclidean_sq]
  simp [dotProduct, sq]

private theorem enorm_nonneg (vec : Vec n) : 0 ≤ euclidean vec :=
  (admissible_euclidean n).2.1 vec

private theorem enorm_add (left right : Vec n) :
    euclidean (left + right) ≤ euclidean left + euclidean right :=
  (admissible_euclidean n).2.2.2.2 left right

private theorem enorm_smul {scalar : ℝ} (h : 0 ≤ scalar) (vec : Vec n) :
    euclidean (scalar • vec) = scalar * euclidean vec := by
  rw [(admissible_euclidean n).2.2.2.1, abs_of_nonneg h]

private def Priced (p : Vec n → ℝ) (mat : Square n) (Λ : ℝ) : Prop :=
  ∃ cost : Vec n, (∀ i, 0 ≤ cost i) ∧ euclidean cost ≤ Λ ∧
    ∀ i x, x ⬝ᵥ mat.col i ≤ cost i * p x

private theorem priced_of_certificate (hΛ : 0 ≤ Λ)
    (hc : CostCertificate (dualBall p) mat Λ) : Priced p mat Λ := by
  obtain ⟨cost, y, hy, hpos, he, hs⟩ := hc
  refine ⟨cost, hpos, ?_, fun i x => ?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hΛ
    rwa [euclidean_sq]
  · rw [he, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hy i x) (hpos i)

private theorem Priced.certificate (hp : Admissible p) (hc : Priced p mat Λ) :
    CostCertificate (dualBall p) mat Λ := by
  obtain ⟨cost, hpos, hnorm, hcol⟩ := hc
  have hex (i : Fin n) : ∃ vec ∈ dualBall p, mat.col i = cost i • vec := by
    rcases (hpos i).eq_or_lt with hz | hi
    · have hle := hcol i (mat.col i)
      rw [← hz, zero_mul, edot] at hle
      have hzero := (admissible_euclidean n).2.2.1 (mat.col i) |>.mp
        (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      exact ⟨0, fun x => by simpa using hp.2.1 x, by rw [hzero, smul_zero]⟩
    · refine ⟨(cost i)⁻¹ • mat.col i, fun x => ?_, (smul_inv_smul₀ hi.ne' _).symm⟩
      rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hi]
      exact hcol i x
  choose y hy he using hex
  refine ⟨cost, y, hy, hpos, he, ?_⟩
  rw [← euclidean_sq]
  exact pow_le_pow_left₀ (enorm_nonneg cost) hnorm 2

private theorem Priced.add {other : Square n} {bound : ℝ}
    (hc : Priced p mat Λ) (hd : Priced p other bound) :
    Priced p (mat + other) (Λ + bound) := by
  obtain ⟨cost, hpos, hnorm, hcol⟩ := hc
  obtain ⟨extra, he, hn, hb⟩ := hd
  refine ⟨cost + extra, fun i => add_nonneg (hpos i) (he i),
    (enorm_add _ _).trans (add_le_add hnorm hn), fun i x => ?_⟩
  change x ⬝ᵥ (mat.col i + other.col i) ≤ (cost i + extra i) * p x
  rw [dotProduct_add, add_mul]
  exact add_le_add (hcol i x) (hb i x)

private theorem Priced.smul {scalar : ℝ} (hc : Priced p mat Λ) (hs : 0 ≤ scalar) :
    Priced p (scalar • mat) (scalar * Λ) := by
  obtain ⟨cost, hpos, hnorm, hcol⟩ := hc
  refine ⟨scalar • cost, fun i => mul_nonneg hs (hpos i), ?_, fun i x => ?_⟩
  · rw [enorm_smul hs]
    exact mul_le_mul_of_nonneg_left hnorm hs
  · change x ⬝ᵥ (scalar • mat.col i) ≤ (scalar * cost i) * p x
    rw [dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcol i x) hs

theorem CostCertificate.add {other : Square n} {bound : ℝ} (hp : Admissible p)
    (hc : CostCertificate (dualBall p) mat Λ) (hd : CostCertificate (dualBall p) other bound)
    (hΛ : 0 ≤ Λ) (hb : 0 ≤ bound) : CostCertificate (dualBall p) (mat + other) (Λ + bound) :=
  Priced.certificate hp ((priced_of_certificate hΛ hc).add (priced_of_certificate hb hd))

private theorem priced_contact (hp : Admissible p) {point op : Square n}
    (hc : point ∈ contacts (dualBall p))
    (hbound : ∀ vec ∈ dualBall p, euclidean (op *ᵥ vec) ≤ Λ) :
    Priced p (point * opᵀ) Λ := by
  have hconv : Convex ℝ {candidate : Square n | Priced p (candidate * opᵀ) Λ} := by
    intro left hl right hr first second hf hs hsum
    change Priced p ((first • left + second • right) * opᵀ) Λ
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hcost := (Priced.smul hl hf).add (Priced.smul hr hs)
    rwa [← add_mul, hsum, one_mul] at hcost
  refine convexHull_min ?_ hconv hc
  rintro _ ⟨vec, hv, rfl⟩
  change Priced p (vecMulVec vec vec * opᵀ) Λ
  rw [vecMulVec_mul, vecMul_transpose]
  let coeff := op *ᵥ vec
  refine ⟨fun i => |coeff i|, fun i => abs_nonneg _, ?_, fun i x => ?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      ((enorm_nonneg _).trans (hbound vec hv))
    rw [euclidean_sq]
    simp only [sq_abs]
    rw [← euclidean_sq]
    exact pow_le_pow_left₀ (enorm_nonneg _) (hbound vec hv) 2
  · have he : (vecMulVec vec coeff).col i = coeff i • vec := by
      ext idx
      simp [Matrix.col, vecMulVec_apply, mul_comm]
    change x ⬝ᵥ (vecMulVec vec coeff).col i ≤ _
    rw [he, dotProduct_smul, smul_eq_mul]
    have hneg := hv ((-1 : ℝ) • x)
    rw [hp.2.2.2.1, smul_dotProduct, smul_eq_mul] at hneg
    have hdot : |x ⬝ᵥ vec| ≤ p x := abs_le.mpr ⟨by norm_num at hneg; linarith, hv x⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdot (abs_nonneg _)

private theorem resolvent_bound {basis : Square n} (hs : basis.PosSemidef) (vec : Vec n) :
    euclidean ((1 + basis)⁻¹ *ᵥ vec) ≤ euclidean vec := by
  let pre := (1 + basis)⁻¹ *ᵥ vec
  have he : pre + basis *ᵥ pre = vec := by
    calc
      _ = (1 + basis) *ᵥ pre := by rw [add_mulVec, one_mulVec]
      _ = vec := by
        unfold pre
        rw [mulVec_mulVec, posDef_mul_inv (PosDef.one.add_posSemidef hs), one_mulVec]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (enorm_nonneg vec)
  change euclidean pre ^ 2 ≤ _
  have hex := congrArg (fun z : Vec n => z ⬝ᵥ z) he
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (basis *ᵥ pre) pre, edot] at hex
  have hpos : 0 ≤ pre ⬝ᵥ basis *ᵥ pre := by
    simpa using hs.dotProduct_mulVec_nonneg pre
  linarith only [hex, hpos, sq_nonneg (euclidean (basis *ᵥ pre))]

theorem projection_of_subspace (change : Square n) (H : Submodule ℝ (Vec n)) :
    ∃ proj : Square n, projᵀ = proj ∧ proj * proj = proj ∧
      (∀ vec ∈ H, proj *ᵥ (change *ᵥ vec) = change *ᵥ vec) ∧
      proj.trace ≤ (Module.finrank ℝ H : ℝ) := by
  let basis := Module.finBasis ℝ H
  obtain ⟨proj, hsym, hid, hfix, htr⟩ := Union.exists_family_projection
    (fun i => change *ᵥ (basis i : Vec n)) Finset.univ
  refine ⟨proj, hsym, hid, ?_, by simpa using htr⟩
  intro vec hv
  have hexp := congrArg (fun z : H => (z : Vec n)) (basis.sum_repr ⟨vec, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hexp
  rw [← hexp]
  simp only [mulVec_sum, mulVec_smul]
  exact Finset.sum_congr rfl fun i hi => congrArg (fun z : Vec n =>
    (basis.repr ⟨vec, hv⟩) i • z) (hfix i hi)

private theorem gram_dot (op : Square n) (vec : Vec n) :
    ((opᵀ * op) *ᵥ vec) ⬝ᵥ vec = euclidean (op *ᵥ vec) ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, edot]

private theorem proj_dot {proj : Square n} (hs : projᵀ = proj) (hi : proj * proj = proj)
    (vec : Vec n) : (proj *ᵥ vec) ⬝ᵥ vec = euclidean (proj *ᵥ vec) ^ 2 := by
  have he := gram_dot proj vec
  rwa [hs, hi] at he

private theorem symmetric_contraction {basis residual : Square n} {weight : ℝ}
    (hb : basisᵀ = basis) (hr : residual.PosSemidef) (hw : 0 < weight)
    (he : basis * basisᵀ + weight • residual = 1) (vec : Vec n) :
    euclidean (basis *ᵥ vec) ^ 2 ≤ euclidean vec ^ 2 := by
  have hnonneg : 0 ≤ ((weight • residual) *ᵥ vec) ⬝ᵥ vec := by
    rw [dotProduct_comm]
    simpa using (hr.smul hw.le).dotProduct_mulVec_nonneg vec
  have hsum := congrArg (fun op : Square n => (op *ᵥ vec) ⬝ᵥ vec) he
  simp only [add_mulVec, add_dotProduct, one_mulVec, edot] at hsum
  rw [← gram_dot, hb]
  rw [hb] at hsum
  exact (le_add_of_nonneg_right hnonneg).trans_eq hsum

private theorem trace_on_projection {proj basis residual : Square n} {weight : ℝ}
    (hs : projᵀ = proj) (hi : proj * proj = proj)
    (he : basis * basisᵀ + weight • residual = 1) :
    weight * (proj * residual).trace ≤ proj.trace := by
  have hnonneg : 0 ≤ (proj * (basis * basisᵀ)).trace := by
    have hf := fsq_nonneg (proj * basis)
    rwa [fsq_eq_trace_transpose_mul, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc projᵀ, hs, hi, trace_mul_comm, Matrix.mul_assoc] at hf
  have hsum := congrArg (fun op : Square n => (proj * op).trace) he
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Matrix.mul_one] at hsum
  exact (le_add_of_nonneg_left hnonneg).trans_eq hsum

private theorem trace_off_projection {proj residual : Square n}
    {body : Set (Vec n)} {s : ℝ} (hs : projᵀ = proj) (hi : proj * proj = proj)
    (hc : residual ∈ contacts body)
    (hcover : ∀ vec ∈ body, ∃ part : Vec n, euclidean part ^ 2 ≤ s ^ 2 ∧
      proj *ᵥ (vec - part) = vec - part) :
    ((1 - proj) * residual).trace ≤ s ^ 2 := by
  have hcs : (1 - proj)ᵀ = 1 - proj := by rw [transpose_sub, transpose_one, hs]
  have hci : (1 - proj) * (1 - proj) = 1 - proj := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hi, sub_self, sub_zero]
  apply trace_le_of_contacts hc
  intro vec hvec
  obtain ⟨part, hpart, hfix⟩ := hcover vec hvec
  have heq : (1 - proj) *ᵥ vec = (1 - proj) *ᵥ part := by
    rw [← sub_eq_zero, ← mulVec_sub, sub_mulVec, one_mulVec, hfix, sub_self]
  rw [proj_dot hcs hci, heq, ← proj_dot hcs hci, sub_mulVec, one_mulVec,
    sub_dotProduct, edot, proj_dot hs hi]
  exact (sub_le_self _ (sq_nonneg _)).trans hpart

private theorem exceptional_trace {H : Submodule ℝ (Vec n)} {s weight : ℝ}
    {change basis point : Square n} (hw : 0 < weight)
    (hweight : weight * s ^ 2 = (Module.finrank ℝ H : ℝ))
    (hpnt : point ∈ contacts (dualBall p)) (hb : basisᵀ = basis)
    (he : basis * basisᵀ + weight • (change * point * changeᵀ) = 1)
    (hm : change * mat = basis)
    (hcover : ∀ vec ∈ dualBall p, ∃ x, euclidean x ≤ s ∧ vec - mat *ᵥ x ∈ H) :
    (change * point * changeᵀ).trace ≤ 2 * s ^ 2 := by
  obtain ⟨proj, hsym, hid, hfix, htr⟩ := projection_of_subspace change H
  have hinside : (proj * (change * point * changeᵀ)).trace ≤ s ^ 2 := by
    apply le_of_mul_le_mul_left _ hw
    rw [hweight]
    exact (trace_on_projection hsym hid he).trans htr
  have hc := map_contacts (change := change) (Set.mapsTo_image _ _) hpnt
  have hout : ((1 - proj) * (change * point * changeᵀ)).trace ≤ s ^ 2 := by
    apply trace_off_projection hsym hid hc
    rintro _ ⟨vec, hv, rfl⟩
    obtain ⟨x, hx, hh⟩ := hcover vec hv
    have hstep := hfix _ hh
    rw [mulVec_sub, mulVec_mulVec, hm] at hstep
    exact ⟨basis *ᵥ x, (symmetric_contraction hb (contacts_psd hc) hw he x).trans
      (pow_le_pow_left₀ (enorm_nonneg x) hx 2), hstep⟩
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub] at hout
  linarith only [hinside, hout]

private theorem exceptional_position [NeZero n] (hp : Admissible p) (mat : Square n)
    {weight : ℝ} (hw : 0 < weight) :
    ∃ change point : Square n, point ∈ contacts (dualBall p) ∧
      (change * mat).PosSemidef ∧ total weight (change * mat) (change * point * changeᵀ) = 1 ∧
      ∀ vec ∈ dualBall p, euclidean (change *ᵥ vec) ^ 2 ≤ (change * point * changeᵀ).trace := by
  have hbase : (mat * matᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose mat
  obtain ⟨point, hpoint, hpd, hmax⟩ := optimal_contact hp hbase hw
  obtain ⟨white, _, hwht⟩ := whitening hpd
  obtain ⟨rot, hrot, hpsd⟩ := exists_polar (white * mat)
  let change := rot * white
  have heq : change * total weight mat point * changeᵀ = 1 := by
    unfold change total
    rw [transpose_mul, Matrix.mul_assoc rot, ← Matrix.mul_assoc _ whiteᵀ,
      Matrix.mul_assoc rot, hwht, Matrix.mul_one]
    exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hrot
  have hinv : changeᵀ * change = (total weight mat point)⁻¹ := by
    have hleft : total weight mat point * (changeᵀ * change) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _),
        ← Matrix.mul_assoc]
      exact heq
    calc
      _ = (total weight mat point)⁻¹ * (total weight mat point * (changeᵀ * change)) := by
        have hp' : (total weight mat point).PosDef := hpd
        rw [← Matrix.mul_assoc (total weight mat point)⁻¹, posDef_inv_mul hp', Matrix.one_mul]
      _ = _ := by rw [hleft, Matrix.mul_one]
  refine ⟨change, point, hpoint, ?_, (total_map _ _ _).trans heq, fun vec hv => ?_⟩
  · unfold change
    rwa [Matrix.mul_assoc]
  · rw [← gram_dot, trace_mul_cycle, hinv]
    exact contact_variation hw hpoint hpd.det_pos hmax hv

theorem polar_correction {change point : Square n} {weight : ℝ}
    (hpsd : (change * mat).PosSemidef)
    (he : total weight (change * mat) (change * point * changeᵀ) = 1) :
    change * (mat + weight • (point * (((1 + change * mat)⁻¹ * change)ᵀ))) = 1 := by
  let basis := change * mat
  have hs : basisᵀ = basis := by simpa [basis] using hpsd.isHermitian.eq
  have hpd : (1 + basis).PosDef := PosDef.one.add_posSemidef hpsd
  have hsym : (1 + basis)⁻¹ᵀ = (1 + basis)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_add, transpose_one, hs]
  have hrem : weight • (change * point * changeᵀ) = 1 - basis * basis := by
    change basis * basisᵀ + weight • (change * point * changeᵀ) = 1 at he
    rw [hs] at he
    exact eq_sub_of_add_eq' he
  have hdiff : (1 - basis * basis) * (1 + basis)⁻¹ = 1 - basis := by
    have hfact : 1 - basis * basis = (1 - basis) * (1 + basis) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
        add_comm basis (basis * basis), add_sub_add_right_eq_sub]
    rw [hfact, Matrix.mul_assoc, posDef_mul_inv hpd, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_smul, transpose_mul, hsym, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.smul_mul, hrem, hdiff, add_sub_cancel]

private theorem inverse_of_left {change : Square n} (he : change * mat = 1) :
    IsUnit mat ∧ mat⁻¹ = change := by
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp he
  have hu : IsUnit mat := ⟨⟨mat, change, hright, he⟩, rfl⟩
  refine ⟨hu, ?_⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  calc
    mat⁻¹ = (change * mat) * mat⁻¹ := by rw [he, Matrix.one_mul]
    _ = change := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]

theorem correct_frame (hp : Admissible p) {change point : Square n} {weight bound : ℝ}
    (hw : 0 ≤ weight) (hpoint : point ∈ contacts (dualBall p))
    (hpsd : (change * mat).PosSemidef)
    (he : total weight (change * mat) (change * point * changeᵀ) = 1)
    (hbound : ∀ vec ∈ dualBall p, euclidean (change *ᵥ vec) ≤ bound)
    (hΛ : 0 ≤ Λ) (hc : CostCertificate (dualBall p) mat Λ) :
    ∃ corrected : Square n, IsUnit corrected ∧
      CostCertificate (dualBall p) corrected (Λ + weight * bound) ∧ corrected⁻¹ = change := by
  let op := (1 + change * mat)⁻¹ * change
  have hop : ∀ vec ∈ dualBall p, euclidean (op *ᵥ vec) ≤ bound := by
    intro vec hv
    unfold op
    rw [← mulVec_mulVec]
    exact (resolvent_bound hpsd _).trans (hbound vec hv)
  have hcost := (priced_of_certificate hΛ hc).add ((priced_contact hp hpoint hop).smul hw)
  obtain ⟨hu, hinv⟩ := inverse_of_left (polar_correction hpsd he)
  exact ⟨_, hu, hcost.certificate hp, hinv⟩

theorem frame_without_exception [NeZero n] (hp : Admissible p) {s : ℝ}
    (hcover : ∀ vec ∈ dualBall p, ∃ x, euclidean x ≤ s ∧ mat *ᵥ x = vec) :
    IsUnit mat ∧ ∀ vec ∈ dualBall p, euclidean (mat⁻¹ *ᵥ vec) ≤ s := by
  obtain ⟨radius, hpos, hmem⟩ := inner_coordinate_ball hp
  choose pre _ hpre using fun idx => hcover _ (hmem idx)
  let right : Square n := Matrix.of fun row col => (radius⁻¹ • pre col) row
  have he : mat * right = 1 := by
    apply Matrix.ext_col
    intro idx
    rw [col_mul_eq_mulVec_col, show right.col idx = radius⁻¹ • pre idx from rfl,
      mulVec_smul, hpre, inv_smul_smul₀ hpos.ne']
    ext row
    simp [Matrix.col, Matrix.one_apply, Pi.single_apply]
  obtain ⟨hu, _⟩ := inverse_of_left ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp he)
  refine ⟨hu, fun vec hv => ?_⟩
  obtain ⟨preimage, hnorm, hmap⟩ := hcover vec hv
  rw [← hmap, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]
  exact hnorm

theorem exceptional_frame [NeZero n] (hp : Admissible p) (H : Submodule ℝ (Vec n))
    {s : ℝ} (hs : 0 < s) (hΛ : 0 ≤ Λ) (hc : CostCertificate (dualBall p) mat Λ)
    (hcover : ∀ vec ∈ dualBall p, ∃ x, euclidean x ≤ s ∧ vec - mat *ᵥ x ∈ H) :
    ∃ corrected : Square n, ∃ bound : ℝ, IsUnit corrected ∧ 0 ≤ bound ∧
      CostCertificate (dualBall p) corrected bound ∧
      (∀ vec ∈ dualBall p, euclidean (corrected⁻¹ *ᵥ vec) ≤ √2 * s) ∧
      bound * (√2 * s) ≤ √2 * s * Λ + 2 * (Module.finrank ℝ H : ℝ) := by
  by_cases hz : Module.finrank ℝ H = 0
  · have hfull : ∀ vec ∈ dualBall p, ∃ x, euclidean x ≤ s ∧ mat *ᵥ x = vec := by
      intro vec hv
      obtain ⟨x, hx, hxH⟩ := hcover vec hv
      rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot, sub_eq_zero] at hxH
      exact ⟨x, hx, hxH.symm⟩
    obtain ⟨hu, hbound⟩ := frame_without_exception hp hfull
    refine ⟨mat, Λ, hu, hΛ, hc, fun vec hv => (hbound vec hv).trans ?_, ?_⟩
    · exact le_mul_of_one_le_left hs.le (one_le_sqrt.mpr (by norm_num))
    · rw [hz, Nat.cast_zero, mul_zero, add_zero, mul_comm]
  let weight := (Module.finrank ℝ H : ℝ) / s ^ 2
  have hb : 0 < (Module.finrank ℝ H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hw : 0 < weight := div_pos hb (pow_pos hs _)
  have hw' : weight * s ^ 2 = (Module.finrank ℝ H : ℝ) := div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')
  obtain ⟨change, point, hpoint, hpsd, he, hbound⟩ := exceptional_position hp mat hw
  have hsym : (change * mat)ᵀ = change * mat := by simpa using hpsd.isHermitian.eq
  have htr := exceptional_trace hw hw' hpoint hsym he rfl hcover
  have hρ : ∀ vec ∈ dualBall p, euclidean (change *ᵥ vec) ≤ √2 * s := by
    intro vec hv
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, sq_sqrt (by norm_num)]
    exact (hbound vec hv).trans htr
  obtain ⟨corrected, hu, hcost, hinv⟩ := correct_frame hp hw.le hpoint hpsd he hρ hΛ hc
  refine ⟨corrected, _, hu, by positivity, hcost, by rwa [hinv], ?_⟩
  rw [add_mul, mul_comm Λ, mul_assoc weight, ← sq, mul_pow, sq_sqrt (by norm_num),
    mul_left_comm weight, hw']

theorem exceptional_frame_image [NeZero n] (hp : Admissible p) (H : Submodule ℝ (Vec n))
    {change : Square n} (hu : IsUnit change) {s : ℝ} (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hc : CostCertificate (change.mulVec '' dualBall p) mat Λ)
    (hcover : ∀ vec ∈ change.mulVec '' dualBall p, ∃ x, euclidean x ≤ s ∧ vec - mat *ᵥ x ∈ H) :
    ∃ corrected : Square n, ∃ bound : ℝ, IsUnit corrected ∧ 0 ≤ bound ∧
      CostCertificate (dualBall p) corrected bound ∧
      (∀ vec ∈ dualBall p, euclidean (corrected⁻¹ *ᵥ vec) ≤ √2 * s) ∧
      bound * (√2 * s) ≤ √2 * s * Λ + 2 * (Module.finrank ℝ H : ℝ) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hm : Set.MapsTo change⁻¹.mulVec (change.mulVec '' dualBall p) (dualBall p) := by
    rintro _ ⟨vec, hv, rfl⟩
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec]
  have hpull : ∀ vec ∈ dualBall p, ∃ x, euclidean x ≤ s ∧
      vec - (change⁻¹ * mat) *ᵥ x ∈ H.map change⁻¹.mulVecLin := by
    intro vec hv
    obtain ⟨x, hx, hres⟩ := hcover _ ⟨vec, hv, rfl⟩
    refine ⟨x, hx, Submodule.mem_map.mpr ⟨_, hres, ?_⟩⟩
    rw [mulVecLin_apply, mulVec_sub, mulVec_mulVec, Matrix.nonsing_inv_mul _ hd,
      one_mulVec, mulVec_mulVec]
  obtain ⟨corrected, bound, hunit, hpos, hcost, hinv, htotal⟩ :=
    exceptional_frame hp _ hs hΛ (hc.map hm) hpull
  refine ⟨corrected, bound, hunit, hpos, hcost, hinv, htotal.trans ?_⟩
  have hdim := Submodule.finrank_map_le change⁻¹.mulVecLin H
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdim) (by norm_num)) _

end CubeRadius.Upper
end
