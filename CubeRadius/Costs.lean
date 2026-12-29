module

public import CubeRadius.Exceptional
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Matrix Real

namespace CubeRadius.Upper

variable {n q : ℕ} {p : Vec n → ℝ} {body : Set (Vec n)}
  {mat other change : Square n} {Λ bound : ℝ}

theorem exceptional_frame_transformed [NeZero n] (hp : Admissible p) (H : Submodule ℝ (Vec n))
    (hu : IsUnit change) {s : ℝ} (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hc : CostCertificate (change.mulVec '' dualBall p) mat Λ)
    (hcover : ∀ vec ∈ change.mulVec '' dualBall p, ∃ x, euclidean x ≤ s ∧ vec - mat *ᵥ x ∈ H) :
    ∃ corrected : Square n, ∃ price : ℝ, IsUnit corrected ∧ 0 ≤ price ∧
      CostCertificate (change.mulVec '' dualBall p) corrected price ∧
      (∀ vec ∈ change.mulVec '' dualBall p, euclidean (corrected⁻¹ *ᵥ vec) ≤ √2 * s) ∧
      price * (√2 * s) ≤ √2 * s * Λ + 2 * (Module.finrank ℝ H : ℝ) := by
  obtain ⟨basis, price, hb, hprice, hcost, hnorm, htotal⟩ :=
    exceptional_frame_image hp H hu hs hΛ hc hcover
  refine ⟨change * basis, price, hu.mul hb, hprice, hcost.map (Set.mapsTo_image _ _), ?_, htotal⟩
  rintro _ ⟨vec, hv, rfl⟩
  have he : (change * basis)⁻¹ *ᵥ (change *ᵥ vec) = basis⁻¹ *ᵥ vec := by
    apply Matrix.mulVec_injective_of_isUnit (hu.mul hb)
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu.mul hb)),
      one_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb), Matrix.mul_one]
  rw [he]
  exact hnorm vec hv

structure CostBody (body : Set (Vec n)) : Prop where
  zero_mem : 0 ∈ body
  neg_mem : ∀ vec ∈ body, -vec ∈ body
  convex : Convex ℝ body

theorem costBody_dualBall (hp : Admissible p) : CostBody (dualBall p) := by
  refine ⟨fun x => by simpa using hp.2.1 x, ?_, ?_⟩
  · intro vec hv x
    have hneg := hv ((-1 : ℝ) • x)
    rw [hp.2.2.2.1, smul_dotProduct] at hneg
    simpa using hneg
  · intro left hl right hr first second hf hs hsum x
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hl x) hf)
      (mul_le_mul_of_nonneg_left (hr x) hs)).trans
    rw [← add_mul, hsum, one_mul]

theorem CostBody.image (hb : CostBody body) (change : Square n) :
    CostBody (change.mulVec '' body) := by
  refine ⟨⟨0, hb.zero_mem, mulVec_zero _⟩, ?_, hb.convex.linear_image change.mulVecLin⟩
  rintro _ ⟨vec, hv, rfl⟩
  exact ⟨-vec, hb.neg_mem vec hv, mulVec_neg _ _⟩

theorem costBody_image (hp : Admissible p) (change : Square n) :
    CostBody (change.mulVec '' dualBall p) :=
  (costBody_dualBall hp).image change

theorem CostBody.add_column (hb : CostBody body) {left right : Vec n}
    (hl : left ∈ body) (hr : right ∈ body) {first second : ℝ}
    (hf : 0 ≤ first) (hs : 0 ≤ second) :
    ∃ vec ∈ body, first • left + second • right = (first + second) • vec := by
  rcases (add_nonneg hf hs).eq_or_lt with hz | hpos
  · have h1 : first = 0 := by linarith
    have h2 : second = 0 := by linarith
    exact ⟨0, hb.zero_mem, by simp [h1, h2]⟩
  refine ⟨(first / (first + second)) • left + (second / (first + second)) • right,
    hb.convex hl hr (div_nonneg hf hpos.le) (div_nonneg hs hpos.le) ?_, ?_⟩
  · rw [← add_div, div_self hpos.ne']
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

theorem CostBody.smul_column (hb : CostBody body) {vec : Vec n} (hv : vec ∈ body) (scalar : ℝ) :
    ∃ out ∈ body, scalar • vec = |scalar| • out := by
  rcases le_total 0 scalar with hs | hs
  · exact ⟨vec, hv, by rw [abs_of_nonneg hs]⟩
  · exact ⟨-vec, hb.neg_mem _ hv, by rw [abs_of_nonpos hs, neg_smul, smul_neg, neg_neg]⟩

theorem CostBody.combination {ι : Type*} [Fintype ι] (hb : CostBody body)
    (vec : ι → Vec n) (hvec : ∀ idx, vec idx ∈ body) (scalar : ι → ℝ) :
    ∃ out ∈ body, (∑ idx, scalar idx • vec idx) = (∑ idx, |scalar idx|) • out := by
  classical
  suffices ∀ indices : Finset ι, ∃ out ∈ body,
      (∑ idx ∈ indices, scalar idx • vec idx) = (∑ idx ∈ indices, |scalar idx|) • out from
    this Finset.univ
  intro indices
  induction indices using Finset.induction_on with
  | empty => exact ⟨0, hb.zero_mem, by simp⟩
  | @insert idx indices hidx ih =>
    obtain ⟨out, ho, he⟩ := ih
    obtain ⟨next, hn, hnext⟩ := hb.smul_column (hvec idx) (scalar idx)
    rw [Finset.sum_insert hidx, Finset.sum_insert hidx, hnext, he]
    exact hb.add_column hn ho (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem CostCertificate.add_of_body (hc : CostCertificate body mat Λ)
    (hd : CostCertificate body other bound) (hb : CostBody body)
    (hΛ : 0 ≤ Λ) (hbound : 0 ≤ bound) :
    CostCertificate body (mat + other) (Λ + bound) := by
  obtain ⟨cost, left, hl, hcost, hmat, hs⟩ := hc
  obtain ⟨extra, right, hr, hextra, hother, ht⟩ := hd
  choose out hout he using fun i => hb.add_column (hl i) (hr i) (hcost i) (hextra i)
  refine ⟨cost + extra, out, hout, fun i => add_nonneg (hcost i) (hextra i), fun i => ?_, ?_⟩
  · change mat.col i + other.col i = (cost i + extra i) • out i
    rw [hmat, hother, he]
  · have hle : euclidean cost ≤ Λ :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hΛ (by rwa [euclidean_sq])
    have hle' : euclidean extra ≤ bound :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hbound (by rwa [euclidean_sq])
    rw [← euclidean_sq]
    exact pow_le_pow_left₀ ((admissible_euclidean n).2.1 _)
      (((admissible_euclidean n).2.2.2.2 _ _).trans (add_le_add hle hle')) 2

theorem CostCertificate.smul (hc : CostCertificate body mat Λ) (hb : CostBody body)
    (scalar : ℝ) : CostCertificate body (scalar • mat) (|scalar| * Λ) := by
  obtain ⟨cost, vec, hv, hpos, he, hs⟩ := hc
  choose out hout hout' using fun i => hb.smul_column (hv i) scalar
  refine ⟨fun i => |scalar| * cost i, out, hout,
    fun i => mul_nonneg (abs_nonneg _) (hpos i), fun i => ?_, ?_⟩
  · change scalar • mat.col i = (|scalar| * cost i) • out i
    rw [he, smul_comm, hout', smul_smul, mul_comm]
  · simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem CostCertificate.sub_of_body (hc : CostCertificate body mat Λ)
    (hd : CostCertificate body other bound) (hb : CostBody body)
    (hΛ : 0 ≤ Λ) (hbound : 0 ≤ bound) :
    CostCertificate body (mat - other) (Λ + bound) := by
  have hneg : CostCertificate body (-other) bound := by simpa using hd.smul hb (-1)
  rw [sub_eq_add_neg]
  exact hc.add_of_body hneg hb hΛ hbound

theorem CostCertificate.mono (hc : CostCertificate body mat Λ)
    (hΛ : 0 ≤ Λ) (hle : Λ ≤ bound) : CostCertificate body mat bound := by
  obtain ⟨cost, vec, hv, hpos, he, hs⟩ := hc
  exact ⟨cost, vec, hv, hpos, he, hs.trans (pow_le_pow_left₀ hΛ hle 2)⟩

theorem CostBody.zero_cost (hb : CostBody body) : CostCertificate body (0 : Square n) 0 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => hb.zero_mem, fun _ => le_rfl,
    fun _ => by simp, by simp⟩

theorem CostCertificate.sum {ι : Type*} (hb : CostBody body)
    (indices : Finset ι) (family : ι → Square n) (price : ι → ℝ)
    (hpos : ∀ idx ∈ indices, 0 ≤ price idx)
    (hcost : ∀ idx ∈ indices, CostCertificate body (family idx) (price idx)) :
    CostCertificate body (∑ idx ∈ indices, family idx) (∑ idx ∈ indices, price idx) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using hb.zero_cost
  | @insert idx indices hidx ih =>
    rw [Finset.sum_insert hidx, Finset.sum_insert hidx]
    have hrest := Finset.subset_insert idx indices
    have hprice := fun member hmem => hpos member (hrest hmem)
    have hsub := ih hprice (fun member hmem => hcost member (hrest hmem))
    exact (hcost idx (Finset.mem_insert_self _ _)).add_of_body hsub hb
      (hpos idx (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hprice)

theorem CostCertificate.linear_combination {ι : Type*} [Fintype ι] (hb : CostBody body)
    (family : ι → Square n) (price scalar : ι → ℝ)
    (hpos : ∀ idx, 0 ≤ price idx)
    (hcost : ∀ idx, CostCertificate body (family idx) (price idx)) :
    CostCertificate body (∑ idx, scalar idx • family idx) (∑ idx, |scalar idx| * price idx) :=
  CostCertificate.sum hb Finset.univ _ _
    (fun idx _ => mul_nonneg (abs_nonneg _) (hpos idx))
    (fun idx _ => (hcost idx).smul hb (scalar idx))

section Combinations

variable {ι : Type*} [Fintype ι] {block : Matrix (Fin n) ι ℝ} {coeff : Matrix ι (Fin n) ℝ}
  {weight : ℝ} {weights : ι → ℝ} {points : ι → Vec n} {basis : Square n}

theorem cost_combination (hb : CostBody body) {cost : ι → ℝ}
    (hpos : ∀ idx, 0 ≤ cost idx) (hmem : ∀ idx, points idx ∈ body)
    (hcol : ∀ idx, block.col idx = cost idx • points idx)
    (hsq : ∑ col, (∑ idx, cost idx * |coeff idx col|) ^ 2 ≤ Λ ^ 2) :
    CostCertificate body (block * coeff) Λ := by
  have hrepr (col : Fin n) : ∃ out ∈ body,
      (block * coeff).col col = (∑ idx, cost idx * |coeff idx col|) • out := by
    obtain ⟨out, hout, he⟩ := hb.combination points hmem (fun idx => cost idx * coeff idx col)
    simp only [abs_mul, abs_of_nonneg (hpos _)] at he
    refine ⟨out, hout, ?_⟩
    rw [← he]
    ext row
    change (block * coeff) row col = _
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have heq : block row idx = cost idx * points idx row :=
      congrFun (hcol idx) row
    rw [heq, mul_right_comm]
  choose out hout he using hrepr
  exact ⟨_, out, hout, fun col => Finset.sum_nonneg fun idx _ =>
    mul_nonneg (hpos idx) (abs_nonneg _), he, hsq⟩

theorem cost_weighted_block (hb : CostBody body) (hw : 0 ≤ weight)
    (hweights : ∀ idx, 0 ≤ weights idx) (hmem : ∀ idx, points idx ∈ body)
    (hcol : ∀ idx, block.col idx = √(weight * weights idx) • points idx)
    (coeff : Matrix ι (Fin n) ℝ) :
    CostCertificate body (block * coeff)
      (√(weight * ∑ col, (∑ idx, √(weights idx) * |coeff idx col|) ^ 2)) := by
  apply cost_combination hb (fun _ => sqrt_nonneg _) hmem hcol
  rw [sq_sqrt (by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun col _ => ?_
  have hsplit (idx : ι) : √(weight * weights idx) = √weight * √(weights idx) := by
    rw [mul_comm weight, sqrt_mul (hweights idx), mul_comm]
  simp only [hsplit, mul_assoc, ← Finset.mul_sum, mul_pow, sq_sqrt hw]
  exact le_rfl

theorem cost_block_fsq (hb : CostBody body) (hw : 0 ≤ weight)
    (hweights : ∀ idx, 0 ≤ weights idx) (hsum : ∑ idx, weights idx = 1)
    (hmem : ∀ idx, points idx ∈ body)
    (hcol : ∀ idx, block.col idx = √(weight * weights idx) • points idx)
    (coeff : Matrix ι (Fin n) ℝ) :
    CostCertificate body (block * coeff) (√(weight * fsq coeff)) := by
  apply (cost_weighted_block hb hw hweights hmem hcol coeff).mono (sqrt_nonneg _)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hw
  rw [fsq, Finset.sum_comm (f := fun idx col => coeff idx col ^ 2)]
  refine Finset.sum_le_sum fun col _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun idx => √(weights idx)) (fun idx => |coeff idx col|)
  simpa only [sq_sqrt (hweights _), hsum, one_mul, sq_abs] using hcs

theorem columns_cost [NeZero n] (hcols : basis ∈ columns body) :
    CostCertificate body basis 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hroot : 0 < √(n : ℝ) := by positivity
  refine ⟨fun _ => (√(n : ℝ))⁻¹, fun col => √(n : ℝ) • basis.col col,
    hcols, fun _ => by positivity, fun col => (inv_smul_smul₀ hroot.ne' _).symm, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (by positivity), one_pow]

theorem direct_cost [NeZero n] (hb : CostBody body) (hcols : basis ∈ columns body)
    (hw : 0 ≤ weight) (hweights : ∀ idx, 0 ≤ weights idx) (hsum : ∑ idx, weights idx = 1)
    (hmem : ∀ idx, points idx ∈ body)
    (hcol : ∀ idx, block.col idx = √(weight * weights idx) • points idx)
    (coeff : Matrix ι (Fin n) ℝ) :
    CostCertificate body (basis + block * coeff) (1 + √(weight * fsq coeff)) :=
  (columns_cost hcols).add_of_body (cost_block_fsq hb hw hweights hsum hmem hcol coeff)
    hb zero_le_one (sqrt_nonneg _)

end Combinations

section Shear

variable {basis : Square n} {embed : Matrix (Fin n) (Fin q) ℝ}
  {shear : Matrix (Fin q) (Fin n) ℝ}
  {ι : Type*} [Fintype ι] {block : Matrix (Fin n) ι ℝ}
  {weight : ℝ} {weights : ι → ℝ} {points : ι → Vec n}

theorem sparse_of_partition {reserved : Fin q ↪ Fin n} {groups : Fin q → Finset (Fin n)}
    (hcover : ∀ col : Fin n, ∃! group, col ∈ insert (reserved group) (groups group))
    (hsupport : ∀ group col, col ∉ groups group → shear group col = 0) :
    ∀ col left right, shear left col ≠ 0 → shear right col ≠ 0 → left = right := by
  intro col left right hl hr
  have hmem (group : Fin q) (hne : shear group col ≠ 0) :
      col ∈ insert (reserved group) (groups group) :=
    Finset.mem_insert_of_mem (not_not.mp (mt (hsupport group col) hne))
  exact (hcover col).unique (hmem left hl) (hmem right hr)

theorem sparse_column_square (hsparse : ∀ col left right,
    shear left col ≠ 0 → shear right col ≠ 0 → left = right) (col : Fin n) :
    (∑ group, |shear group col|) ^ 2 = ∑ group, shear group col ^ 2 := by
  by_cases hex : ∃ group, shear group col ≠ 0
  · obtain ⟨group, hgroup⟩ := hex
    have hzero (other : Fin q) (hne : other ≠ group) : shear other col = 0 :=
      Classical.byContradiction fun hother => hne (hsparse col other group hother hgroup)
    rw [Finset.sum_eq_single_of_mem group (Finset.mem_univ _) (fun other _ hne => by
      rw [hzero other hne, abs_zero]), Finset.sum_eq_single_of_mem group (Finset.mem_univ _)
      (fun other _ hne => by rw [hzero other hne]; norm_num), sq_abs]
  · push Not at hex
    simp [hex]

theorem cost_sparse_shear [NeZero n] (hb : CostBody body) (hcols : basis ∈ columns body)
    (reserved : Fin q ↪ Fin n)
    (hembed : ∀ group, embed.col group = Pi.single (reserved group) 1)
    (hsparse : ∀ col left right, shear left col ≠ 0 → shear right col ≠ 0 → left = right) :
    CostCertificate body (basis * embed * shear) (√(fsq shear / n)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hroot : 0 < √(n : ℝ) := by positivity
  let points := fun group => √(n : ℝ) • basis.col (reserved group)
  have hpoint (group : Fin q) : points group ∈ body := hcols (reserved group)
  have he (group : Fin q) :
      (basis * embed).col group = (√(n : ℝ))⁻¹ • points group := by
    unfold points
    rw [col_mul_eq_mulVec_col, hembed, mulVec_single_one, inv_smul_smul₀ hroot.ne']
  apply cost_combination hb (fun _ => inv_nonneg.mpr hroot.le) hpoint he
  rw [sq_sqrt (div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _)), fsq,
    Finset.sum_comm (f := fun row col => shear row col ^ 2), Finset.sum_div]
  refine Finset.sum_le_sum fun col _ => ?_
  rw [← Finset.mul_sum, mul_pow, sparse_column_square hsparse, inv_pow,
    sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, mul_comm]

theorem reserved_cost_sum (reserved : Fin q ↪ Fin n)
    (hembed : ∀ group, embed.col group = Pi.single (reserved group) 1)
    (coeff : Matrix ι (Fin q) ℝ) (weights : ι → ℝ) :
    (∑ col, (∑ idx, √(weights idx) * |(coeff * embedᵀ) idx col|) ^ 2) =
      ∑ group, (∑ idx, √(weights idx) * |coeff idx group|) ^ 2 := by
  symm
  apply Fintype.sum_of_injective reserved reserved.injective
  · intro col hcol
    have he : embedᵀ.col col = 0 := by
      ext group
      change embed.col group col = 0
      rw [hembed, Pi.single_eq_of_ne]
      exact fun heq => hcol ⟨group, heq.symm⟩
    have hz : (coeff * embedᵀ).col col = 0 := by
      rw [col_mul_eq_mulVec_col, he, mulVec_zero]
    have hzero (idx : ι) : (coeff * embedᵀ) idx col = 0 := congrFun hz idx
    simp [hzero]
  · intro group
    have he : embedᵀ.col (reserved group) = Pi.single group 1 := by
      ext other
      change embed.col other (reserved group) = _
      rw [hembed]
      simp [Pi.single_apply, reserved.injective.eq_iff, eq_comm]
    have hcol : (coeff * embedᵀ).col (reserved group) = coeff.col group := by
      rw [col_mul_eq_mulVec_col, he, mulVec_single_one]
    have heq (idx : ι) : (coeff * embedᵀ) idx (reserved group) = coeff idx group := congrFun hcol idx
    simp only [heq]

theorem cost_reserved_block (hb : CostBody body) (hw : 0 ≤ weight)
    (hweights : ∀ idx, 0 ≤ weights idx) (hmem : ∀ idx, points idx ∈ body)
    (hcol : ∀ idx, block.col idx = √(weight * weights idx) • points idx)
    (reserved : Fin q ↪ Fin n)
    (hembed : ∀ group, embed.col group = Pi.single (reserved group) 1)
    (coeff : Matrix ι (Fin q) ℝ) :
    CostCertificate body (block * coeff * embedᵀ)
      (√(weight * ∑ group, (∑ idx, √(weights idx) * |coeff idx group|) ^ 2)) := by
  rw [Matrix.mul_assoc, ← reserved_cost_sum reserved hembed coeff weights]
  exact cost_weighted_block hb hw hweights hmem hcol _

theorem shear_cost [NeZero n] (hb : CostBody body) (hcols : basis ∈ columns body)
    (reserved : Fin q ↪ Fin n)
    (hembed : ∀ group, embed.col group = Pi.single (reserved group) 1)
    (hsparse : ∀ col left right, shear left col ≠ 0 → shear right col ≠ 0 → left = right)
    (hw : 0 ≤ weight) (hweights : ∀ idx, 0 ≤ weights idx)
    (hmem : ∀ idx, points idx ∈ body)
    (hcol : ∀ idx, block.col idx = √(weight * weights idx) • points idx)
    (coeff : Matrix ι (Fin q) ℝ) :
    CostCertificate body (basis * (1 - embed * shear) + block * coeff * embedᵀ)
      (1 + √(fsq shear / n) +
        √(weight * ∑ group, (∑ idx, √(weights idx) * |coeff idx group|) ^ 2)) := by
  have hfirst := (columns_cost hcols).sub_of_body
    (cost_sparse_shear hb hcols reserved hembed hsparse) hb zero_le_one (sqrt_nonneg _)
  have hsecond := cost_reserved_block hb hw hweights hmem hcol reserved hembed coeff
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
  exact hfirst.add_of_body hsecond hb (by positivity) (sqrt_nonneg _)

end Shear

end CubeRadius.Upper
end
