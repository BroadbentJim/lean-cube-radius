module
public import CubeRadius.Polar
public import CubeRadius.Scales

@[expose] public section
noncomputable section
open Matrix

namespace CubeRadius.Upper
variable {n : ℕ} {body : Set (Vec n)} {weight : ℝ} {basis point : Square n}

theorem euclidean_sq_dot (x : Vec n) : euclidean x ^ 2 = x ⬝ᵥ x := by
  rw [euclidean_sq]
  simp [dotProduct, sq]

theorem Optimal.max_sq (opt : Optimal body weight basis point)
    (hw : 0 < weight) (hnorm : total weight basis point = 1)
    (hc : IsCompact body) (hne : body.Nonempty) :
    ∃ y ∈ body, euclidean y ^ 2 = point.trace ∧ ∀ x ∈ body, euclidean x ^ 2 ≤ point.trace := by
  have hd : 0 < (basis * basisᵀ + weight • point).det := by
    change 0 < (total weight basis point).det
    rw [hnorm, det_one]
    exact zero_lt_one
  have hm := opt.maximal basis opt.cols
  obtain ⟨y, hy, he⟩ := contact_max hc hne hw opt.member hd hm
  unfold total at hnorm
  refine ⟨y, hy, ?_, fun x hx => ?_⟩
  · simpa [hnorm, euclidean_sq_dot] using he
  · simpa [hnorm, euclidean_sq_dot] using contact_variation hw opt.member hd hm hx

theorem gram_update (basis : Square n) (i : Fin n) (v : Vec n) :
    basis.updateCol i v * (basis.updateCol i v)ᵀ =
      basis * basisᵀ - vecMulVec (basis.col i) (basis.col i) + vecMulVec v v := by
  ext j k
  simp only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    vecMulVec_apply, col_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun l => basis j l * basis k l) (Finset.mem_univ i),
    add_sub_cancel_right, updateCol_self, updateCol_self]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [updateCol_ne (Finset.mem_erase.mp hl).1,
    updateCol_ne (Finset.mem_erase.mp hl).1]

theorem Optimal.swap [NeZero n] (opt : Optimal body weight basis point)
    (hnorm : total weight basis point = 1) (i : Fin n) {y : Vec n} (hy : y ∈ body) :
    (1 - euclidean (basis.col i) ^ 2) * euclidean y ^ 2 ≤ n * euclidean (basis.col i) ^ 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let v := (Real.sqrt n)⁻¹ • y
  have hcol : basis.updateCol i v ∈ columns body := by
    intro j
    by_cases he : j = i
    · subst j
      have hv : (basis.updateCol i v).col i = v := funext fun _ => updateCol_self
      rwa [hv, show v = _ from rfl, smul_inv_smul₀ (by positivity : Real.sqrt n ≠ 0)]
    · have hv : (basis.updateCol i v).col j = basis.col j := funext fun _ => updateCol_ne he
      rw [hv]
      exact opt.cols j
  have hdet := opt.maximal _ hcol _ opt.member
  rw [hnorm, det_one, total, gram_update] at hdet
  have hv : vecMulVec v v = (n : ℝ)⁻¹ • vecMulVec y y := by
    unfold v
    rw [smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
  rw [hv] at hdet
  apply swap_bound
  convert hdet using 2
  rw [← hnorm]
  unfold total
  abel

theorem total_trace (hnorm : total weight basis point = 1) :
    (∑ i, euclidean (basis.col i) ^ 2) + weight * point.trace = n := by
  have h := congrArg Matrix.trace hnorm
  rw [total, trace_add, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin,
    ← fsq_eq_trace, fsq, Finset.sum_comm] at h
  simp only [euclidean_sq, col_apply]
  exact h

theorem Optimal.fourth [NeZero n] (opt : Optimal body weight basis point)
    (hw : 0 < weight) (hnorm : total weight basis point = 1)
    (hc : IsCompact body) (hne : body.Nonempty) :
    weight * point.trace ^ 2 ≤ (n : ℝ) ^ 2 := by
  obtain ⟨y, hy, he, _⟩ := opt.max_sq hw hnorm hc hne
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => opt.swap hnorm i hy
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, he, ← Finset.mul_sum] at h
  have ht := total_trace hnorm
  rw [show (n : ℝ) - ∑ i, euclidean (basis.col i) ^ 2 = weight * point.trace by linarith] at h
  rw [sq, ← mul_assoc]
  refine h.trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (mul_nonneg hw.le (contacts_psd opt.member).trace_nonneg))
      ht.le) (Nat.cast_nonneg _)

open Scales

theorem Optimal.bounds (hn : 2 ≤ n) (opt : Optimal body (θ n) basis point)
    (hnorm : total (θ n) basis point = 1) (hc : IsCompact body) (hne : body.Nonempty) :
    (∀ x ∈ body, euclidean x ≤ R n) ∧ θ n * point.trace ≤ k n ∧
    (k n / L n < θ n * point.trace →
      ∀ i, 1 - euclidean (basis.col i) ^ 2 ≤ k n * L n / n) := by
  have : NeZero n := ⟨by omega⟩
  have hd := dim_pos hn
  have hw := θ_pos hn
  have hl := L_pos hn
  have hk := k_pos hn
  have hr : 0 < R n := by rw [R_eq_scale hn]; exact scale_positive hn
  obtain ⟨y, hy, he, hmax⟩ := opt.max_sq hw hnorm hc hne
  have hprod : k n * R n ^ 2 = (n : ℝ) ^ 2 := by
    rw [R_eq_scale hn, k_mul_scale_sq hn]
  have hbound : point.trace ≤ R n ^ 2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    apply le_of_mul_le_mul_left _ hw
    rw [sq (R n ^ 2), ← mul_assoc, θ_mul_R_sq hn, hprod]
    exact opt.fourth hw hnorm hc hne
  refine ⟨fun x hx => le_of_sq_le_sq ((hmax x hx).trans hbound) hr.le,
    (mul_le_mul_of_nonneg_left hbound hw.le).trans_eq (θ_mul_R_sq hn), fun hlarge i => ?_⟩
  have hswap := opt.swap hnorm i hy
  rw [he] at hswap
  have hpt : 0 < point.trace := pos_of_mul_pos_right (lt_trans (by positivity) hlarge) hw.le
  by_cases hsmall : 1 ≤ euclidean (basis.col i) ^ 2
  · exact (sub_nonpos.mpr hsmall).trans (by positivity)
  have hlt : R n ^ 2 < point.trace * L n := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [θ_mul_R_sq hn, ← mul_assoc]
    exact (div_lt_iff₀ hl).mp hlarge
  apply le_of_mul_le_mul_right _ hpt
  refine hswap.trans ((mul_le_of_le_one_right hd.le (le_of_not_ge hsmall)).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  rw [← sq, ← hprod, mul_assoc, mul_comm (L n)]
  exact mul_le_mul_of_nonneg_left hlt.le hk.le

end CubeRadius.Upper
end
