module
public import CubeRadius.Euclidean
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section
noncomputable section
open Matrix

namespace CubeRadius

variable {m n : ℕ}

theorem extension_along {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Vec n → ℝ)
    (hom : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (subadd : ∀ x y, p (x + y) ≤ p x + p y)
    (embed : V →ₗ[ℝ] Vec n) (hinj : Function.Injective embed)
    (functional : V →ₗ[ℝ] ℝ) (hdom : ∀ x, functional x ≤ p (embed x)) :
    ∃ dual : Vec n →ₗ[ℝ] ℝ, (∀ x, dual (embed x) = functional x) ∧ ∀ y, dual y ≤ p y := by
  let equiv := LinearEquiv.ofInjective embed hinj
  let onRange := functional.comp equiv.symm.toLinearMap
  have hle : ∀ y : LinearMap.range embed, onRange y ≤ p y := by
    intro y
    obtain ⟨x, rfl⟩ := equiv.surjective y
    change functional (equiv.symm (equiv x)) ≤ p (embed x)
    rw [equiv.symm_apply_apply]
    exact hdom x
  obtain ⟨dual, heq, hbound⟩ :=
    exists_extension_of_le_sublinear ⟨_, onRange⟩ p hom subadd hle
  refine ⟨dual, fun x => ?_, hbound⟩
  exact (heq (equiv x)).trans (congrArg functional (equiv.symm_apply_apply x))

def coefficients (dual : Vec n →ₗ[ℝ] ℝ) : Vec n := fun i => dual (Pi.single i 1)

theorem apply_eq_dot (dual : Vec n →ₗ[ℝ] ℝ) (x : Vec n) :
    dual x = x ⬝ᵥ coefficients dual := by
  have h := congrArg dual ((Pi.basisFun ℝ (Fin n)).sum_repr x)
  simpa [map_sum, Pi.basisFun_apply, Pi.basisFun_repr, coefficients, dotProduct] using h.symm

theorem sum_abs_coefficients_le (dual : Vec n →ₗ[ℝ] ℝ) {bound : ℝ} (hb : 0 ≤ bound)
    (hle : ∀ y, dual y ≤ bound * ‖y‖) : ∑ i, |coefficients dual i| ≤ bound := by
  let signs : Vec n := fun i => if 0 ≤ coefficients dual i then 1 else -1
  have hn : ‖signs‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    unfold signs
    split <;> simp
  calc
    _ = dual signs := by
      rw [apply_eq_dot, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold signs
      split
      · rw [abs_of_nonneg (by assumption), one_mul]
      · rw [abs_of_neg (by linarith), neg_one_mul]
    _ ≤ bound := (hle signs).trans (mul_le_of_le_one_right hb hn)

def dualBall (p : Vec n → ℝ) := {y : Vec n | ∀ x, x ⬝ᵥ y ≤ p x}

theorem Admissible.support {p : Vec n → ℝ} (hp : Admissible p) (x : Vec n) :
    ∃ y ∈ dualBall p, x ⬝ᵥ y = p x := by
  by_cases hx : x = 0
  · exact ⟨0, fun z => by simpa using hp.2.1 z, by simp [hx, (hp.2.2.1 0).mpr rfl]⟩
  let embed := LinearMap.toSpanSingleton ℝ (Vec n) x
  have hinj : Function.Injective embed := by
    intro a b he
    exact smul_left_injective ℝ hx he
  let functional := LinearMap.toSpanSingleton ℝ ℝ (p x)
  have hdom : ∀ a, functional a ≤ p (embed a) := by
    intro a
    change a * p x ≤ p (a • x)
    rw [hp.2.2.2.1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hp.2.1 _)
  obtain ⟨dual, he, hd⟩ := extension_along p
    (fun a ha z => by rw [hp.2.2.2.1, abs_of_pos ha]) hp.2.2.2.2 embed hinj functional hdom
  refine ⟨coefficients dual, fun z => by rw [← apply_eq_dot]; exact hd z, ?_⟩
  rw [← apply_eq_dot]
  simpa [embed, functional] using he 1

theorem Admissible.compact_dualBall {p : Vec n → ℝ} (hp : Admissible p) :
    IsCompact (dualBall p) := by
  have hc : IsCompact {y : Vec n | ∀ i, y i ∈ Set.Icc (-(p (Pi.single i 1))) (p (Pi.single i 1))} :=
    isCompact_pi_infinite (s := fun i : Fin n => Set.Icc (-(p (Pi.single i 1))) (p (Pi.single i 1)))
      fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · simp only [dualBall, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  · intro y hy i
    have hneg := hy ((-1 : ℝ) • Pi.single i 1)
    rw [hp.2.2.2.1, smul_dotProduct] at hneg
    simp at hneg
    exact ⟨neg_le.mp hneg, by simpa using hy (Pi.single i 1)⟩

theorem dominated_coordinates (embed : Vec n →ₗ[ℝ] Vec m) (hinj : Function.Injective embed)
    (functional : Vec n →ₗ[ℝ] ℝ) (hdom : ∀ x, functional x ≤ ‖embed x‖) :
    ∃ c : Vec m, (∑ i, |c i|) ≤ 1 ∧ ∀ x, embed x ⬝ᵥ c = functional x := by
  obtain ⟨dual, he, hd⟩ := extension_along (fun y => ‖y‖)
    (fun a ha z => by simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha]) norm_add_le
    embed hinj functional hdom
  exact ⟨coefficients dual, sum_abs_coefficients_le dual zero_le_one (by simpa using hd),
    fun x => (apply_eq_dot dual _).symm.trans (he x)⟩

theorem Admissible.fits_iff_dual {p : Vec n → ℝ} (hp : Admissible p) {D : ℝ} (hd : 1 ≤ D) :
    Fits p D ↔ ∃ equiv : Vec n ≃ₗ[ℝ] Vec n,
      (∀ i, coefficients ((LinearMap.proj i).comp equiv.toLinearMap) ∈ dualBall p) ∧
      ∀ y ∈ dualBall p, ∑ i, |equiv.symm (Pi.single i 1) ⬝ᵥ y| ≤ D := by
  constructor
  · rintro ⟨_, equiv, he⟩
    refine ⟨equiv, fun i x => ?_, fun y hy => ?_⟩
    · rw [← apply_eq_dot]
      change equiv x i ≤ _
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]
                                      exact (norm_le_pi_norm _ _).trans (he x).1)
    · let test : Vec n →ₗ[ℝ] ℝ :=
        (∑ i, y i • (LinearMap.proj i : Vec n →ₗ[ℝ] ℝ)).comp equiv.symm.toLinearMap
      have happly : ∀ z, test z = equiv.symm z ⬝ᵥ y := by
        intro z
        simp [test, dotProduct, mul_comm]
      have hle : ∀ z, test z ≤ D * ‖z‖ := by
        intro z
        rw [happly]
        exact (hy _).trans (by simpa using (he (equiv.symm z)).2)
      simpa [coefficients, happly] using sum_abs_coefficients_le test (zero_le_one.trans hd) hle
  · rintro ⟨equiv, hc, hb⟩
    refine ⟨hd, equiv, fun x => ⟨?_, ?_⟩⟩
    · refine (pi_norm_le_iff_of_nonneg (hp.2.1 x)).mpr fun i => ?_
      have hpos := hc i x
      have hneg := hc i ((-1 : ℝ) • x)
      rw [← apply_eq_dot] at hpos
      rw [← apply_eq_dot, map_smul, hp.2.2.2.1] at hneg
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_le.mp (by simpa using hneg), hpos⟩
    · obtain ⟨y, hy, he⟩ := hp.support x
      have hexp : x = ∑ i, equiv x i • equiv.symm (Pi.single i 1) := by
        simpa [map_sum] using congrArg equiv.symm ((Pi.basisFun ℝ (Fin n)).sum_repr (equiv x)).symm
      rw [← he, hexp, sum_dotProduct]
      simp_rw [smul_dotProduct, smul_eq_mul]
      rw [← hexp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _)
        (abs_nonneg _)

end CubeRadius
end
