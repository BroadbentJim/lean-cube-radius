module
public import CubeRadius.NetTail
public import CubeRadius.Nets
public import CubeRadius.Records

@[expose] public section
noncomputable section
open MeasureTheory Real Filter

namespace CubeRadius

theorem gaussian_design (n : ℕ) :
    ∃ exception : Set (Sample n),
      gaussianLaw n exception ≤ ENNReal.ofReal (2 * exp (-(n : ℝ))) ∧
      ∀ g ∉ exception, Spread g (Tail.mesh / 2) ∧ Union.DesignBound (generators g) 400 := by
  have hm := Tail.mesh_pos
  obtain ⟨coarse, hc, hcu, hcn⟩ := exists_sphere_net n (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨fine, hf, hfu, hfn⟩ :=
    exists_sphere_net n (show 0 < Tail.mesh / 40 by positivity)
  obtain ⟨exception, hp, hboth⟩ := Tail.simultaneous_nets coarse fine hc hf hcu hfu
  refine ⟨exception, hp, fun g hg => ?_⟩
  obtain ⟨hbig, hsmall⟩ := hboth g hg
  obtain ⟨hu, hdesign⟩ := upper_of_net hcn hbig
  exact ⟨lower_of_net hm hu hfn (by simpa using hsmall), hdesign⟩

theorem gaussianLower : GaussianLower := by
  have hm := Tail.mesh_pos
  apply gaussianLower_of_design (show 0 < Tail.mesh / 2 by positivity)
    (by norm_num : (0 : ℝ) ≤ 400) (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one
  exact Eventually.of_forall fun n => by simpa using gaussian_design n

theorem witnessLower : WitnessLower := witnessLower_of_gaussian gaussianLower

theorem sharp_lower_radius :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * scale n ≤ radius n := by
  obtain ⟨c, hc, hall⟩ := witnessLower
  refine ⟨c, hc, fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  exact (radius_bounds (fun _ hp => hp.fits_dim) (hall n hn)).1

end CubeRadius
end
