module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CubeRadius

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A norm in coordinates, without replacing the existing norm instance. -/
def Admissible {n : ℕ} (p : Vec n → ℝ) : Prop :=
  Continuous p ∧
  (∀ x, 0 ≤ p x) ∧
  (∀ x, p x = 0 ↔ x = 0) ∧
  (∀ a : ℝ, ∀ x, p (a • x) = |a| * p x) ∧
  (∀ x y, p (x + y) ≤ p x + p y)

/-- The map is allowed to be rescaled. Its target uses the sup norm. -/
def Fits {n : ℕ} (p : Vec n → ℝ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∃ A : Vec n ≃ₗ[ℝ] Vec n, ∀ x : Vec n,
    ‖A x‖ ≤ p x ∧ p x ≤ D * ‖A x‖

def scale (n : ℕ) : ℝ :=
  Real.rpow (n : ℝ) ((2 : ℝ) / 3) /
    Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 6)

def distance {n : ℕ} (p : Vec n → ℝ) : ℝ :=
  sInf {D : ℝ | Fits p D}

def radius (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ p : Vec n → ℝ, Admissible p ∧ d = distance p}

def UniversalUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ p : Vec n → ℝ, Admissible p → Fits p (C * scale n)

def WitnessLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ p : Vec n → ℝ, Admissible p ∧
      ∀ D : ℝ, Fits p D → c * scale n ≤ D

def RadiusOrder : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * scale n ≤ radius n ∧ radius n ≤ C * scale n

abbrev Entry (n : ℕ) := Fin n × Fin (2 * n)
abbrev Sample (n : ℕ) := Entry n → ℝ

def gaussianLaw (n : ℕ) : Measure (Sample n) :=
  Measure.pi (fun _ : Entry n => gaussianReal 0 1)

/-- The unit ball is the polar of the symmetric convex hull of the columns. -/
def polarGauge {n : ℕ} (g : Sample n) (x : Vec n) : ℝ :=
  ‖fun j : Fin (2 * n) => ∑ i : Fin n, g (i, j) * x i‖

/-- A measurable set of good samples suffices. Its complement is small. -/
def GaussianLower : Prop :=
  ∃ c b C : ℝ, 0 < c ∧ 0 < b ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ good : Set (Sample n), MeasurableSet good ∧
      gaussianLaw n (goodᶜ) ≤ ENNReal.ofReal (C * Real.exp (-(b * (n : ℝ)))) ∧
      ∀ g ∈ good, Admissible (polarGauge g) ∧
        ∀ D : ℝ, Fits (polarGauge g) D → c * scale n ≤ D

def Goal : Prop :=
  UniversalUpper ∧ WitnessLower ∧ RadiusOrder ∧ GaussianLower

end CubeRadius
end
