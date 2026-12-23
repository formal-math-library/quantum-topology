import Canon.Other.Proofs.Manifold.Frame
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two-forms of Sobolev class

Weak derivatives on an open set of three-space and the spaces of functions with `k` weak
derivatives locally square integrable there. A two-form on a three-manifold is of class `L²ₖ` when
its coefficients in every chart are, and closed when its exterior derivative vanishes weakly.

## Main definitions

* `Canon.HasWeakPartialDeriv`, `Canon.MemLocalSobolev`;
* `Canon.chartCoeff`, `Canon.IsSobolevTwoForm`, `Canon.IsClosedTwoForm`,
  `Canon.IsContinuousTwoForm`.
-/

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace Canon

variable {U : Set (EuclideanSpace ℝ (Fin 3))}

/-- The function `g` is a weak derivative of `f` in the direction `v` on the open set `U`: both
are locally integrable there and integration by parts holds against every test function supported
in `U`.
-/
def HasWeakPartialDeriv (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn g U ∧
    ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, f y * fderiv ℝ φ y v = -∫ y, g y * φ y

/-- A function on three-space is of class `L²ₖ` locally on `U` when it is square integrable on
every compact subset of `U` and has in every direction a weak derivative of class `L²ₖ₋₁` there.

-/
def MemLocalSobolev : ℕ → (EuclideanSpace ℝ (Fin 3) → ℝ) → Set (EuclideanSpace ℝ (Fin 3)) → Prop
  | 0, f, U => ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)
  | k + 1, f, U => (∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)) ∧
      ∀ v, ∃ g, HasWeakPartialDeriv f g v U ∧ MemLocalSobolev k g U

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coefficient on the vectors `v`, `w` of a two-form read in the chart at `x`. -/
def chartCoeff (μ : TwoForm M) (x : M) (v w : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  μ ((extChartAt (𝓡 3) x).symm y)
    ![mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y v,
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y w]

/-- A two-form on a closed manifold is of Sobolev class `L²ₖ` when its coefficients in every
chart are.

-/
def IsSobolevTwoForm [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] (k : ℕ) (μ : TwoForm M) :
    Prop :=
  ∀ (x : M) (v w : EuclideanSpace ℝ (Fin 3)),
    MemLocalSobolev k (chartCoeff μ x v w) (extChartAt (𝓡 3) x).target

/-- A two-form is closed when its exterior derivative is weakly zero: in every chart the
coefficients are locally integrable and, paired cyclically with the partial derivatives of a test
function supported in the chart, have integral zero.

-/
def IsClosedTwoForm [IsManifold (𝓡 3) ∞ M] (μ : TwoForm M) : Prop :=
  ∀ x : M,
    (∀ v w, LocallyIntegrableOn (chartCoeff μ x v w) (extChartAt (𝓡 3) x).target) ∧
    ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt (𝓡 3) x).target →
      ∫ y, ∑ i : Fin 3,
        chartCoeff μ x (EuclideanSpace.single (i + 1) 1) (EuclideanSpace.single (i + 2) 1) y *
          fderiv ℝ φ y (EuclideanSpace.single i 1) = 0

/-- A two-form is continuous when its coefficients in every chart are.
-/
def IsContinuousTwoForm [IsManifold (𝓡 3) ∞ M] (μ : TwoForm M) : Prop :=
  ∀ (x : M) (v w : EuclideanSpace ℝ (Fin 3)),
    ContinuousOn (chartCoeff μ x v w) (extChartAt (𝓡 3) x).target

end Canon
