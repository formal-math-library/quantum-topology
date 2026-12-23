import Canon.Other.Proofs.Manifold.Hyperbolic.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Hyperbolic volume

The volume measure `dx dy dt / t³` of the upper half-space model, and the volume of a hyperbolic
three-manifold, measured on a fundamental domain of a uniformizing group.
-/

noncomputable section

open MeasureTheory

namespace Canon

namespace UpperHalfSpace3

instance : MeasurableSpace UpperHalfSpace3 := borel UpperHalfSpace3

instance : BorelSpace UpperHalfSpace3 := ⟨rfl⟩

/-- The hyperbolic volume measure of the upper half-space model: Lebesgue measure `dx dy dt`
divided by the cube of the height `t`.
-/
def hyperbolicMeasure : Measure UpperHalfSpace3 :=
  (Measure.comap toEuclidean (volume : Measure (EuclideanSpace ℝ (Fin 3)))).withDensity
    fun p => ENNReal.ofReal (p.height ^ 3)⁻¹

instance : MeasureSpace UpperHalfSpace3 := ⟨hyperbolicMeasure⟩

end UpperHalfSpace3

open UpperHalfSpace3

/-- The space `X` has hyperbolic volume `v`: some uniformizing group of a complete hyperbolic
structure on `X` has a fundamental domain of hyperbolic measure `v`.

-/
def HasHyperbolicVolume (X : Type*) [TopologicalSpace X] (v : ℝ) : Prop :=
  0 ≤ v ∧ ∃ Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3), IsUniformizingGroup Γ X ∧
    ∃ s : Set UpperHalfSpace3,
      IsFundamentalDomain Γ s hyperbolicMeasure ∧ hyperbolicMeasure s = ENNReal.ofReal v

/-- A space is a hyperbolic three-manifold of finite volume when it has a complete hyperbolic
structure of finite total volume.
-/
def IsFiniteVolumeHyperbolicThreeManifold (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ v : ℝ, HasHyperbolicVolume X v

end Canon
