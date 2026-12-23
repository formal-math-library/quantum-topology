import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orientations of topological surfaces

An orientation of a surface is an oriented atlas of its interior with values in `ℂ`. It says which
maps from open parts of the plane to the surface preserve orientation, and with it what
anticlockwise means around a point and along the boundary of an embedded disc.
-/

namespace Canon

/-- `f` preserves the orientation of the plane `ℂ` at `p`: read in the coordinates given by the
real and the imaginary part, it has local degree one at `p`.

-/
def IsPlaneOrientationPreservingAt (f : ℂ → ℂ) (p : ℂ) : Prop :=
  IsOrientationPreservingAt
    (Complex.orthonormalBasisOneI.repr ∘ f ∘ Complex.orthonormalBasisOneI.repr.symm)
    (Complex.orthonormalBasisOneI.repr p)

/-- An orientation of a topological surface, with or without boundary: charts with values in `ℂ`
which cover the interior and all whose transition maps preserve the orientation of the plane.


-/
structure SurfaceOrientation (S : Type*) [TopologicalSpace S] where
  /-- The charts. -/
  charts : Set (OpenPartialHomeomorph S ℂ)
  /-- The charts cover the interior. -/
  exists_chart : ∀ x ∈ manifoldInterior 2 S, ∃ e ∈ charts, x ∈ e.source
  /-- The transition maps preserve orientation. -/
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source,
    IsPlaneOrientationPreservingAt (e' ∘ e.symm) (e x)

namespace SurfaceOrientation

variable {S : Type*} [TopologicalSpace S]

/-- A map `h` of the plane to the surface is positive at `p` when it is continuous there, its
value there is an interior point of the surface and, read in every chart around that point, it
preserves the orientation of the plane at `p`. By continuity only the values of a chart on its
domain enter.

-/
def IsPositiveAt (o : SurfaceOrientation S) (h : ℂ → S) (p : ℂ) : Prop :=
  h p ∈ manifoldInterior 2 S ∧ ContinuousAt h p ∧
    ∀ e ∈ o.charts, h p ∈ e.source → IsPlaneOrientationPreservingAt (e ∘ h) p

/-- The standard orientation of the plane `ℂ`, given by the identity chart.

-/
def plane : SurfaceOrientation ℂ where
  charts := {OpenPartialHomeomorph.refl ℂ}
  exists_chart x _ := ⟨_, rfl, Set.mem_univ x⟩
  compatible := by
    rintro e rfl e' rfl x -
    exact HasLocalClass.congr (isOrientationPreservingAt_id _)
      (Filter.Eventually.of_forall fun y =>
        (Complex.orthonormalBasisOneI.repr.apply_symm_apply y).symm)

end SurfaceOrientation

end Canon
