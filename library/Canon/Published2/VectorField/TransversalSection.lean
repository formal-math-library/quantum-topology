/-
Transversal sections of a vector field, and their orientations.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Transversal sections of a vector field

A transversal section, or cross-section, of a vector field is a piece of a hypersurface that is
nowhere tangent to the field: the trajectories cross it. The field orients the section if the
manifold is oriented.

## Main definitions

* `Published2.VectorField.IsTransversalSection I J κ v`: the map `κ` is a local transversal section
  of the vector field `v`;
* `Published2.VectorField.IsPositiveSection oS κ v oM`: the same, crossed by the field in the
  positive direction.
-/

open scoped Manifold ContDiff
open Module

namespace Published2.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The smooth map `κ` from the manifold `S` to the manifold `M` is a **local transversal section**
of the vector field `v` on `M`: its differential is injective at every point of `S`, the field has
no zero there, and the tangent space of `M` is the direct sum of the image of the differential and
of the line spanned by the field.

See more: standard textbooks
Convention: the section is a map, an immersion that need not be injective; it may be restricted to an open subset of `S` on which it is an embedding. -/
structure IsTransversalSection (κ : S → M) (v : ∀ x : M, TangentSpace J x) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I J ∞ κ
  /-- The map is an immersion. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv I J κ x)
  /-- The field has no zero on the section. -/
  ne_zero : ∀ x, v (κ x) ≠ 0
  /-- The section has codimension one, and the field is nowhere tangent to it. -/
  isCompl : ∀ x, IsCompl (LinearMap.range (mfderiv I J κ x).toLinearMap)
    (Submodule.span ℝ {v (κ x)})

variable {I J} [IsManifold I 1 S] [IsManifold J 1 M]

/-- The map `κ` is a **positive transversal section** of the vector field `v`, for the orientations
`oS` of the section and `oM` of the manifold: it is a transversal section, and the field followed by
a positive frame of the section is a positive frame of the manifold.

See more: standard textbooks
Convention: the field comes first, as the outward normal does in the orientation of a boundary. -/
structure IsPositiveSection (oS : Manifold.Orientation I S) (κ : S → M)
    (v : ∀ x : M, TangentSpace J x) (oM : Manifold.Orientation J M) : Prop extends
    IsTransversalSection I J κ v where
  /-- The field and the frames of the section orient the manifold. -/
  orientation_eq_iff : ∃ h : finrank ℝ E + 1 = finrank ℝ E',
    ∀ (x : S) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (κ x))),
      c (Fin.cast h 0) = v (κ x) →
        (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I J κ x (b i)) →
          (b.orientation = oS.toFun x ↔ c.orientation = oM.toFun (κ x))

end Published2.VectorField
