/-
The Möbius band as a bordism from the empty manifold to the circle.
-/
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Links2.Manifold.MobiusSurface
import Canon.Published2.TwoDimBordism.UnorientedCircle

/-!
# The Möbius band in the unoriented bordism category

The boundary of the Möbius band is one circle, so the band is a bordism from the empty manifold to
the circle.  It is one of the generators of the unoriented two-dimensional bordism category, next to
the disc, the pair of pants, their reverses and the reflection of the circle.

## Main definitions

* `Published2.TwoDimBordism.mobiusBand`: the Möbius band, a bordism from the empty manifold to the
  circle.
-/

namespace Published2.TwoDimBordism

open Manifold

/-- The **Möbius band** as an unoriented bordism from the empty manifold to the circle: the quotient
of the strip `[0, 1] × ℝ` by the identifications `(u, t) ∼ (1 - u, t + 1)`.  Its boundary is one
circle, which runs twice around the band: the point `exp (i θ)` of the circle is the class of
`(0, θ / π)`.

See more: standard textbooks -/
noncomputable def mobiusBand :
    Unoriented.BordismB (Unoriented.BordismB.ClosedManifold.empty 1) unorientedCircle where
  carrier := MobiusSurface
  inCollar p := isEmptyElim p.2
  outCollar := MobiusSurface.collar
  isLocalDiffeomorph_collar := isLocalDiffeomorph_elimCollar (fun p => isEmptyElim p.2)
    MobiusSurface.isLocalDiffeomorph_collar
  injective_collar := injective_elimCollar (fun p => isEmptyElim p.2)
    MobiusSurface.injective_collar (Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar (by
    rw [MobiusSurface.boundary_eq]
    refine (Set.union_eq_self_of_subset_left ?_).symm
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2)

end Published2.TwoDimBordism
