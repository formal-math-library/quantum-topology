/-
Essential annuli in 3-manifolds.
-/
import Canon.Manifold3.EssentialSurface
import Mathlib.Analysis.Complex.Circle

/-!
# Essential annuli

Essential annuli are, with essential tori, the surfaces along which a 3-manifold is cut into its
geometric pieces; a 3-manifold without essential annuli is called anannular.  An annulus in a
3-manifold `M` is a subset `A : Set M` homeomorphic to `S¹ × [0, 1]`, and essential is the notion
`Manifold3.IsEssentialSurface` for all surfaces.

## Main definitions

* `Published3.IsEssentialAnnulus A`: `A` is an essential annulus of `M`.
-/

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- The subset `A` of the 3-manifold `M` is an **essential annulus**: it is homeomorphic to the
annulus `S¹ × [0, 1]`, and it is an essential surface of `M`.  So `A` is properly embedded, with
its two boundary circles on the boundary of `M`, it is incompressible, and it is boundary
incompressible.  It follows that `A` is not parallel to the boundary of `M`: an arc across a
boundary-parallel annulus can be pushed into the boundary of `M`.

See more: purcell-hyperbolic-knot-theory p.165
Convention: "essential" is `Manifold3.IsEssentialSurface`, which covers one-sided annuli of non-orientable 3-manifolds as well; the third condition of the source, not boundary parallel, follows from the other two for an annulus.
-/
def IsEssentialAnnulus (A : Set M) : Prop :=
  Nonempty (A ≃ₜ Circle × unitInterval) ∧ Manifold3.IsEssentialSurface A

end Published3
