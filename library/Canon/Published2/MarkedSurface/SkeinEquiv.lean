/-
The isomorphism of skein algebras induced by an isomorphism of marked surfaces.
-/
import Canon.Lemmas.Links2.MarkedSurface.SkeinMap

/-!
# The isomorphism of skein algebras induced by an isomorphism of marked surfaces

An isomorphism of marked surfaces induces an isomorphism of skein algebras, whose inverse is induced
by the inverse.  For an automorphism of a marked surface it is an automorphism of the skein algebra.

## Main definition

* `Published2.MarkedSurface.skeinEquiv h hMN`: the induced isomorphism of skein algebras.
-/

namespace Published2.MarkedSurface

open _root_.MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {M : Set S} {N : Set T}

/-- The **isomorphism of skein algebras induced by an isomorphism** `h` of the marked surface
`(S, M)` onto the marked surface `(T, N)`: it sends the class of every curve diagram `K` to the
class of `h '' K`, and its inverse is induced by the inverse of `h`.

See more: bullock-przytycki-multiplicative p.2
See more: thurston-positive-basis-skein p.1
See more: thurston-positive-basis-skein p.4
Convention: the skein algebra is the one of marked surfaces at `q = 1`, over the integers; an isomorphism of marked surfaces is a homeomorphism that maps the marked points onto the marked points. -/
noncomputable def skeinEquiv (h : S ≃ₜ T) (hMN : h '' M = N) :
    SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra N :=
  AlgEquiv.ofAlgHom (isoHom h hMN) (isoHom h.symm (by simp [← hMN, Set.image_image]))
    (AlgHom.coe_ringHom_injective (SkeinAlgebra.ringHom_ext fun K _ => by
      simp [isoHom_mk, Set.image_image]))
    (AlgHom.coe_ringHom_injective (SkeinAlgebra.ringHom_ext fun K _ => by
      simp [isoHom_mk, Set.image_image]))

end Published2.MarkedSurface
