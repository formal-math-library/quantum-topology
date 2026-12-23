/-
The cylinder and the mapping cylinders of the oriented bordism category.
-/
import Canon.Bordism.Cylinder

/-!
# Cylinders as bordisms

An orientation-preserving diffeomorphism `f : M ≃ N` of closed oriented manifolds gives a bordism
from `M` to `N`, its mapping cylinder: the product `[0, 1] × M`, whose outgoing end is read through
`f`.  For the identity it is the cylinder, which represents the identity of `M` in the bordism
category.

## Main definitions

* `Published2.Bordism.mappingCylinder f hf`: the mapping cylinder of `f`, from `M` to `N`.
* `Published2.Bordism.cylinder M`: the cylinder over `M`, from `M` to `M`.
-/

noncomputable section

namespace Published2.Bordism

open scoped Manifold ContDiff
open BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The **mapping cylinder** of an orientation-preserving diffeomorphism `f : M ≃ N`: the bordism
from `M` to `N` with manifold `[0, 1] × M`, with incoming end `x ↦ (0, x)` and outgoing end
`f x ↦ (1, x)`.

See more: carqueville-runkel-introductory-lectures-tqft p.9 -/
def mappingCylinder (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : BordismB M N :=
  ofDiffeo f hf

/-- The **cylinder** over a closed oriented manifold `M`: the bordism from `M` to itself with
manifold `[0, 1] × M`, with incoming end `x ↦ (0, x)` and outgoing end `x ↦ (1, x)`.

See more: kock-frobenius-algebras-2d-tqft-notes p.7 -/
def cylinder (M : ClosedOrientedManifold m) : BordismB M M :=
  BordismB.cylinder M

end Published2.Bordism
