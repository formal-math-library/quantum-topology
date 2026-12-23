/-
The reduced skein algebra attached to a marked surface.
-/
import Canon.Skein.ReducedSkein
import Canon.Skein.MarkedSurface

/-!
# The reduced skein algebra of a marked surface, from the marked surface

A marked surface `(F, B)` carries its orientation, so it determines its reduced Kauffman bracket
skein algebra over a commutative ring `R` at a unit `A` of `R`.

## Main definitions

* `Skein.MarkedSurface.reducedSkeinAlgebra S R A`: the reduced skein algebra `RS(F, B)` of the
  marked surface `S`, an algebra over `R`.
* `Skein.MarkedSurface.toReducedSkeinAlgebra S R A`: the quotient map from the skein algebra of
  the marked surface onto it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MarkedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The reduced skein algebra `RS(F, B)` of the marked surface `(F, B)` over the commutative
ring `R` at the unit `A` of `R`, as an algebra over `R`: the quotient `S(F, B) / S'(F, B)` of
the Kauffman bracket skein algebra of `(F, B)`, formed with the orientation of the marked
surface, by the two-sided ideal `S'(F, B)` spanned by the classes of the links which have an arc
parallel to the boundary.  It is `Skein.ReducedSkeinAlgebra` at the orientation of `S`.  Its
product is induced by stacking: the product of the classes of `L₁` and `L₂` is the class of
`L₂` placed on top of `L₁`.

See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: przytycki-sikora-skein-algebras-surfaces p.1
Convention: the surface of a marked surface need not be connected; in a product the second factor lies on top of the first, as in the source, whereas `Skein.SkeinAlgebra` puts the first factor on top, so that without marked points the two are opposite algebras. -/
def reducedSkeinAlgebra (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) : AlgCat R :=
  ReducedSkeinAlgebra S.orientation B R A

/-- The quotient map from the skein algebra `S(F, B)` of a marked surface onto its reduced skein
algebra `RS(F, B)`, as a homomorphism of algebras over the ground ring. -/
def toReducedSkeinAlgebra (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule S.orientation B R A →ₐ[R] S.reducedSkeinAlgebra R A :=
  ReducedSkeinAlgebra.proj S.orientation B R A

end Skein.MarkedSurface
