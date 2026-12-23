/-
The Kauffman bracket skein module of a marked surface, as a module over the ground ring.
-/
import Canon.Skein.MarkedSkein
import Canon.Skein.MarkedSurface

/-!
# The Kauffman bracket skein module of a marked surface

Przytycki and Sikora attach to a marked surface `(F, B)`, a commutative ring `R` and a unit `A`
of `R` the Kauffman bracket skein module `S(F, B)`: the free `R`-module on the links of `(F, B)`
up to isotopy, divided by the two Kauffman bracket skein relations.  This file records it as a
term of `ModuleCat R`.  Its underlying type is that of `Skein.MarkedSkeinModule M.orientation B R A`
(`Canon.Skein.MarkedSkein`), which also carries the product given by stacking.

## Main definitions

* `Skein.markedSurfaceSkeinModule M R A`: the skein module of the marked surface `M`, a term of
  `ModuleCat R`.
* `Skein.markedSurfaceSkeinModule.mk M R A L`: the class of the link `L` in it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

universe uF uR

/-- The **Kauffman bracket skein module** `S(F, B)` of the marked surface `(F, B)` over the
commutative ring `R` at the unit `A`, as an `R`-module.  A marked surface (`Skein.MarkedSurface`)
consists of `F`, an orientation of it and finitely many boundary points `B` that are marked.  A link of
`(F, B)` is a framed embedding in the thickened surface of finitely many circles and arcs whose
ends lie over the marked points, at distinct heights, with the framing parallel to the boundary
of `F` at the ends and no arc carrying a half twist (`Skein.MarkedLink`); such links are taken up
to isotopy through links of `(F, B)`, and the empty link is one of them
(`Skein.MarkedLinkClass`).  The skein module is the free `R`-module on these classes divided by
the submodule spanned by the Kauffman bracket skein relations (`Skein.markedSkeinRelators`): the
expressions `L - A L₀ - A⁻¹ L∞`, for three links that agree outside a small ball of the
thickened surface in which `L` has a crossing and `L₀`, `L∞` are its `A`-smoothing and its
`B`-smoothing, and the expressions `L ∪ O + (A² + A⁻²) L`, for a link `L` and a trivial loop `O`
that is disjoint from `L` and bounds a disc in the complement of `L`.

Its underlying type is that of `Skein.MarkedSkeinModule M.orientation B R A`, the same module
with the product given by stacking.

See more: przytycki-sikora-skein-algebras-surfaces p.1
See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: przytycki-sikora-skein-algebras-surfaces p.1
Convention: the thickened surface is `F × ℝ` in place of `F × [0, 1]`, its two faces being at infinity; a marked surface need not be connected or compact. -/
def markedSurfaceSkeinModule {F : Type uF} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (M : MarkedSurface F B) (R : Type uR) [CommRing R] (A : Rˣ) :
    ModuleCat.{max uF uR} R :=
  ModuleCat.of R ((MarkedLinkClass (𝓡∂ 2) B →₀ R) ⧸
    Submodule.span R (markedSkeinRelators M.orientation B R A))

/-- The class of a link of the marked surface `(F, B)` in the Kauffman bracket skein module: the
image, in the quotient that defines the module, of the basis vector of the free module at the
isotopy class of the link. -/
def markedSurfaceSkeinModule.mk {F : Type uF} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (M : MarkedSurface F B) (R : Type uR) [CommRing R] (A : Rˣ)
    (L : MarkedLink (𝓡∂ 2) B) :
    markedSurfaceSkeinModule M R A :=
  Submodule.Quotient.mk (Finsupp.single (MarkedLinkClass.mk L) 1)

end Skein
