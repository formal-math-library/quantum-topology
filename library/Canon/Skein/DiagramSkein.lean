/-
The Kauffman bracket skein module of a marked surface in its diagram form, and multicurves.
-/
import Canon.Skein.SurfaceDiagram
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Topology.Homotopy.Contractible

/-!
# The skein module of a marked surface, by diagrams

For a marked surface `(F, B)`, a commutative ring `R` and a unit `A` of `R`, the Kauffman bracket
skein module is presented here by diagrams: it is the free `R`-module on the isotopy classes of
link diagrams on `(F, B)` divided by the Kauffman relation `D = A D_A + A⁻¹ D_B` at a crossing
and by the relation `D ⊔ O = -(A² + A⁻²) D` removing a trivial loop.  The Reidemeister moves
are not imposed: by Przytycki's Lemma 3.5 the two relations imply the second and the third move,
and they turn a kink into the factor `-A³` or `-A⁻³`.

A multicurve is a diagram without crossings and without contractible loops; the isotopy classes
of multicurves are the natural candidates for a basis of the skein module.

The presentation of the skein module by the framed links of the thickened surface is
`Skein.MarkedSkeinModule`, and multicurves as subsets of a surface without marked points are
`Surface.IsMulticurve`.

## Main definitions

* `Skein.SurfaceDiagram.IsKauffmanTriple D DA DB`: `DA` and `DB` are the two smoothings of `D`
  at one of its crossings.
* `Skein.SurfaceDiagram.IsLoopRemoval D D'`: `D'` is `D` with a trivial loop removed.
* `Skein.DiagramSkeinModule R A B`: the skein module, an `R`-module given as a term of
  `ModuleCat R`.
* `Skein.DiagramSkeinModule.mk R A D`: the class of the diagram `D`.
* `Skein.SurfaceDiagram.IsMulticurve`, `Skein.MulticurveClass B`: multicurves and their
  isotopy classes, which are sets of multicurves; `D ∈ c` says that the diagram `D` belongs to
  the class `c`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

namespace SurfaceDiagram

/-- A smooth even function equal to `|u|` for `u² ≥ 2` and at least `1` everywhere: the graph
of `|u|` with its corner rounded off. -/
def roundedAbs (u : ℝ) : ℝ :=
  Real.sqrt (u * u + Real.smoothTransition (2 - u * u))

/-- The standard smoothing of the cross that joins the first quadrant to the third: the two arcs
`y - x = roundedAbs (x + y)` and `y - x = -roundedAbs (x + y)` of the plane with coordinates
`(x, y) = (p 0, p 1)`.  The first arc joins the negative `x`-axis to the positive `y`-axis
through the second quadrant, the second joins the negative `y`-axis to the positive `x`-axis
through the fourth.  Where `(x + y)² ≥ 2` this set is the union of the two coordinate axes. -/
def smoothingA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 1 - p 0| = roundedAbs (p 0 + p 1)}

/-- The standard smoothing of the cross that joins the second quadrant to the fourth: the two
arcs `x + y = roundedAbs (y - x)` and `x + y = -roundedAbs (y - x)`.  The first arc joins the
positive `x`-axis to the positive `y`-axis through the first quadrant, the second joins the
negative `x`-axis to the negative `y`-axis through the third.  Where `(y - x)² ≥ 2` this set is
the union of the two coordinate axes. -/
def smoothingB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0 + p 1| = roundedAbs (p 1 - p 0)}

/-- The link diagrams `D`, `DA`, `DB` form a Kauffman triple: `DA` and `DB` are the two
smoothings of `D` at one of its crossings.  There are a crossing `p` of `D` and smooth local
coordinates with values in the plane, centred at `p`, whose image contains the closed disc of
radius `2`, in which `D` is the union of the two coordinate axes with the first and the third
quadrant as its marked pair of corners at `p`, while `DA` is the standard smoothing joining the
first quadrant to the third and `DB` the standard smoothing joining the second quadrant to the
fourth.  Outside these coordinates the three diagrams coincide, and at all points other than `p`
they have the same marked corners.  Thus `DA` joins the two marked corners of the crossing and
`DB` the other two. -/
def IsKauffmanTriple (D DA DB : SurfaceDiagram B) : Prop :=
  ∃ (p : F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))), IsSmoothChart (𝓡 2) e ∧
    p ∈ e.source ∧ e p = 0 ∧ Metric.closedBall 0 2 ⊆ e.target ∧
    e '' (D.carrier ∩ e.source) = {x | x 0 = 0 ∨ x 1 = 0} ∩ e.target ∧
    D.mark p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) ∧
    e '' (DA.carrier ∩ e.source) = smoothingA ∩ e.target ∧
    e '' (DB.carrier ∩ e.source) = smoothingB ∩ e.target ∧
    DA.carrier \ e.source = D.carrier \ e.source ∧
    DB.carrier \ e.source = D.carrier \ e.source ∧
    ∀ q, q ≠ p → DA.mark q = D.mark q ∧ DB.mark q = D.mark q

/-- The link diagram `D'` is the link diagram `D` with a trivial loop removed: one connected
component of `D` carries no crossing and is a contractible loop, that is the image of an
embedding of the circle which is homotopic in the surface to a constant map, and `D'` consists of
the other components of `D`, with the same marked corners.  Other components of `D` may lie
inside the disc that the loop bounds. -/
def IsLoopRemoval (D D' : SurfaceDiagram B) : Prop :=
  ∃ p ∈ D.carrier,
    (∃ γ : C(Circle, F), Topology.IsEmbedding γ ∧
      Set.range γ = connectedComponentIn D.carrier p ∧ γ.Nullhomotopic) ∧
    Disjoint (connectedComponentIn D.carrier p) D.crossings ∧
    D'.carrier = D.carrier \ connectedComponentIn D.carrier p ∧ D'.mark = D.mark

/-- The generators of the submodule of skein relations in the free module on the isotopy classes
of link diagrams: the elements `D - A D_A - A⁻¹ D_B` for Kauffman triples, and the elements
`D + (A² + A⁻²) D'` for a diagram `D` and the diagram `D'` obtained by removing a trivial loop
from it. -/
def relators (R : Type*) [CommRing R] (A : Rˣ) (B : Set F) : Set (DiagramClass B →₀ R) :=
  {x | ∃ D DA DB : SurfaceDiagram B, D.IsKauffmanTriple DA DB ∧
      x = Finsupp.single (Quot.mk IsotopicB D) 1 - (A : R) • Finsupp.single (Quot.mk IsotopicB DA) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk IsotopicB DB) 1} ∪
    {x | ∃ D D' : SurfaceDiagram B, D.IsLoopRemoval D' ∧
      x = Finsupp.single (Quot.mk IsotopicB D) 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quot.mk IsotopicB D') 1}

/-- The link diagram `D` is a multicurve: it has no crossing, and none of its connected
components is a contractible loop, that is the image of an embedding of the circle which is
homotopic in the surface to a constant map.  Its components are simple closed curves and arcs
with ends on the boundary; the empty diagram is a multicurve.  Arcs are not restricted: a
multicurve may contain arcs parallel to the boundary, so it need not be reduced in the sense of
Przytycki and Sikora.

See more: przytycki-sikora-skein-algebras-surfaces p.5 -/
def IsMulticurve (D : SurfaceDiagram B) : Prop :=
  D.crossings = ∅ ∧
    ∀ p ∈ D.carrier, ¬ ∃ γ : C(Circle, F), Topology.IsEmbedding γ ∧
      Set.range γ = connectedComponentIn D.carrier p ∧ γ.Nullhomotopic

end SurfaceDiagram

/-- The Kauffman bracket skein module of the marked surface `(F, B)` over the commutative ring
`R` at the unit `A`, in its diagram form.  It is the module of the framed links in the thickened
surface with ends over `B`, modulo the skein relations (`Skein.MarkedSkeinModule`): if the boundary
components with marked points are compact, as they are on a compact surface, there is exactly one
linear isomorphism that takes each link to each of its diagrams
(`MixedLemmas.Skein.existsUnique_linearEquiv_markedSkeinModule`).  Without this condition there is
still an injective linear map that does so (`MixedLemmas.Skein.exists_linearMap_of_isDrawnBy`).

The module is obtained from the free `R`-module on the isotopy classes of link diagrams on
`(F, B)`, the empty diagram included, by dividing by the submodule generated by the expressions
`D - A D_A - A⁻¹ D_B`, one for each Kauffman triple, and `D + (A² + A⁻²) D'`, one for each diagram
`D` and each diagram `D'` obtained from it by removing a trivial loop.

See more: przytycki-sikora-skein-algebras-surfaces p.1
See more: przytycki-fundamentals-kbsm p.9
See more: muller-skein-cluster-marked-surfaces p.10
Convention: diagram form (Muller, Remark 2.3): diagrams up to surface isotopy, Reidemeister moves not imposed, as the relations imply the second and third and give -A^3 or -A^-3 for a kink; the `A`-smoothing joins the two marked corners, those swept counterclockwise by the over strand. -/
def DiagramSkeinModule (R : Type*) [CommRing R] (A : Rˣ) (B : Set F) : ModuleCat R :=
  ModuleCat.of R ((DiagramClass B →₀ R) ⧸ Submodule.span R (SurfaceDiagram.relators R A B))

namespace DiagramSkeinModule

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a link diagram in the skein module of the marked surface, the skein space of
diagrams: the image, in the quotient that defines the module, of the basis vector of the free
module at the isotopy class of the diagram.

See more: przytycki-fundamentals-kbsm p.9 -/
def mk (D : SurfaceDiagram B) : DiagramSkeinModule R A B :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk SurfaceDiagram.IsotopicB D) 1)

end DiagramSkeinModule

/-- An isotopy class of multicurves on the marked surface `(F, B)`: a set of link diagrams that
consists of all the multicurves isotopic to one multicurve.  The terms of this type are the
isotopy classes of multicurves; `D ∈ c` says that the diagram `D` belongs to the class `c`.  On an
oriented surface without marked points these are the isotopy classes of multicurves as subsets of
the surface (`SharedLemmasB.existsUnique_equiv_surfaceMulticurveClass`).

See more: przytycki-sikora-skein-algebras-surfaces p.5 -/
structure MulticurveClass (B : Set F) where
  /-- The multicurves in the class. -/
  carrier : Set (SurfaceDiagram B)
  /-- The class consists of all the multicurves isotopic to one multicurve. -/
  exists_eq : ∃ D : SurfaceDiagram B, D.IsMulticurve ∧
    carrier = {D' | D'.IsMulticurve ∧ D.IsotopicB D'}

/-- A link diagram is a member of an isotopy class of multicurves when it is one of the
multicurves in the class. -/
instance : Membership (SurfaceDiagram B) (MulticurveClass B) where
  mem c D := D ∈ c.carrier

end Skein
