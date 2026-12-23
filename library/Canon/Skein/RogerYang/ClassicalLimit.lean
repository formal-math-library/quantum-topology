/-
The skein algebra of arcs and links of Roger and Yang at `q ^ (1/2) = 1`.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Stack.Relators
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The classical limit of the skein algebra of arcs and links

At `q ^ (1/2) = 1` the four relations of Roger and Yang lose their powers of `q`: a crossing is
the sum of its two smoothings, `v` times a link with two consecutive ends at the puncture `v` is
the sum of the two resolutions, a trivial loop is `-2` and a loop around a puncture is `2`.  The
classical limit is the algebra of isotopy classes of links under stacking divided by the two-sided
ideal of these relations.  As the relations are stable under stacking, its module is the skein
module at `q ^ (1/2) = 1`; this is proved in
`Canon.Skein.RogerYang.ClassicalLimit.Sanity`.

## Main definitions

* `Skein.RogerYang.ClassicalLimit o R u`: the classical limit, an `R`-algebra.
* `Skein.RogerYang.ClassicalLimit.mk o R u L`: the class of a link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (u : V → Rˣ)

/-- The classical limit `C(Σ)` of the skein algebra of arcs and links: the skein algebra with
`q ^ (1/2)` set equal to `1`.  It is the `R`-algebra of the isotopy classes of generalized framed
links, stacking being the product and the empty link the unit, divided by the two-sided ideal of
the four relations `Skein.RogerYang.relators` at `s = 1`.

On a punctured surface with a hyperbolic structure it is isomorphic to the algebra of generalized
curves on the surface, with union as product, by an isomorphism that sends the class of a link to
its projection: `FurtherTheory.RogerYang.exists_algEquiv_curveAlgebra_of_isPuncturedSurface`.

See more: moon-wong-consequences-compatibility-skein p.2
Convention: `q^(1/2) = 1` (the source writes `q = 1`); stacked links stand for the curve algebra's curves and union (Roger–Yang's isomorphism); any coefficient ring with a unit `u v` per puncture, `ℤ[v^±]` in the source; commutativity is a theorem, not part of the definition. -/
def ClassicalLimit : Type _ :=
  RingQuot fun x y : MonoidAlgebra R (LinkClass V) =>
    (x - y).coeff ∈ relators o R (1 : Rˣ) u
deriving Ring, Algebra R

/-- The element of the classical limit that a generalized framed link represents.  These elements
generate the algebra; the source's homomorphism onto the algebra of curves, with the skein algebra
for its domain, is `Skein.RogerYang.ClassicalLimit.projection`.  Under the isomorphism of the
classical limit with the algebra of curves this element is the projection of the link:
`FurtherTheory.RogerYang.exists_algEquiv_curveAlgebra_of_isPuncturedSurface`.

See more: moon-wong-roger-yang-skein p.38
See more: roger-yang-skein-algebra-arcs p.9
Convention: the class of one link, a generator of the algebra, in the quotient at `q^(1/2) = 1`; there it stands for the projection of the link in the algebra of curves, `h` is 0 and the puncture variables are coefficients. In full: the source's map `p` sends a link to its projection in the curve algebra; here its target is the skein algebra at `q^(1/2) = 1`, identified with that algebra by Roger–Yang's proposition. -/
def ClassicalLimit.mk (L : Link V) : ClassicalLimit o R u :=
  RingQuot.mkAlgHom R _ (MonoidAlgebra.of R (LinkClass V) (LinkClass.mk L))

end Skein.RogerYang
