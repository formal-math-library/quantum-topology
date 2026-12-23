/-
The Kauffman bracket skein module of a marked 3-manifold, spanned by N-links.
-/
import Canon.Skein.NLink
import Canon.Skein.TangleRelations

/-!
# The skein module of a marked 3-manifold

Let `(M, N)` be a marked 3-manifold.  Its skein module, introduced by Lê, is built from the
`N`-links of `M` (`Skein.NLink`): framed links some of whose components are arcs ending on the
marking `N`.  One takes the free module on the `N`-links up to deformation through `N`-links and
divides by three families of relations: the skein relation of the Kauffman bracket, the relation
replacing an unknotted loop by a scalar, and the relation killing every `N`-link one of whose
arcs can be pushed into the marking across a disc.

The local pictures of the first two relations are placed in the 3-manifold by oriented coordinate
balls (`Skein.IsOrientedBall`), and their ribbons stand vertically in the chart: the framing
points along the third coordinate, towards a viewer who looks down on the plane of the first two.

## Main definitions

* `Skein.ribbonLoop`: the vertical ribbon over a round circle, the standard unknotted loop.
* `Skein.NLink.Isotopic`, `Skein.NLink.Class`: deformation through `N`-links, and the type of
  classes of `N`-links under it.
* `Skein.NLink.IsSkeinTriple S L LA LB`: a crossing of an `N`-link and its two smoothings.
* `Skein.NLink.IsTrivialLoopUnion S L' L`: `L` is `L'` together with an unknotted loop.
* `Skein.NLink.IsTrivialArcUnion S L' L`: `L` is `L'` together with a trivial arc.
* `Skein.NLinkSkein S R q`: the skein module of the marked 3-manifold, an `R`-module.
* `Skein.NLinkSkein.mk S R q L`: the class of the `N`-link `L`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The standard unknotted loop with its framing, as a ribbon in `ℝ³` with coordinates
`(x, y, z) = (p 0, p 1, p 2)`: the part `|z| ≤ 1/2` of the cylinder over the circle
`x² + y² = 9/4` of the plane `z = 0`.  Its middle line is that circle, of radius `3/2`, which
bounds the flat disc `x² + y² ≤ 9/4`, `z = 0`, and the ribbon stands at a right angle to this
disc.  The ribbon and the disc lie inside the standard ball. -/
def ribbonLoop : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 * p 0 + p 1 * p 1 = 9 / 4 ∧ |p 2| ≤ 1 / 2}

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-- Two `N`-links are *`N`-isotopic* if one can be deformed into the other through `N`-links:
there are parametrisations of bands `c u i` and `a u j`, smooth in the real parameter `u`
jointly with the two variables of the bands, which for every `u` in `[0, 1]` parametrise the
bands of an `N`-link, of the first one at `u = 0` and of the second one at `u = 1`.  The number
of closed components and the number of arcs do not change, the ends of the arcs may slide along
the marking, and the space around the links is not moved. -/
def NLink.Isotopic {S : MarkedThreeManifold M N} (L L' : NLink S) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → M) (a : ℝ → Fin m → ℝ × ℝ → M),
    IsSmoothBandDeformation (𝓡∂ 3) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsNLinkParam S (c u) (a u)) ∧
    L.carrier = bandSystemSet (c 0) (a 0) ∧ L'.carrier = bandSystemSet (c 1) (a 1)

/-- The type of `N`-isotopy classes of `N`-links of the marked 3-manifold `S`: the quotient of
the type of `N`-links by the equivalence relation that `N`-isotopy generates. -/
abbrev NLink.Class (S : MarkedThreeManifold M N) : Type _ :=
  Quot (NLink.Isotopic (S := S))

/-- The `N`-links `L`, `LA`, `LB` form a skein triple: `L` has a crossing, and `LA`, `LB` are
its two smoothings.  There is an oriented coordinate ball `φ` of `M` such that the three
`N`-links are the same outside the image of the standard ball, and inside it they are the images
of the standard crossing of two vertical ribbons, of its `A`-smoothing and of its `B`-smoothing.
Moreover the two ribbons of the crossing are pieces of bands of `L` run through lengthwise
(`Skein.IsCrossStrip` for a closed component, `Skein.IsArcCrossStrip` for an arc): two strands
of `L` itself cross inside the ball.

In the chart the ribbons stand vertically, so that the framing points towards a viewer looking
down the third axis, and the ribbon over the first axis passes above the ribbon over the second
one.  The `A`-smoothing joins each end of the upper strand to the end of the lower strand that
comes next clockwise for this viewer: it merges the two regions swept by the upper strand when
it is turned counterclockwise onto the lower one.  The `B`-smoothing joins the ends the other
way.  Since the ball is oriented, these notions depend on the orientation of `M` only. -/
def NLink.IsSkeinTriple (S : MarkedThreeManifold M N) (L LA LB : NLink S) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall S.orientation φ ∧
    (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M),
      IsNLinkParam S c a ∧ L.carrier = bandSystemSet c a ∧
      (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
    L.carrier ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
    LA.carrier ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
    LB.carrier ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
    L.carrier \ φ '' standardBall = LA.carrier \ φ '' standardBall ∧
    L.carrier \ φ '' standardBall = LB.carrier \ φ '' standardBall

/-- The `N`-link `L` is the disjoint union of the `N`-link `L'` and a trivial loop: a closed
component which bounds a disc that `L'` does not meet, framed at a right angle to the disc.
There is an oriented coordinate ball `φ` of `M` such that the image of the standard ball does
not meet `L'`, and `L` is the union of `L'` and the image of the standard loop
`Skein.ribbonLoop`, the vertical ribbon over a circle which bounds a flat disc in the standard
ball. -/
def NLink.IsTrivialLoopUnion (S : MarkedThreeManifold M N) (L' L : NLink S) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall S.orientation φ ∧
    Disjoint (φ '' standardBall) L'.carrier ∧ L.carrier = L'.carrier ∪ φ '' ribbonLoop

/-- The `N`-link `L` is the disjoint union of the `N`-link `L'` and a trivial arc: an arc which,
together with a piece of the marking `N`, bounds a disc that `L'` does not meet.

Precisely, `L` has a parametrisation by bands `c i` and `a j` such that `L'` consists of all the
bands but one rectangle `a j`, and there is a continuous map `D` from the square
`[0, 1] × [0, 1]` to `M` with the following properties.  Its top edge `t ↦ D (t, 1)` is the
middle line `t ↦ a j (t, 0)` of the removed band, which is the arc; its bottom edge
`t ↦ D (t, 0)` lies in `N`; each of the two sides `t = 0` and `t = 1` is sent to a single point,
an end point of the arc; apart from this `D` is injective; and the image of `D` does not meet
`L'`.  The image of `D` is then a closed disc in the complement of `L'`, whose boundary circle
is made of the arc and of the bottom edge, a piece of `N` between the two end points of the
arc. -/
def NLink.IsTrivialArcUnion (S : MarkedThreeManifold M N) (L' L : NLink S) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) (j : Fin m) (D : ℝ × ℝ → M),
    IsNLinkParam S c a ∧ L.carrier = bandSystemSet c a ∧
    L'.carrier = bandSystemSet c a \ a j '' bandRect ∧
    ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = a j (t, 0) ∧ D (t, 0) ∈ N) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = a j (0, 0) ∧ D (1, u) = a j (1, 0)) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, D p = D p' →
      p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1))) ∧
    Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) L'.carrier

/-- The generators of the submodule of relations of the skein module of a marked 3-manifold, in
the free module on the `N`-isotopy classes of `N`-links: the expressions `L - q L_A - q⁻¹ L_B`
for the skein triples `(L, L_A, L_B)`, the expressions `L + (q² + q⁻²) L'` for the unions `L` of
an `N`-link `L'` and a trivial loop, and the classes of the unions of an `N`-link and a trivial
arc. -/
def nLinkSkeinRelators (S : MarkedThreeManifold M N) (R : Type*) [CommRing R] (q : Rˣ) :
    Set (NLink.Class S →₀ R) :=
  {x | ∃ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB ∧
      x = Finsupp.single (Quot.mk _ L) 1 - (q : R) • Finsupp.single (Quot.mk _ LA) 1 -
        ((q⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ LB) 1} ∪
    {x | ∃ L' L : NLink S, NLink.IsTrivialLoopUnion S L' L ∧
      x = Finsupp.single (Quot.mk _ L) 1 +
        ((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quot.mk _ L') 1} ∪
    {x | ∃ L' L : NLink S, NLink.IsTrivialArcUnion S L' L ∧
      x = Finsupp.single (Quot.mk _ L) 1}

/-- The **Kauffman bracket skein module** `𝒮(M, N)` of the marked 3-manifold `(M, N)`, over the
commutative ring `R` at the unit `q`: the free `R`-module on the `N`-isotopy classes of
`N`-links of `M`, the empty one included, divided by the submodule spanned by three kinds of
elements.

* The skein relation `L = q L_A + q⁻¹ L_B`, for three `N`-links which are the same outside a
  ball and in it are a crossing of two strands, seen with the framing pointing to the viewer,
  and its two smoothings: `L_A` is the positive one, the `A`-smoothing of the Kauffman bracket,
  and `L_B` the negative one, the `B`-smoothing (`Skein.NLink.IsSkeinTriple`).
* The trivial loop relation `L' ⊔ O = -(q² + q⁻²) L'`, for an `N`-link `L'` and a loop `O` which
  bounds a disc that `L'` does not meet and is framed at a right angle to the disc
  (`Skein.NLink.IsTrivialLoopUnion`); for empty `L'` the loop alone is `-(q² + q⁻²)` times the
  empty `N`-link.
* The trivial arc relation `L' ⊔ a = 0`, for an `N`-link `L'` and an arc `a` which together with
  a piece of `N` bounds a disc that `L'` does not meet (`Skein.NLink.IsTrivialArcUnion`).

Two `N`-links are `N`-isotopic when one is deformed into the other through `N`-links
(`Skein.NLink.Isotopic`).

See more: le-quantum-teichmuller-trace-map p.6
See more: le-quantum-teichmuller-trace-map p.7
See more: le-quantum-teichmuller-trace-map p.6
See more: le-quantum-teichmuller-trace-map p.7
Convention: wider than the source, R is any commutative ring and q any unit, the source's being ℤ with q^{±1/8} adjoined and its q; links are given by bands and isotopies are smooth families; the balls are oriented coordinate cubes with vertical ribbons; the disc of a trivial arc is a topological disc. -/
def NLinkSkein (S : MarkedThreeManifold M N) (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  (NLink.Class S →₀ R) ⧸ Submodule.span R (nLinkSkeinRelators S R q)
deriving AddCommGroup, Module R

/-- The class of an `N`-link in the skein module of the marked 3-manifold: the element that the
`N`-link represents. -/
def NLinkSkein.mk (S : MarkedThreeManifold M N) (R : Type*) [CommRing R] (q : Rˣ)
    (L : NLink S) : NLinkSkein S R q :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

end Skein
