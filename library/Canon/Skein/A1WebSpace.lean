/-
The A1-web space of a surface with marked boundary points: the Kauffman bracket skein module.
-/
import Canon.Skein.DiagramSkein
import Canon.Surface.Curve

/-!
# The A1-web space of a surface with marked boundary points

Let `F` be a surface, modelled on the closed half-plane so that it may have a boundary and not
assumed orientable, and let `B` be a set of marked points on its boundary.  An A1-web in `(F, B)`
is a graph drawn on `F`, without orientation, all of whose inner vertices are crossings and whose
outer vertices are the points of `B`: an unoriented tangle diagram on `F` with the ends `B`.  For
a ring `R` and a unit `A` of `R`, the A1-web space of Sikora and Westbury, which is the Kauffman
bracket skein module of `(F, B)`, is the free `R`-module on the A1-webs, taken up to the
isotopies of `F` that fix the points of `B`, divided by the crossing relation and by the relation
that erases a trivial loop.

A web is recorded as the link diagrams of `Canon.Skein.SurfaceDiagram` are: by its image, a
compact subset of `F`, and by a marked pair of opposite corners at each crossing.  The marked
pair is the pair of corners that the over strand sweeps when it is turned counterclockwise, and
these are the corners that the smoothing with the coefficient `A` joins.  Seen in coordinates of
the other orientation the other strand is the over strand and the marked pair is the same, so no
orientation of the surface is needed.

## Main definitions

* `Skein.A1WebSpace.IsWeb B K m`, `Skein.A1WebSpace.Web B`: the A1-webs in `(F, B)`, with their
  images `Web.carrier` and their marked corners `Web.mark`.
* `Skein.A1WebSpace.Web.Isotopic`, `Skein.A1WebSpace.WebClass B`: isotopy of webs by isotopies
  of `F` that fix `B`, and the isotopy classes.
* `Skein.A1WebSpace.Web.IsCrossingTriple W WA WB`: `WA` and `WB` are the two smoothings of `W`
  at one of its crossings.
* `Skein.A1WebSpace.Web.IsLoopErasure W W'`: `W'` is `W` with a trivial loop erased.
* `Skein.A1WebSpace R A B`: the A1-web space, a term of `ModuleCat R`.
* `Skein.A1WebSpace.mk R A W`: the class of the web `W`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

namespace A1WebSpace

/-- The germ of the empty set at a point of the surface: the marked corners of a web at a point
that is not one of its crossings. -/
def noMark (p : F) : Filter.Germ (𝓝 p) Prop :=
  ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)

/-- The subset `K` of the surface `F`, with a germ `m p` of a subset of `F` at every point `p`
of `F`, is an A1-web in `(F, B)`: a graph on `F` without orientation whose inner vertices are
crossings and whose outer vertices are the points of `B`.

The set `K` is the image of the graph.  It is compact, and near each of its points it is, in
smooth local coordinates, a smooth arc (a point of an edge), a transverse crossing of two smooth
arcs (an inner vertex), or the end of a smooth arc on the boundary of `F` (an outer vertex).
The germ `m p` is, at a crossing `p`, one of the two pairs of opposite corners between the two
strands, which records the over strand: it is the strand that sweeps this pair of corners when
it is turned counterclockwise.  At all other points of `F` the germ is that of the empty set.
The points at which `K` ends are the points of `B`, all of them. -/
def IsWeb (B K : Set F) (m : (p : F) → Filter.Germ (𝓝 p) Prop) : Prop :=
  IsCompact K ∧
    (∀ p ∈ K, SurfaceDiagram.IsArcAt K p ∨ SurfaceDiagram.IsCrossingAt K p (m p) ∨
      SurfaceDiagram.IsEndAt K p) ∧
    (∀ p, ¬ SurfaceDiagram.IsCrossingAt K p (m p) → m p = noMark p) ∧
    ∀ p, SurfaceDiagram.IsEndAt K p ↔ p ∈ B

/-- The type of the A1-webs in `(F, B)`: the pairs of a subset of the surface `F` and a family
of germs of subsets of `F`, one at each point, that form an A1-web in `(F, B)`.  When `B` is
empty, the empty web, with the empty subset, is one of them. -/
def Web (B : Set F) : Type _ :=
  {W : Set F × ((p : F) → Filter.Germ (𝓝 p) Prop) // IsWeb B W.1 W.2}

namespace Web

/-- The A1-web in `(F, B)` with the image `K` and the marked corners `m`. -/
def mk (K : Set F) (m : (p : F) → Filter.Germ (𝓝 p) Prop) (h : IsWeb B K m) : Web B :=
  ⟨(K, m), h⟩

/-- The image of an A1-web: the union of its edges and vertices, a compact subset of the
surface. -/
def carrier (W : Web B) : Set F :=
  W.1.1

/-- The marked corners of an A1-web: at a crossing the germ of the pair of opposite corners that
the over strand sweeps when it is turned counterclockwise, at every other point of the surface
the germ of the empty set. -/
def mark (W : Web B) (p : F) : Filter.Germ (𝓝 p) Prop :=
  W.1.2 p

/-- Two A1-webs `W` and `W'` in `(F, B)` are isotopic: an isotopy of the surface, which starts
at the identity and keeps every point of `B` fixed at all times, carries `W` onto `W'`, crossings
to crossings with their over and under strands.  The isotopy is given as a diffeomorphism `Φ` of
`ℝ × F` which preserves the first coordinate, the time, so that each of its maps
`p ↦ (Φ (t, p)).2` is a diffeomorphism of `F`.  The map at time `1` carries the image of `W`
onto that of `W'` and the marked corners of `W` to those of `W'`: whenever a set represents the
marked corners of `W'` at the image of a point `p`, its preimage represents those of `W` at `p`.
The time runs over the whole real line; only the times `0` and `1` are used. -/
def Isotopic (W W' : Web B) : Prop :=
  ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
    (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧ (∀ t, ∀ b ∈ B, Φ (t, b) = (t, b)) ∧
    (fun p => (Φ (1, p)).2) '' W.carrier = W'.carrier ∧
    ∀ (p : F) (N : Set F),
      W'.mark (Φ (1, p)).2 = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (Φ (1, p)).2) Prop) →
      W.mark p = ((fun q => (Φ (1, q)).2 ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)

/-- The closed disc of radius two about the origin of the plane.  Outside it the two standard
smoothings of the cross are the cross, the union of the two coordinate axes. -/
def smoothingDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 2

/-- The A1-webs `W`, `WA`, `WB` form a crossing triple: `WA` and `WB` are the two smoothings of
`W` at one of its crossings, and `WA` is the one that joins the two marked corners.  There are
a crossing `p` of `W` and smooth local coordinates with values in the plane, centred at `p`,
whose image contains the closed disc of radius two, in which `W` is the union of the two
coordinate axes with the first and the third quadrant as its marked pair of corners at `p`,
while `WA` is the standard smoothing that joins the first quadrant to the third and `WB` the
standard smoothing that joins the second quadrant to the fourth.  Outside these coordinates the
three webs coincide, and at all points other than `p` they have the same marked corners.  In
these coordinates the first axis is the over strand: turned counterclockwise it sweeps the first
and the third quadrant.  In the coordinates with the two axes exchanged, which have the other
orientation, the pictures are the same and the other strand is the over strand. -/
def IsCrossingTriple (W WA WB : Web B) : Prop :=
  ∃ (p : F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))),
    SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧ smoothingDisc ⊆ e.target ∧
    e '' (W.carrier ∩ e.source) = {x | x 0 = 0 ∨ x 1 = 0} ∩ e.target ∧
    W.mark p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) ∧
    e '' (WA.carrier ∩ e.source) = SurfaceDiagram.smoothingA ∩ e.target ∧
    e '' (WB.carrier ∩ e.source) = SurfaceDiagram.smoothingB ∩ e.target ∧
    WA.carrier \ e.source = W.carrier \ e.source ∧
    WB.carrier \ e.source = W.carrier \ e.source ∧
    ∀ q, q ≠ p → WA.mark q = W.mark q ∧ WB.mark q = W.mark q

/-- The A1-web `W'` is the A1-web `W` with a trivial loop erased: the image of `W` contains a
closed curve `C` that bounds a disc in the surface, and what is left of `W` when `C` is taken
away is the web `W'`, with the same marked corners.  As the rest is again a web, the curve `C`
meets no other part of `W` and passes through no crossing. -/
def IsLoopErasure (W W' : Web B) : Prop :=
  ∃ C : Set F, Surface.BoundsDisk C ∧ C ⊆ W.carrier ∧ W'.carrier = W.carrier \ C ∧
    W'.mark = W.mark

end Web

/-- The set of the A1-webs in `(F, B)` up to isotopy: the quotient of the type of A1-webs by the
equivalence relation that isotopy generates. -/
def WebClass (B : Set F) : Type _ :=
  Quot (Web.Isotopic (B := B))

/-- The generators of the submodule of relations in the free module on the isotopy classes of
A1-webs: the elements `W - A W_A - A⁻¹ W_B`, one for each crossing triple, and the elements
`W + (A² + A⁻²) W'`, one for each web `W` and each web `W'` obtained from it by erasing a trivial
loop. -/
def relators (R : Type*) [Ring R] (A : Rˣ) (B : Set F) : Set (WebClass B →₀ R) :=
  {x | ∃ W WA WB : Web B, W.IsCrossingTriple WA WB ∧
      x = Finsupp.single (Quot.mk Web.Isotopic W) 1 -
        (A : R) • Finsupp.single (Quot.mk Web.Isotopic WA) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk Web.Isotopic WB) 1} ∪
    {x | ∃ W W' : Web B, W.IsLoopErasure W' ∧
      x = Finsupp.single (Quot.mk Web.Isotopic W) 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quot.mk Web.Isotopic W') 1}

end A1WebSpace

/-- The **A1-web space** `A1(F, B, R)` of the surface `F` with the set `B` of marked points,
over the ring `R` with the unit `A`: the Kauffman bracket skein module of `(F, B)`.  It is the
`R`-module obtained from the free `R`-module on the A1-webs in `(F, B)`, taken up to the
isotopies of `F` that fix every point of `B`, by dividing by the submodule spanned by two kinds
of elements.  The first are `W - A W_A - A⁻¹ W_B` for a web `W` and its two smoothings at one
of its crossings, where `W_A` is the smoothing that joins the two corners swept by the over
strand when it is turned counterclockwise.  The second are `W + (A² + A⁻²) W'` for a web `W` and
the web `W'` obtained from it by erasing a trivial loop, a closed curve of `W` which bounds a
disc in `F` and meets no other part of `W`.  So a web with a crossing is `A` times its first
smoothing plus `A⁻¹` times its second, and a trivial loop is worth `-(A² + A⁻²)`; a lone trivial
loop is `-(A² + A⁻²)` times the empty web.  The surface need not be orientable.

See more: sikora-westbury-confluence p.16
See more: sikora-westbury-confluence p.16
Convention: a web is its image, smooth in local coordinates; the over strand of a crossing is recorded as the pair of opposite corners that it sweeps counterclockwise, the same for both local orientations. `B` may be any set of points of `F`: isotopies fix it, only boundary points can be ends. -/
def A1WebSpace [IsManifold (𝓡∂ 2) ∞ F] (R : Type*) [Ring R] (A : Rˣ) (B : Set F) : ModuleCat R :=
  ModuleCat.of R
    ((A1WebSpace.WebClass B →₀ R) ⧸ Submodule.span R (A1WebSpace.relators R A B))

/-- The class of an A1-web in the A1-web space: the image, in the quotient that defines the
space, of the basis vector of the free module at the isotopy class of the web. -/
def A1WebSpace.mk [IsManifold (𝓡∂ 2) ∞ F] (R : Type*) [Ring R] (A : Rˣ)
    (W : A1WebSpace.Web B) : A1WebSpace R A B :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk A1WebSpace.Web.Isotopic W) 1)

end Skein
