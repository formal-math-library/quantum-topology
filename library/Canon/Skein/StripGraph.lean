/-
Coloured banded graphs in a surface and their skein elements.
-/
import Canon.Skein.Algebra
import Canon.Skein.CableCentre
import Canon.Skein.Relative
import Canon.TemperleyLieb.JonesWenzl
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Skein elements of coloured banded graphs

A banded graph in a surface is a thickening of a graph: a disc for every vertex and a strip for
every edge, which meets the discs in its two ends.  When the edges are coloured by natural
numbers, the edge of colour `n` becomes `n` parallel strands with the Jones–Wenzl idempotent
`f_n` inserted, and at a vertex the strands are joined in the disc without crossings and without
turning back to their own edge.  Expanding the idempotents in Temperley–Lieb diagrams gives a
combination of systems of disjoint curves in the surface: an element of its skein algebra.  When
univalent vertices stand for coloured points, the combination is one of systems of disjoint curves
and arcs in the neighbourhood of the graph, cut off at the points: an element of a relative skein
module.

## Main definitions

* `Skein.StripGraph F nV nE`: banded graphs in the surface `F` with `nV` vertices of valence at
  most three and `nE` edges; `Skein.StripGraph.support`, the union of its discs and strips.
* `Skein.StripGraph.IsState G colour D C`: the system of curves `C` is a state of the coloured
  graph, the edge `e` carrying the Temperley–Lieb diagram `D e`.
* `Skein.StripGraph.IsColouredSkein G o A colour x`: the skein `x` is the element of the coloured
  graph.
* `Skein.StripGraph.pointSurface G`: the neighbourhood of the graph cut off at its univalent
  vertices, which stand for the coloured points.
* `Skein.StripGraph.IsColouredRelSkein G o A colour ξ x`: the relative skein `x` is the element
  of the coloured graph with coloured points `ξ`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A **banded graph in a surface**, with vertices `Fin nV` of valence at most three and edges
`Fin nE`, loops allowed: the edge `e` runs from the vertex `ends e false` to `ends e true`; a
vertex is a closed disc, and an edge a smoothly embedded strip `strip e '' ([0, 1] × [-1, 1])`
which meets the discs only in its two ends, `t = 0` in the disc of `ends e false` and `t = 1` in
the disc of `ends e true`.

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the band of the source is the surface's own, so the graph is given by its neighbourhood in the surface; vertices of valence one and two are allowed, the latter to give a loop without trivalent vertices. -/
structure StripGraph (nV nE : ℕ) where
  /-- The ends of an edge: `false` is its beginning and `true` its end. -/
  ends : Fin nE → Bool → Fin nV
  /-- The disc of a vertex. -/
  disc : Fin nV → Set F
  /-- The strip of an edge, on `[0, 1] × [-1, 1]`. -/
  strip : Fin nE → ℝ × ℝ → F
  /-- A vertex has valence at most three. -/
  valence_le : ∀ v, (Finset.univ.filter fun h : Fin nE × Bool => ends h.1 h.2 = v).card ≤ 3
  /-- The discs are closed discs. -/
  disc_homeomorph : ∀ v,
    Nonempty (disc v ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  /-- The discs are pairwise disjoint. -/
  disjoint_disc : ∀ v w, v ≠ w → Disjoint (disc v) (disc w)
  /-- The strips are smooth. -/
  contMDiffOn_strip : ∀ e,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (strip e) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The strips are immersed. -/
  mfderivWithin_strip_injective : ∀ e, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (strip e) (Icc 0 1 ×ˢ Icc (-1) 1) q)
  /-- The strips are embedded and pairwise disjoint. -/
  strip_injective : ∀ e e', ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, strip e q = strip e' q' → e = e' ∧ q = q'
  /-- A strip meets a disc exactly in those of its ends that are at that vertex. -/
  strip_inter_disc : ∀ e v, strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ disc v =
    {x | ∃ b, ends e b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1, strip e (if b then 1 else 0, s) = x}

namespace StripGraph

variable {F} {nV nE : ℕ} (G : StripGraph F nV nE)

/-- The edges at a vertex, with multiplicity: the half-edges that end there. -/
def halfEdges (v : Fin nV) : Finset (Fin nE × Bool) :=
  Finset.univ.filter fun h => G.ends h.1 h.2 = v

/-- The union of the discs and strips of the graph. -/
def support : Set F :=
  (⋃ v, G.disc v) ∪ ⋃ e, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)

/-- The point of the strand `k` of the edge `e`, cabled into `colour e` strands, on the end `b`
of the edge. -/
def endPoint (colour : Fin nE → ℕ) (e : Fin nE) (b : Bool) (k : Fin (colour e)) : F :=
  G.strip e (if b then 1 else 0, cableCentre (colour e) k)

/-- The point on the boundary of the strip of `e` of a boundary point of a Temperley–Lieb
diagram: bottom points are at the beginning of the edge and top points at its end. -/
def diagramPoint (colour : Fin nE → ℕ) (e : Fin nE) :
    Fin (colour e) ⊕ Fin (colour e) → F :=
  Sum.elim (G.endPoint colour e false) (G.endPoint colour e true)

/-- The points at which the cables of the edges at the vertex `v` enter its disc. -/
def vertexPoints (colour : Fin nE → ℕ) (v : Fin nV) : Set F :=
  {x | ∃ h ∈ G.halfEdges v, ∃ k, G.endPoint colour h.1 h.2 k = x}

/-- The system of curves `C` is a state of the coloured graph with the diagram `D e` on the edge
`e`: it lies in the graph and crosses the two ends of each strip in the points of the cable; in
the strip of `e` it consists of arcs between these points, paired as `D e` pairs them; and in a
disc it consists of arcs between the points of the cables there, none joining two points of the
same half-edge.  These conditions determine `C` up to isotopy in the graph. -/
def IsState (colour : Fin nE → ℕ) (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e))
    (C : Set F) : Prop :=
  C ⊆ G.support ∧
  (∀ e b, C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 =
    range (G.endPoint colour e b)) ∧
  (∀ e, ∀ x ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1), ∃ a,
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
        range (G.diagramPoint colour e) =
      {G.diagramPoint colour e a, G.diagramPoint colour e ((D e).1 a)}) ∧
  ∀ v, ∀ x ∈ C ∩ G.disc v, ∃ h ∈ G.halfEdges v, ∃ h' ∈ G.halfEdges v, h ≠ h' ∧ ∃ k k',
    connectedComponentIn (C ∩ G.disc v) x ∩ G.vertexPoints colour v =
      {G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'}

/-- The skein `x` is the element of the **coloured banded graph**: the edge of colour `n` is
cabled by the Jones–Wenzl idempotent `f_n` and the cables are joined at the vertices without
crossings or turnbacks.  So `x` is the sum, over the choices of a Temperley–Lieb diagram on each
edge, of the product of their coefficients in the idempotents times the class of a state, a
system of disjoint curves with its framing parallel to the surface.

This is the element of the absolute module `K(M)`, as for the bases of surfaces without coloured
points: an edge or point coloured zero is the same as none.  Graphs that end in points of positive
colour give tangles, which are no elements of `K(M)`: their elements in the relative module
`K(M, ℓ(∂M))` are those of `Skein.StripGraph.IsColouredRelSkein`.

See more: gilmer-masbaum-integral-lattices-tqft p.7
See more: gilmer-masbaum-integral-lattices-tqft p.5
Convention: loop value `-A² - A⁻²`; framings parallel to the surface, bands standing over the curves; absolute skein module, so univalent vertices have colour zero (positive colours need a relative module); meant for colours admissible at each vertex, elsewhere the defaults of `jonesWenzl`. -/
def IsColouredSkein [IsManifold (𝓡 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡 2) F)
    (A : ℂˣ) (colour : Fin nE → ℕ) (x : SkeinModule (thickenedOrientation o) ℂ A) : Prop :=
  ∃ L : (∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) →
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
    (∀ D, ∃ C, G.IsState colour D C ∧ (L D : Set (F × ℝ)) = C ×ˢ Icc (-1) 1) ∧
    x = ∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
        (colour e)).repr (TemperleyLiebB.jonesWenzl ℂ _ (colour e)) (D e)) •
      SkeinModule.mk (thickenedOrientation o) ℂ A (L D)

/-- The surface `P` of a banded graph whose univalent vertices stand for points on the boundary:
the union of its strips and of the discs of the other vertices.  The end of the strip at a
univalent vertex is then a segment of the frontier of `P`. -/
def pointSurface : Set F :=
  (⋃ v, ⋃ (_ : (G.halfEdges v).card ≠ 1), G.disc v) ∪
    ⋃ e, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)

/-- The ends of edges at univalent vertices: the banded points in which the graph ends. -/
def pointEnds : Finset (Fin nE × Bool) :=
  Finset.univ.filter fun h => (G.halfEdges (G.ends h.1 h.2)).card = 1

/-- The maps `ξ` are the **cables of the coloured points** of the graph: the end of colour `c` of
an edge at a univalent vertex gives `c` framed points at height zero, the intervals of the strands
of its cable, each run in one of its two directions. -/
def IsPointCable (colour : Fin nE → ℕ) {k : ℕ} (ξ : Fin k → ℝ → F × ℝ) : Prop :=
  ∃ φ : Fin k ≃ Σ h : G.pointEnds, Fin (colour h.1.1), ∀ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t =
      (G.strip (φ i).1.1.1 (if (φ i).1.1.2 then 1 else 0, cableStrand _ (φ i).2 (σ * t)), 0)

/-- The system `C` of curves and arcs is a state, with the diagram `D e` on the edge `e`, of the
coloured graph whose univalent vertices stand for points: it lies in `G.pointSurface`, crosses
the ends of the strips in the points of the cables, is paired in each strip as its diagram says,
and in the disc of each other vertex as in `Skein.StripGraph.IsState`.  So its arcs end in the
cables of the points. -/
def IsTangleState (colour : Fin nE → ℕ) (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e))
    (C : Set F) : Prop :=
  C ⊆ G.pointSurface ∧
  (∀ e b, C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 =
    range (G.endPoint colour e b)) ∧
  (∀ e, ∀ x ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1), ∃ a,
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
        range (G.diagramPoint colour e) =
      {G.diagramPoint colour e a, G.diagramPoint colour e ((D e).1 a)}) ∧
  ∀ v, (G.halfEdges v).card ≠ 1 → ∀ x ∈ C ∩ G.disc v,
    ∃ h ∈ G.halfEdges v, ∃ h' ∈ G.halfEdges v, h ≠ h' ∧ ∃ k k',
      connectedComponentIn (C ∩ G.disc v) x ∩ G.vertexPoints colour v =
        {G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'}

/-- The relative skein `x` is the element of the **coloured banded graph with coloured points**.
The graph ends in the univalent vertices, on the boundary of the thickened surface
`M = P × [-1, 1]`, `P = G.pointSurface`, in the coloured banded points whose cables are `ξ`.
Expanded as in `Skein.StripGraph.IsColouredSkein`, the graph is a combination of tangles of `M`
which end in these cables, flat bands at height zero over the states, hence an element of the
relative module `K(M, ℓ(∂M))`.  Without univalent vertices the states are those of
`Skein.StripGraph.IsState`.

See more: gilmer-masbaum-integral-lattices-tqft p.5
See more: gilmer-masbaum-integral-lattices-tqft p.7
See more: gilmer-masbaum-integral-lattices-tqft p.9
Convention: univalent vertices are the points, at level 0 (source 1/2); `P`: graph's neighbourhood cut off at them; framed points directed (as `Skein.IsRelFramingOf`), unfit directions give no element; loop value `-A² - A⁻²`; meant for admissible colours, else `jonesWenzl` defaults. -/
def IsColouredRelSkein [IsManifold (𝓡 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡 2) F)
    (A : ℂˣ) (colour : Fin nE → ℕ) {k : ℕ} (ξ : Fin k → ℝ → F × ℝ)
    (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A) :
    Prop :=
  G.IsPointCable colour ξ ∧
  ∃ L : (∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) → Set (F × ℝ),
    (∀ D, L D ⊆ univ ×ˢ {0} ∧ ∃ C, G.IsTangleState colour D C ∧
      IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ (L D)
        (C ×ˢ {0})) ∧
    x = ∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
        (colour e)).repr (TemperleyLiebB.jonesWenzl ℂ _ (colour e)) (D e)) •
      RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A (L D)

end StripGraph

end Skein
