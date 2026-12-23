/-
Cutting an edge of a graph clasper into two edges whose new leaves are linked, after Habiro,
Claspers and finite type invariants of links, §2.
-/
import Canon.Clasper.Graph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting an edge of a clasper

An edge of a clasper may be cut into two edges: each half gets a new leaf at the place of the
cut, and the two new leaves form a Hopf link.  Surgery on the new clasper has the same result as
surgery on the old one.

The cut takes place in a window, a smoothly embedded open box which the clasper crosses in a flat
band inside the edge.  Outside the window nothing changes.  A point `(h, ζ)` of `ℝ × ℂ` has height
`h` over the point `ζ` of the plane of the band, which runs along the real axis.

## Main definitions

* `Published5.cutWindow`, `Published5.uncutBand`: the window, and the edge in it before the cut.
* `Published5.cutLeaf b`, `Published5.cutStub b`: the new leaves, and the ends of the two new
  edges in the window.
* `Published5.IsWindowChart o κ`: coordinates on a window in a manifold.
* `Published5.IsEdgeCut G e G'`: the graph clasper `G'` is made from `G` by cutting the edge `e`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published5

/-- The open box in which an edge is cut. -/
def cutWindow : Set (ℝ × ℂ) := {p | |p.1| < 1 ∧ |p.2.re| < 5 ∧ |p.2.im| < 3}

/-- The edge in the window before the cut: a flat band along the real axis. -/
def uncutBand : Set (ℝ × ℂ) := {p | p ∈ cutWindow ∧ p.1 = 0 ∧ |p.2.im| ≤ 21 / 10}

/-- The half turn of the window about its vertical axis, which exchanges the two halves of the
edge (for `true`), and the identity (for `false`). -/
def cutTurn (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ := if b then (p.1, -p.2) else p

/-- The two new leaves.  The first, for `false`, lies over an annulus about the point `-1`, with
radii `19/10` and `29/10`, cut off along three chords like the standard disc of a clasper; its
height over `ζ` is `Im ζ / 4`.  The second is the image of the first under the half turn, an
annulus about `1` with height `-Im ζ / 4`.  So the first leaf passes over the second where
`Im ζ > 0` and under it where `Im ζ < 0`, and they form a Hopf link. -/
def cutLeaf (b : Bool) : Set (ℝ × ℂ) :=
  cutTurn b '' {p | p.1 = p.2.im / 4 ∧ ((0 : ℝ), -(p.2 + 1)) ∈ Clasper.stdDisc ∧
    19 / 10 ≤ ‖p.2 + 1‖}

/-- The ends of the two new edges in the window.  The first, for `false`, leads from the old edge,
where `Re ζ ≤ -4`, to the chord `Re ζ = -3` of the first new leaf; in between it is tilted from
the horizontal plane into the plane of the leaf.  The second is its image under the half turn. -/
def cutStub (b : Bool) : Set (ℝ × ℂ) :=
  cutTurn b '' {p | p.1 = Real.smoothTransition (p.2.re + 4) * (p.2.im / 4) ∧
    -5 < p.2.re ∧ p.2.re ≤ -3 ∧ |p.2.im| ≤ 21 / 10}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The map `κ` gives coordinates on a window in the oriented manifold: it is smooth, injective and
orientation-preserving on the open box. -/
def IsWindowChart (o : Manifold.Orientation I M) (κ : ℝ × ℂ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ κ cutWindow ∧ Set.InjOn κ cutWindow ∧
    ∀ p ∈ cutWindow, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o κ p

/-- The graph clasper `G'` is made from the graph clasper `G` by **cutting the edge** `e` into two
edges, the new ends of which carry two new leaves forming a Hopf link.  For the two new edges
`f b` of `G'` and two systems `κ` and `κ'` of coordinates on one window, which agree outside a
compact part of it:

* the window does not meet `γ`, and it meets `G` in the flat band of `κ`, which lies in `e`;
* the leaves of `G'` are those of `G` and the two new leaves in the coordinates `κ'`;
* the disk-leaves and the nodes of `G'` are those of `G`;
* the edges of `G'` are those of `G`, with `e` replaced by the two edges `f b`; in the window these
  are, in the coordinates `κ'`, the stubs that lead to the new leaves, and outside it they make up
  `e`.

With the second system of coordinates the notion does not change when the new leaves are moved by an
isotopy in the window.  By a theorem of Cerf, `κ'` is isotopic to `κ` relative to the outer part of
the window, so up to such an isotopy `G'` is determined by `G` and `κ`.

See more: habiro-claspers p.14
See more: habiro-claspers p.15
Convention: claspers are graph claspers, without boxes, as in `Clasper.GraphClasper`; the sense in which the new leaves are linked, given by a figure in the source, goes with that of the clasps of `Clasper.stdTube`: leaves with cores oriented as the boundaries of discs in the plane of the edge link `+1`, the two knots at an edge `-1`. -/
def IsEdgeCut (G : Clasper.GraphClasper o γ) (e : Fin G.numEdges)
    (G' : Clasper.GraphClasper o γ) : Prop :=
  ∃ (f : Bool → Fin G'.numEdges) (κ κ' : ℝ × ℂ → M), IsWindowChart o κ ∧ IsWindowChart o κ' ∧
    (κ '' cutWindow = κ' '' cutWindow ∧
      ∃ K, IsCompact K ∧ K ⊆ cutWindow ∧ Set.EqOn κ κ' (cutWindow \ K)) ∧
    Disjoint (κ '' cutWindow) γ ∧
    (κ '' cutWindow ∩ G.carrier = κ '' uncutBand ∧ κ '' uncutBand ⊆ G.edge e) ∧
    Set.range G'.leaf = Set.range G.leaf ∪ Set.range (fun b => κ' '' cutLeaf b) ∧
    Set.range G'.diskLeaf = Set.range G.diskLeaf ∧ Set.range G'.node = Set.range G.node ∧
    Set.range G'.edge \ Set.range (G'.edge ∘ f) = Set.range G.edge \ {G.edge e} ∧
    (∀ b, κ '' cutWindow ∩ G'.edge (f b) = κ' '' cutStub b) ∧
    (G'.edge (f false) ∪ G'.edge (f true)) \ κ '' cutWindow = G.edge e \ κ '' cutWindow

end Published5
