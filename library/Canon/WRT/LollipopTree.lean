/-
Lollipop trees and their small colourings.
-/
import Canon.Skein.StripGraph
import Canon.TuraevViro.Admissible
import Canon.Topology.DeformationRetract
import Canon.Manifold3.Handlebody

/-!
# Lollipop trees

A lollipop tree in a disc with `g` holes is a banded graph onto which the disc with holes
retracts, made of a tree with univalent and trivalent vertices and of `g` loops, one attached at
each of `g` leaves of the tree; for `g = 1` without marked points it is a single loop.  The edge of
the tree at a loop is its stick.  When there are marked points, the univalent vertices, one edge
of the tree, the trunk, parts all of them from all the loops.
Gilmer and Masbaum index their bases of the `SO(3)` spaces and lattices by the small colourings
of such a tree.

## Main definitions

* `WRT.IsLollipopTree g G loop`: the banded graph `G` with the loops `loop i` is a lollipop
  tree of genus `g`.
* `WRT.stickColour G loop colour i`: the colour of the stick at the loop `i`, zero if there is
  none.
* `WRT.lollipopColourings G loop p point`: the small colourings at the prime `p` which extend
  the colours `point` of the points at the univalent vertices.
* `WRT.IsGraphLikeElement G loop o A σ x`: the skein `x` is the element of the graph-like basis
  of the small colouring `σ`, for a surface without coloured points.
* `WRT.IsRelGraphLikeElement G loop o A σ ξ x`: the relative skein `x` is that element for a
  surface with coloured points, with the term of the trunk in its power of `1 - A²`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)

/-- The edge `e` is a trunk: there is a set `U` of vertices with exactly one end of `e` in it,
such that every other edge has both ends in it or none, with the vertices of the loops in it and
the univalent vertices outside. -/
def IsTrunk (e : Fin nE) : Prop :=
  ∃ U : Set (Fin nV),
    (∀ e', (G.ends e' false ∈ U ↔ G.ends e' true ∈ U) ↔ e' ≠ e) ∧
      (∀ i, G.ends (loop i) false ∈ U) ∧ ∀ v, (G.halfEdges v).card = 1 → v ∉ U

/-- The incidences of a lollipop tree: the loops `loop i` are the edges with both ends at one
vertex, one for each `i`; either `g = 1` and the graph is a single loop, with one vertex and one
edge, or every vertex is trivalent or univalent and `g ≥ 2` or some vertex is univalent; and if
some vertex is univalent there is a trunk. -/
def IsLollipopShape : Prop :=
  Function.Injective loop ∧ (∀ e, G.ends e false = G.ends e true ↔ e ∈ Set.range loop) ∧
    (g = 1 ∧ nV = 1 ∧ nE = 1 ∨ (2 ≤ g ∨ ∃ v, (G.halfEdges v).card = 1) ∧
      ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1) ∧
    ((∃ v, (G.halfEdges v).card = 1) → ∃ e, IsTrunk G loop e)

/-- The banded graph `G` with the distinguished edges `loop i` is a **lollipop tree** of genus
`g`: its surface is an open disc with `g` holes and retracts by deformation onto it; its vertices
are trivalent or univalent; the loops are the edges with both ends at one vertex, one for each
`i`, so that the other edges form a tree; and if there are univalent vertices, one edge of this
tree, the trunk, separates all of them from all the loops.

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the univalent vertices stand for the coloured points; the graph is the banded one in the surface; for `g = 1` without univalent vertices it is a single loop, its one vertex bivalent. -/
def IsLollipopTree : Prop :=
  Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧
    Topology.IsDeformationRetract G.support ∧ IsLollipopShape G loop

/-- The colour of the stick at the loop `i`: the sum of the colours of the other edges at the
vertex of the loop, of which there is one for a trivalent vertex and none for a single loop. -/
def stickColour (colour : Fin nE → ℕ) (i : Fin g) : ℕ :=
  ∑ h ∈ (G.halfEdges (G.ends (loop i) false)).filter (fun h => h.1 ≠ loop i), colour h.1

/-- The **small colourings** of a lollipop tree at the odd prime `p` that extend given colours
`point` of the marked points at its univalent vertices: with `d = (p - 1) / 2`, the loop `i` has a
colour `a` and its stick an even colour `2 c` with `c ≤ a ≤ d - 1`; the edge at a univalent vertex
`v` has the colour `point v`; and at each trivalent vertex the three colours are `p`-admissible.
The parities of the other edges are thereby imposed: all are even if no point has an odd colour.

See more: gilmer-masbaum-integral-lattices-tqft p.8
See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: colourings of the edges stand for the source's `(a, b, c)`: there the stick is `2a`, here `2c`, and the loop is `a + b`, here `a`; a single loop has stick colour `0`; `point` counts only at univalent vertices and is zero unless given, a zero coloured point being none; meant for lollipop trees and odd `p`, defined for all. -/
def lollipopColourings (p : ℕ) (point : Fin nV → ℕ := 0) : Set (Fin nE → ℕ) :=
  {σ | (∀ i, ∃ c, stickColour G loop σ i = 2 * c ∧ c ≤ σ (loop i) ∧ σ (loop i) + 1 ≤ (p - 1) / 2) ∧
    (∀ v, (G.halfEdges v).card = 1 → ∀ h ∈ G.halfEdges v, σ h.1 = point v) ∧
    ∀ v, (G.halfEdges v).card = 3 → ∀ h ∈ G.halfEdges v, ∀ h' ∈ G.halfEdges v,
      ∀ h'' ∈ G.halfEdges v, h ≠ h' → h' ≠ h'' → h'' ≠ h →
        TuraevViro.Admissible p (σ h.1) (σ h'.1) (σ h''.1)}

/-- The colouring `σ'` which agrees with `σ` away from the loops and gives each loop half the
colour of its stick. -/
def halfStickColouring (σ : Fin nE → ℕ) (e : Fin nE) : ℕ :=
  open Classical in
  if h : ∃ i, loop i = e then stickColour G loop σ h.choose / 2 else σ e

/-- The factor `h ^ (-⌊(∑ c_i) / 2⌋)` of a graph-like element, with `h = 1 - A²` and `2 c_i` the
colour of the stick at the loop `i`. -/
def lollipopFactor (A : ℂˣ) (σ : Fin nE → ℕ) : ℂ :=
  ((1 - (A : ℂ) ^ 2)⁻¹) ^ ((∑ i, stickColour G loop σ i / 2) / 2)

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- The skein `x` of the thickened disc with holes is the **graph-like element** of the small
colouring `σ` of the lollipop tree `G` with loops `loop i`: with `h = 1 - A²`, `a_i` the colour of
the loop `i`, `2 c_i` that of its stick, `z_i` the loop `i` coloured `1` and
`v_i = h⁻¹ (z_i + 2)`,

`x = h ^ (-⌊(∑ c_i) / 2⌋) v₁ ^ (a₁ - c₁) ⋯ v_g ^ (a_g - c_g) (G, σ')`,

the product being stacking and `σ'` agreeing with `σ` except that the loop `i` has colour `c_i`.
Graphs that are no lollipop trees have no such elements.  These are the elements for a surface
without coloured points; with coloured points the trunk enters the power of `h`, and the elements
lie in a relative module: see `WRT.IsRelGraphLikeElement`.

See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.8
Convention: `σ` stands for the source's `(a, b, c)`: the source's stick `2 a_i` is `2 c_i` here and its exponent `b_i` is `a_i - c_i`; no coloured points, so `e = 0`; `ζ_p = A²`; meant for small colourings and `A² ≠ 1`: else truncated differences, halves and `0⁻¹ = 0` give defaults. -/
def IsGraphLikeElement (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (σ : Fin nE → ℕ)
    (x : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A) : Prop :=
  IsLollipopTree G loop ∧
    ∃ (z : Fin g → Skein.SkeinAlgebra o ℂ A) (y : Skein.SkeinAlgebra o ℂ A),
      (∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (z i)) ∧
      G.IsColouredSkein o A (halfStickColouring G loop σ) y ∧
      x = lollipopFactor G loop A σ •
        ((List.ofFn fun i => ((1 - (A : ℂ) ^ 2)⁻¹ • (z i + 2)) ^
          (σ (loop i) - stickColour G loop σ i / 2)).prod * y)

/-- Half the colour of the trunk: half the sum of the colours of the edges that are trunks, of
which a lollipop tree with univalent vertices has one, and zero when there is no univalent
vertex. -/
def trunkHalf (σ : Fin nE → ℕ) : ℕ :=
  open Classical in
  if ∃ v, (G.halfEdges v).card = 1 then (∑ e ∈ Finset.univ.filter (IsTrunk G loop), σ e) / 2
  else 0

/-- The factor `h ^ (-⌊(-e + ∑ c_i) / 2⌋)` of a graph-like element of a surface with coloured
points, with `h = 1 - A²`, `2 c_i` the colour of the stick at the loop `i` and `2 e` that of the
trunk, `e = 0` when there is no univalent vertex. -/
def relLollipopFactor (A : ℂˣ) (σ : Fin nE → ℕ) : ℂ :=
  ((1 - (A : ℂ) ^ 2)⁻¹) ^ (((∑ i, stickColour G loop σ i / 2) - trunkHalf G loop σ) / 2)

/-- The exponent `b_i = a_i - c_i` of the factor of the hole at the loop `i`: the colour of the
loop less half that of its stick. -/
def loopExponent (σ : Fin nE → ℕ) (i : Fin g) : ℕ :=
  σ (loop i) - stickColour G loop σ i / 2

/-- The squeeze `(x, t) ↦ (x, t / 4)` of the heights, which keeps height zero and carries
`[-1, 1]` below the height `3/4` of the circles round the holes. -/
def squeezeBelow (q : F × ℝ) : F × ℝ :=
  (q.1, q.2 / 4)

/-- The map `T` is **the circle round the hole of the loop `i` acting from above** on the relative
skein module of the thickened neighbourhood `P × [-1, 1]` of the graph cut off at its points,
`P = G.pointSurface`: there is a flat band `Z` at the height `3/4` over a state of the loop
coloured one, and `T` sends the class of a link `L` to that of `Z` with `L` squeezed below it by
`WRT.squeezeBelow`, which keeps the points at height zero. -/
def IsLoopAction (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {k : ℕ} (ξ : Fin k → ℝ → F × ℝ)
    (i : Fin g) (T : Module.End ℂ (Skein.RelSkeinModule (Skein.thickenedOrientation o)
      (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A)) : Prop :=
  ∃ (D : ∀ e, TemperleyLiebB.Diagram ((Pi.single (loop i) 1 : Fin nE → ℕ) e)
      ((Pi.single (loop i) 1 : Fin nE → ℕ) e)) (C : Set F) (Z : Set (F × ℝ)),
    G.IsTangleState (Pi.single (loop i) 1) D C ∧ Z ⊆ Set.univ ×ˢ {3 / 4} ∧
    Skein.IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → F × ℝ) Z (C ×ˢ {3 / 4}) ∧
    ∀ L, Skein.IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ L →
      T (Skein.RelSkeinModule.mk (Skein.thickenedOrientation o)
          (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A L) =
        Skein.RelSkeinModule.mk (Skein.thickenedOrientation o)
          (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A (squeezeBelow '' L ∪ Z)

/-- The operator `v = h⁻¹ (T + 2)` of a circle `T` round a hole, with `h = 1 - A²`. -/
def loopFactor {M : Type*} [AddCommGroup M] [Module ℂ M] (A : ℂˣ) (T : Module.End ℂ M) :
    Module.End ℂ M :=
  (1 - (A : ℂ) ^ 2)⁻¹ • (T + 2)

/-- The relative skein `x` is the **graph-like element of a surface with coloured points** of the
small colouring `σ` of the lollipop tree `G`: the univalent vertices are the coloured points, with
cables `ξ`, and with `h = 1 - A²`, `2 e` the colour of the trunk (`e = 0` without points),
`a_i` the colour of the loop `i`, `2 c_i` that of its stick, `z_i` the circle round the hole of
the loop `i`, acting by stacking on the top, and `v_i = h⁻¹ (z_i + 2)`,

`x = h ^ (-⌊(-e + ∑ c_i) / 2⌋) v₁ ^ (a₁ - c₁) ⋯ v_g ^ (a_g - c_g) (G, σ')`,

where the relative skein `(G, σ')` is that of `Skein.StripGraph.IsColouredRelSkein` and `σ'`
agrees with `σ` except that the loop `i` has colour `c_i`.  Without univalent vertices this is
the element of `WRT.IsGraphLikeElement`.

See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.8
Convention: points at height zero of `P × [-1, 1]` for the source's one-half, `P` the graph's neighbourhood cut off at them; each cable directed; `σ` as in `WRT.IsGraphLikeElement`; `ζ_p = A²`; meant for small colourings and `A² ≠ 1`, else truncated differences, halves and `0⁻¹ = 0` give defaults. -/
def IsRelGraphLikeElement (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (σ : Fin nE → ℕ) {k : ℕ}
    (ξ : Fin k → ℝ → F × ℝ)
    (x : Skein.RelSkeinModule (Skein.thickenedOrientation o)
      (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A) : Prop :=
  IsLollipopTree G loop ∧
    ∃ (T : Fin g → Module.End ℂ (Skein.RelSkeinModule (Skein.thickenedOrientation o)
        (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A))
      (y : Skein.RelSkeinModule (Skein.thickenedOrientation o)
        (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A),
      (∀ i, IsLoopAction G loop o A ξ i (T i)) ∧
      G.IsColouredRelSkein o A (halfStickColouring G loop σ) ξ y ∧
      x = relLollipopFactor G loop A σ •
        ((List.ofFn fun i => loopFactor A (T i) ^ loopExponent G loop σ i).prod :
            Module.End ℂ (Skein.RelSkeinModule (Skein.thickenedOrientation o)
              (G.pointSurface ×ˢ Set.Icc (-1 : ℝ) 1) ξ ℂ A)) y

end WRT
