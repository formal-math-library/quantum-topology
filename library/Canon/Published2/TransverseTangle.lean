/-
Tangles of a thickened surface that are transverse to an ideal triangulation.
-/
import Canon.Skein.TangleLift
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# Tangles transverse to an ideal triangulation

A framed tangle in the thickened surface `S × ℝ` is cut along the surfaces `c × ℝ` above some curves
`c` of `S`, such as the edges of an ideal triangulation.  Before that the tangle is moved until it
crosses these surfaces transversally.  This is the first condition on a tangle in good position with
respect to the triangulation.

## Main definitions

* `Published2.TransverseTangle.IsTransverseTo c K`: the tangle `K` is transverse to the surfaces
  `c k × ℝ` above the members of a family `c` of subsets of `S`.
* `Published2.TransverseTangle.IsTransverse T K`: the tangle `K` is transverse to the ideal
  triangulation `T` of `S`.
-/

open scoped Manifold

namespace Published2.TransverseTangle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The framed tangle `K` in the thickened surface `S × ℝ` is **transverse to** `c k × ℝ` for every
member `c k` of a family of subsets of `S`.  That is, `K` can be presented by bands so that every
line along a band, projected to `S`, crosses each `c k` transversally wherever it meets it in the
interior of `S`: near the meeting point `c k` is the zero set of a smooth function which has a
nonzero derivative along the line.

The central line of a band is one of these lines, so it is transverse to `c k × ℝ` in the usual
sense.  A *vertically transverse* tangle has in addition a vertical framing and distinct heights
over each `c k`, see `Skein.StatedTangle.IsJointlyVerticallyTransverse`.

Original citation: Guillemin, Pollack, Differential Topology.
See more: standard notion (Friedl, Algebraic topology I–VI, §6.12, definition before Lemma 6.52)
See more: le-triangular p.13
Convention: a framed tangle is given by the points of its bands, which do not single out a central line; so the condition is imposed on all the lines along the bands of one presentation, the same for the whole family. A band that is not vertical may be too wide for this although its central line is transverse. The end points lie over the boundary of `S` and are not counted as crossings. -/
def IsTransverseTo {ι : Type*} (c : ι → Set S) (K : Skein.StatedTangle I X L) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
    Skein.IsTangleParam I X b a ∧ K.1.1 = Skein.bandSystemSet b a ∧
    ∀ k, (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Set.Icc (-1 : ℝ) 1 → (b i p).1 ∈ c k \ I.boundary S →
        Skein.IsTransverseAtB I (c k) (fun t => (b i (t, p.2)).1) p.1) ∧
      ∀ j, ∀ p ∈ Skein.bandRect, (a j p).1 ∈ c k \ I.boundary S →
        Skein.IsTransverseAtB I (c k) (fun t => (a j (t, p.2)).1) p.1

/-- The framed tangle `K` in the thickened surface `S × ℝ` is **transverse to the ideal
triangulation** `T` of `S`: it is transverse to `e × ℝ` for every interior edge `e` of `T`.  This is
the first of the conditions on a tangle in good position, which is moreover flat over the triangles.

Original citation: Guillemin, Pollack, Differential Topology.
See more: standard notion (Friedl, Algebraic topology I–VI, §6.12, definition before Lemma 6.52)
See more: bonahon-wong-quantum-traces p.23
See more: douglas-quantum-traces-sl p.39
Convention: the sources have a split ideal triangulation, in which two parallel copies of each edge bound a biangle; here the edges are single, and the boundary edges, which only the end points of `K` can meet, are left out. -/
def IsTransverse {F E : Type*} (T : Surface.IdealTriangulation S F E)
    (K : Skein.StatedTangle I X L) : Prop :=
  IsTransverseTo (fun e : {e : E // T.IsInteriorEdge e} => T.edgeSet e) K

end Published2.TransverseTangle
