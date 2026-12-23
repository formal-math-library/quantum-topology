/-
The route of a path through the faces of an ideal triangulation, and its cutting sequence.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Topology.Path

/-!
# Routes and cutting sequences

A path in a triangulated surface that crosses the edges one after the other passes through a
sequence of faces. Its route lists for every face the side by which the path enters and the side by
which it leaves. The cutting sequence of the path lists the edges that it crosses, each with a sign
that tells in which direction it is crossed.

A step `(f, a, b)` of a route is a passage through the face `f` from its side `a` to its side `b`.
The path turns left in this face when `b = a + 2`, around the vertex `a` of the face, and right when
`b = a + 1`, around the vertex `a + 1`.

## Main definitions

* `Published2.TriangulatedPath.HasRoute T γ l`: the path `γ` has the route `l`.
* `Published2.TriangulatedPath.cuttingSequence T σ l`: the cutting sequence of a path with the
  route `l`.
-/

open Set

namespace Published2

namespace TriangulatedPath

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The path `γ` in the surface with the ideal triangulation `T` *has the route* `l`: it runs from
an edge to an edge and crosses the faces and the edges of `T` in the order given by the list `l`, a
step `(f, a, b)` being a passage through the face `f` from its side `a` to its side `b`.

That is, the path is cut at finitely many times `0 = t 0 < t 1 < ⋯ < 1` into as many pieces as `l`
has steps. The piece of the step `(f, a, b)` is the image under the characteristic map of `f` of a
continuous curve `δ` in the ideal triangle that starts on the side `a`, ends on the side `b` and in
between stays inside the triangle. From one step to the next the path crosses an edge: the side by
which it leaves and the side by which it enters are two different sides on the same edge.

See more: douglas-quantum-traces-sl p.11
Convention: the source's closed curve is a path here, which starts and ends on edges; a step may return to the side by which it entered. -/
def HasRoute (T : Surface.IdealTriangulation S F E) {x y : S} (γ : Path x y)
    (l : List (F × Fin 3 × Fin 3)) : Prop :=
  l.IsChain (fun s s' =>
      T.side s.1 s.2.2 = T.side s'.1 s'.2.1 ∧ (s.1, s.2.2) ≠ (s'.1, s'.2.1)) ∧
    ∃ (t : ℕ → ℝ) (δ : ℕ → ℝ → Surface.idealTriangle), t 0 = 0 ∧ t l.length = 1 ∧
      ∀ (i : ℕ) (hi : i < l.length), t i < t (i + 1) ∧ ContinuousOn (δ i) (Icc (t i) (t (i + 1))) ∧
        (δ i (t i) : Fin 3 → ℝ) (l[i].2.1 + 2) = 0 ∧
        (δ i (t (i + 1)) : Fin 3 → ℝ) (l[i].2.2 + 2) = 0 ∧
        (∀ r ∈ Ioo (t i) (t (i + 1)), ∀ k, 0 < (δ i r : Fin 3 → ℝ) k) ∧
        ∀ r ∈ Icc (t i) (t (i + 1)), T.faceMap l[i].1 (δ i r) = γ.extend r

open Classical in
/-- The *cutting sequence* of a path with the route `l` in a surface with the ideal triangulation
`T`: the list of the edges that the path crosses, in their order, each with a sign. Here `σ` is a
transverse orientation of the edges, given by one side `σ e` of a face on every edge `e`; the sign
is `1` when the path leaves through this side the face to which it belongs, and `-1` when it crosses
the edge in the other direction.

See more: standard notion (cutting sequence of a path with respect to a triangulation)
Convention: the edges on which the path starts and ends are not counted, so a route of `n + 1` steps has a cutting sequence of length `n`. -/
noncomputable def cuttingSequence (T : Surface.IdealTriangulation S F E) (σ : E → F × Fin 3)
    (l : List (F × Fin 3 × Fin 3)) : List (E × ℤˣ) :=
  l.dropLast.map fun s =>
    (T.side s.1 s.2.2, if σ (T.side s.1 s.2.2) = (s.1, s.2.2) then 1 else -1)

end TriangulatedPath

end Published2
