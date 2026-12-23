/-
The class of an edge of a triangulation in the skein algebra of a marked surface.
-/
import Canon.Skein.Muller
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Surface.IdealTriangulation.Vertex

/-!
# The class of an edge of a triangulation of a marked surface

Let `S` be an oriented surface and `U` the complement of its set of marked points, or of the
union of its marked boundary edges; the marked points lie on the boundary of `S`.  An ideal
triangulation of `U` cuts the marked surface into triangles with vertices at the marked points.
Each edge of the triangulation is an arc between marked points, and so has a class in the skein
algebra of the marked surface; for an arc both of whose ends are at one marked point this is
Muller's class of the arc with simultaneous ends, which differs by a square root of the quantum
parameter from the class of a tangle.  The sign of the exponent depends on which end is
clockwise to the other for the orientation of `S`.  A smooth triangulation tells this from the
order of the corners of its faces, whichever way they are parametrised: in a face that is
positively oriented for `S` the corners follow each other counterclockwise, in a face that is
negatively oriented clockwise.

An edge in the boundary of the surface is no tangle, so the arc is taken inside a face: it runs
through the interior of a face from one end of the given side to the other.

## Main definitions

* `Skein.MullerSkein.IsEdgeClass.IsSideArc T f k a`: the band `a` is an arc of the marked surface
  pushed into the face `f` along its side `k`.
* `Skein.MullerSkein.IsEdgeClass.IsEndExponent side f k h₀ h₁ n`: the power `n` of `v` by which
  the class of an arc along the side `k` of the face `f`, with ends at the heights `h₀` and
  `h₁`, is multiplied to give the class with simultaneous ends.
* `Skein.MullerSkein.IsEdgeClass.IsSimultaneousExponent o T f k h₀ h₁ n`: the same power, read
  with the orientation `o` of the surface.
* `Skein.MullerSkein.IsEdgeClass o v T e x`: the element `x` of the skein algebra is the class of
  the edge `e` of the triangulation `T`.
-/

open scoped Manifold Topology ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {R : Type*} [CommRing R]

/-- The band `a` is an *arc of the marked surface* `(S, Uᶜ)` *along the side* `k` of the face `f`
of the ideal triangulation `T` of the complement `U` of the marked points.  That is, `a` is the
one band of a tangle with one component, with vertical framing and its two ends over marked
points, and it stands over a simple curve `c` which runs through the interior of the face `f`
from the vertex `k` to the vertex `k + 1`: the curve has positive barycentric coordinates in the
triangle, and its coordinates `k` and `k + 1` tend to `1` at the start and at the end. -/
def IsEdgeClass.IsSideArc {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E)
    (f : F) (k : Fin 3) (a : ℝ × ℝ → S × ℝ) : Prop :=
  ∃ c : ℝ → Surface.idealTriangle,
    IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, (∀ i, 0 < (c t : Fin 3 → ℝ) i) ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, (a (t, s)).1 = (T.faceMap f (c t) : S)) ∧
    Set.InjOn c (Set.Ioo 0 1) ∧
    Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) k) (𝓝[>] 0) (𝓝 1) ∧
    Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) (k + 1)) (𝓝[<] 1) (𝓝 1)

/-- The integer `n` is the *exponent of the ends* of an arc along the side `k` of the face `f` of
triangles glued by `side`, whose ends at the vertices `k` and `k + 1` have the heights `h₀` and
`h₁`, when the triangles are read as positively oriented: Muller's class of the arc with
simultaneous ends is `v ^ n` times the class of the arc.  If a chain of glued corners leads from
`(f, k)` to `(f, k + 1)`, both ends are at one vertex and the first is clockwise to the second;
then `n = -1` when the first end is the higher and `n = 1` when it is the lower.  If a chain
leads from `(f, k + 1)` to `(f, k)`, the second end is clockwise to the first and the two roles
are exchanged.  If there is no chain, `n = 0`.  For equal heights a chain sets no condition on
`n`; that case is settled by `Skein.MullerSkein.IsEdgeClass.IsSimultaneousExponent`. -/
def IsEdgeClass.IsEndExponent (side : F → Fin 3 → E) (f : F) (k : Fin 3) (h₀ h₁ : ℝ) (n : ℤ) :
    Prop :=
  (Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1) →
    (h₁ < h₀ → n = -1) ∧ (h₀ < h₁ → n = 1)) ∧
  (Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k) →
    (h₀ < h₁ → n = -1) ∧ (h₁ < h₀ → n = 1)) ∧
  (¬ Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1) →
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k) → n = 0)

/-- The integer `n` is the *exponent of the simultaneous ends* of an arc along the side `k` of
the face `f` of `T`, with ends at the heights `h₀` and `h₁`, in the surface `S` oriented by `o`.

If the two ends of the side are at different vertices, or have one height and hence lie over
different marked points, there is nothing to reorder and `n = 0`.  Otherwise `T` is asked to be
smooth for some orientation `o'` of `U`, so that the faces around a vertex turn the same way.
If `o'` agrees with `o` on the face `f`, the corners of `f` run counterclockwise for `o` and `n`
is the exponent of the ends; if it disagrees, they run clockwise, the clockwise end is the other
one, and `-n` is the exponent of the ends. -/
def IsEdgeClass.IsSimultaneousExponent (o : Manifold.Orientation (𝓡∂ 2) S)
    {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E) (f : F) (k : Fin 3)
    (h₀ h₁ : ℝ) (n : ℤ) : Prop :=
  (T.vertex f k ≠ T.vertex f (k + 1) ∨ h₀ = h₁) ∧ n = 0 ∨
  h₀ ≠ h₁ ∧ ∃ o' : Manifold.Orientation (𝓡∂ 2) U, T.IsSmooth (𝓡∂ 2) o' ∧
    ((∀ p ∈ T.faceSet f, o'.PreservesAt o Subtype.val p) ∧
        IsEdgeClass.IsEndExponent T.side f k h₀ h₁ n ∨
      (∀ p ∈ T.faceSet f, o'.PreservesAt (-o) Subtype.val p) ∧
        IsEdgeClass.IsEndExponent T.side f k h₀ h₁ (-n))

/-- The element `x` of the skein algebra of the marked surface `(S, Uᶜ)`, at `q = v ^ 2`, is the
*class of the edge* `e` of the ideal triangulation `T` of the complement `U` of the marked points:
the element that Muller assigns to the arc `e` as a simple multicurve with simultaneous ends.

The edge is the side `k` of a face `f` and is represented by an arc pushed into `f`: a tangle `A`
with one component, a band `a` with vertical framing over a simple arc that runs inside `f`
from the vertex `k` to the vertex `k + 1` (`Skein.MullerSkein.IsEdgeClass.IsSideArc`).

If the two ends lie at different marked points, `x` is the class of `A`.  If they lie at one
marked point, around which a chain of glued corners joins `(f, k)` and `(f, k + 1)`, then `x` is
`v⁻¹` times the class of `A` when the end clockwise to the other is the higher, `v` times it when
it is the lower (`Skein.MullerSkein.IsEdgeClass.IsSimultaneousExponent`).  The power is fixed:
other multiples of `x` are not the class of the edge.  Clockwise refers to the orientation of
`S`, and the element does not depend on the way the faces of `T` are parametrised: the mirror
image of `T` gives the same classes.

This is a relation between the edge and the element: the face, the arc inside it and the
heights of its two ends are not chosen.  For a given side of a face, the element depends on the
arc only through the isotopy class of its tangle and, when the two ends lie over one marked
point, where their heights are different, the order of these heights.

The marked points are asked to lie on the boundary of `S`, as the marked points of a marked
surface do: tangles end on the boundary only, and the skein algebra would not see a marked point
in the interior, around which an arc could be a trivial arc, with class `0`.  With a marked
point in the interior no element is the class of an edge.  A puncture, around which arcs are not
trivial, is a point removed from `S`.

See more: muller-skein-cluster-marked-surfaces p.14
See more: muller-skein-cluster-marked-surfaces p.10
See more: muller-skein-cluster-marked-surfaces p.21
Convention: clockwise is for the orientation of S; an arc with ends at one marked point gets v⁻¹ = q^(-1/2) if the clockwise end is higher, v if lower (pp.9, 10, 14), there the triangulation being smooth of either handedness; no other factor; arcs lie in faces. -/
def IsEdgeClass (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ) {U : TopologicalSpace.Opens S}
    (T : Surface.IdealTriangulation U F E) (e : E)
    (x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)) : Prop :=
  (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S ∧
  ∃ (f : F) (k : Fin 3) (A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)) (a : ℝ × ℝ → S × ℝ)
    (n : ℤ),
    T.side f k = e ∧ IsEdgeClass.IsSideArc T f k a ∧
    A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
    x = ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A ∧
    IsEdgeClass.IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n

end Skein.MullerSkein
