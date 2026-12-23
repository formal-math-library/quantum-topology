/-
Systems of simple closed curves in normal position with respect to an ideal triangulation.
-/
import Canon.Published2.NormalCurve.ReturningArc
import Canon.Skein.TangleLift

/-!
# Normal curves on a triangulated surface

A multicurve on a surface is a finite system of disjoint simple closed curves.  When the surface
has an ideal triangulation, a multicurve is normal if it cuts every face in normal arcs: arcs which
run from one side of the face to another one.  This says that the curves cross the edges
transversally, that none of them stays in one face, and that no piece of a curve enters a face and
leaves it through the same side.

The curves are parametrised: a closed curve is a map `γ : ℝ → S` of period `1`, as in
`Surface.IsSmoothSimpleClosedCurve`.

## Main definitions

* `Published2.NormalCurve.IsCurveSystem I γ`: the family `γ` of closed curves is a multicurve.
* `Published2.NormalCurve.IsTransverse I T γ`: the curve `γ` crosses the edges of `T` transversally.
* `Published2.NormalCurve.HasNoReturn T γ`: the curve `γ` has no turn-back in a face of `T`.
* `Published2.NormalCurve.IsNormalSystem I T γ`: the multicurve `γ` is normal with respect to `T`.
-/

open scoped Manifold ContDiff

namespace Published2.NormalCurve

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) {S : Type*} [TopologicalSpace S] {F E ι : Type*}

/-- The family of curves `γ i : ℝ → S` is a *system of disjoint simple closed curves* on the surface
`S`, a **multicurve** in parametrised form: there are finitely many curves, possibly none, and each
is smooth of period `1`, has a velocity which vanishes nowhere and lies in the interior of `S`.  A
curve takes the same value at two parameters only if these differ by an integer, and two different
curves have no common point.

See more: bmw-thurston-s-theorem p.3
Convention: the curves are smooth and carry parametrisations of period one; a curve may bound a disc, and two curves may be parallel; the definition is stated for a manifold of any dimension. -/
structure IsCurveSystem [ChartedSpace H S] (γ : ι → ℝ → S) : Prop where
  /-- There are finitely many curves. -/
  finite : Finite ι
  /-- The curves are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)
  /-- The curves are closed, with period `1`. -/
  periodic : ∀ i, Function.Periodic (γ i) 1
  /-- The velocity vanishes nowhere. -/
  velocity_ne_zero : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t (1 : ℝ) ≠ 0
  /-- The curves lie in the interior of the surface. -/
  isInteriorPoint : ∀ i t, I.IsInteriorPoint (γ i t)
  /-- The curves are simple and disjoint. -/
  eq_of_apply_eq : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k

/-- The curve `γ` is **transverse** to the ideal triangulation `T` of the surface `S`: whenever it
meets an edge, it crosses this edge transversally.  So near the crossing point the edge is the
zero set of a smooth real function which has a nonzero derivative along the curve.

See more: hiatt-quantum-traces p.7
See more: moon-wong-roger-yang-skein p.8
Convention: stated for every curve `ℝ → S`; a curve which meets no edge is transverse; the edges of an ideal triangulation need not be smooth, and a transverse curve meets them only where they are. -/
def IsTransverse [ChartedSpace H S] (T : Surface.IdealTriangulation S F E) (γ : ℝ → S) : Prop :=
  ∀ e t, γ t ∈ T.edgeSet e → Skein.IsTransverseAtB I (T.edgeSet e) γ t

/-- The curve `γ` has **no turn-back** (it does not backtrack) with respect to the ideal
triangulation `T`: it has no returning arc, so it never enters a face through one side and leaves
the face through the same side.

See more: hiatt-quantum-traces p.7
See more: moon-wong-roger-yang-skein p.8
Convention: sides are those of the triangle before gluing, so a curve may pass from one to the other of two sides that are glued to each other; stated for every curve `ℝ → S`. -/
def HasNoReturn (T : Surface.IdealTriangulation S F E) (γ : ℝ → S) : Prop :=
  ∀ f k a b η, ¬IsReturningArc T γ f k a b η

/-- The multicurve `γ` is **normal** with respect to the ideal triangulation `T`: each of its curves
meets an edge, is transverse to `T` and has no turn-back.  So the multicurve meets every face in
normal arcs, arcs with their ends on two different sides.

See more: lackenby-polynomial-reidemeister p.23
See more: schleimer-sphere-recognition-lies p.6
See more: moon-wong-roger-yang-skein p.8
Convention: the triangles are those of an ideal triangulation of a surface, with the curves in the interior; as in the first two sources a curve inside one face is not normal. -/
structure IsNormalSystem [ChartedSpace H S] (T : Surface.IdealTriangulation S F E)
    (γ : ι → ℝ → S) : Prop extends IsCurveSystem I γ where
  /-- Every curve meets an edge. -/
  exists_mem_edgeSet : ∀ i, ∃ t e, γ i t ∈ T.edgeSet e
  /-- The curves cross the edges transversally. -/
  isTransverse : ∀ i, IsTransverse I T (γ i)
  /-- The curves have no turn-backs. -/
  hasNoReturn : ∀ i, HasNoReturn T (γ i)

end Published2.NormalCurve
