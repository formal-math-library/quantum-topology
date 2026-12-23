/-
Normal arcs in the faces of an ideal triangulation, and the systems which they form.
-/
import Canon.Published2.NormalCurve.Basic

/-!
# Normal arcs on a triangulated surface

The edges of an ideal triangulation cut a normal multicurve into normal arcs.  Such an arc runs
inside one face, from one side of its triangle to another one, and at both of its ends it is
continued by an arc.

## Main definitions

* `Published2.NormalCurve.IsFaceArc I T f α`: the curve `α` is a normal arc in the face `f`.
* `Published2.NormalCurve.IsArcSystem I T α`: the normal arcs `α i` form a normal multicurve.
* `Published2.NormalCurve.IsChordPattern T f x`: straight normal arcs, given by the face `f i` and
  the ends `x i 0` and `x i 1`, fit together to a normal multicurve.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.NormalCurve

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) {S : Type*} [TopologicalSpace S] {F E ι : Type*}

/-- The curve `α` is, between the times `0` and `1`, a **normal arc** in the face `f` of the ideal
triangulation `T`: it is smooth with a velocity which vanishes nowhere, it does not cross itself,
and it runs inside the face, from one side of the triangle to a different side.

See more: standard textbooks
See more: schleimer-sphere-recognition-lies p.6
Convention: the arc is smooth up to its ends; sides are those of the triangle before gluing, so the two sides may be glued to each other, and then the two ends may be one point of the surface. -/
structure IsFaceArc [ChartedSpace H S] (T : Surface.IdealTriangulation S F E) (f : F)
    (α : ℝ → S) : Prop where
  /-- The arc is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ α (Icc 0 1)
  /-- The velocity vanishes nowhere. -/
  velocity_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ) ≠ 0
  /-- The arc does not cross itself. -/
  injOn : InjOn α (Ioo 0 1)
  /-- The arc runs inside the face from one side to a different side. -/
  exists_passage : ∃ (k l : Fin 3) (η : ℝ → Surface.idealTriangle), k ≠ l ∧
    ContinuousOn η (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, T.faceMap f (η t) = α t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < (η t : Fin 3 → ℝ) i) ∧
    (η 0 : Fin 3 → ℝ) (k + 2) = 0 ∧ (η 1 : Fin 3 → ℝ) (l + 2) = 0

/-- The curves `α i`, between the times `0` and `1`, are the **system of normal arcs** of a normal
multicurve on the surface with the ideal triangulation `T`: each is a normal arc in a face, they are
simple and have no common points inside the faces, and together they form the closed curves of a
normal system.  So the arcs are transverse to the edges, and every end of an arc is the end of
exactly one other arc, or the other end of the same one.

See more: lackenby-polynomial-reidemeister p.23
See more: schleimer-sphere-recognition-lies p.6
Convention: the triangles are those of an ideal triangulation of a surface; the arcs are smooth, parametrised over the unit interval and listed without repetition. -/
structure IsArcSystem [ChartedSpace H S] (T : Surface.IdealTriangulation S F E)
    (α : ι → ℝ → S) : Prop where
  /-- The curves are normal arcs. -/
  exists_isFaceArc : ∀ i, ∃ f, IsFaceArc I T f (α i)
  /-- Inside the faces the arcs are simple and disjoint. -/
  eq_of_apply_eq : ∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, α i s = α j t → i = j ∧ s = t
  /-- The arcs form a normal system of closed curves. -/
  exists_isNormalSystem : ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsNormalSystem I T γ ∧
    ⋃ j, range (γ j) = ⋃ i, α i '' Icc 0 1

/-- Straight normal arcs, or **chords**, which fit together to a normal multicurve: the chord `i`
lies in the face `f i` of the ideal triangulation `T` and joins the points `x i 0` and `x i 1` of
the triangle by a straight segment.  There are finitely many chords, each has its ends on two
different sides, chords in the same face are disjoint, and every end of a chord is glued to another
end.

See more: lackenby-polynomial-reidemeister p.23
See more: lackenby-polynomial-reidemeister p.33
See more: standard textbooks
Convention: a segment is straight in the barycentric coordinates of its triangle, for which the gluing maps of the sides are affine. -/
structure IsChordPattern (T : Surface.IdealTriangulation S F E) (f : ι → F)
    (x : ι → Fin 2 → Surface.idealTriangle) : Prop where
  /-- There are finitely many chords. -/
  finite : Finite ι
  /-- The ends of a chord lie on two different sides of the triangle. -/
  exists_sides : ∀ i, ∃ k l : Fin 3, k ≠ l ∧
    (x i 0 : Fin 3 → ℝ) (k + 2) = 0 ∧ (x i 1 : Fin 3 → ℝ) (l + 2) = 0
  /-- Chords in the same face are disjoint. -/
  disjoint_segment : ∀ i j, i ≠ j → f i = f j →
    Disjoint (segment ℝ (x i 0 : Fin 3 → ℝ) (x i 1)) (segment ℝ (x j 0 : Fin 3 → ℝ) (x j 1))
  /-- Every end of a chord is glued to another end. -/
  exists_mate : ∀ i a, ∃ j b, (j, b) ≠ (i, a) ∧ T.faceMap (f j) (x j b) = T.faceMap (f i) (x i a)

end Published2.NormalCurve
