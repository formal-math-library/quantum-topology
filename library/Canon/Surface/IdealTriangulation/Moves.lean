/-
Diagonal exchanges and isotopies of ideal triangulations.
-/
import Canon.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Flip
import Canon.Topology.Isotopy

/-!
# Moves between ideal triangulations of one surface

Two ideal triangulations of the same surface whose edges carry labels in the same set are
compared edge by edge.  This file gives the two relations from which the passage between any two
ideal triangulations is built.

## Main definitions

* `Surface.IdealTriangulation.IsDiagonalExchange T T' f₁ k₁ f₂ k₂`: the triangulation `T'` is
  obtained from `T` by replacing the common side of the faces `f₁` and `f₂` by the other diagonal
  of the square which these two faces form; when the two faces are the same one, `T'` has the
  sides and the edges of `T`.
* `Surface.IdealTriangulation.IsIsotopic T T' σ`: a homeomorphism of the surface isotopic to the
  identity carries every edge `e` of `T` onto the edge `σ e` of `T'`.
-/

namespace Surface

namespace IdealTriangulation

variable {F F' E E' : Type*} {S : Type*} [TopologicalSpace S]

/-- The ideal triangulation `T'` is obtained from `T` by the *diagonal exchange* at the edge
`i`, which is the side `k₁` of the face `f₁` and the side `k₂` of the face `f₂`.

When the faces `f₁` and `f₂` are different, they form a square with diagonal `i`.  Every edge
other than `i` is the same subset of the surface for `T` and for `T'`.  The edge of `T'` labelled
`i` is the other diagonal of the square: an arc inside the square which runs into the two corners
that the old diagonal does not meet, the vertex `k₁ + 2` of the face `f₁` and the vertex `k₂ + 2`
of the face `f₂`.  (It has points in `f₁` whose barycentric coordinate at that vertex is as close
to `1` as one wishes, and likewise in `f₂`.)  The sides of the faces of `T'` are those of
`Surface.flipSide`: the new arc cuts the square into the faces `f₁` and `f₂` of `T'`, each having
for sides the arc and two adjacent sides of the square that lie in different faces of `T`.

When the two sides of the edge `i` belong to the same face (`f₁ = f₂` and `k₁ ≠ k₂`), there is no
square and the exchange does nothing: `T'` has the sides and the edges of `T`.

See more: hiatt-quantum-traces p.3 ; bonahon-wong-quantum-traces p.35
Convention: faces keep their indices and the new diagonal keeps the old label; the other diagonal is the edge of the new triangulation that lies in the square and runs into its two corners off the old diagonal; at an edge whose two sides lie in one face the exchange is the identity, as the source sets. -/
def IsDiagonalExchange [DecidableEq F] (T T' : IdealTriangulation S F E)
    (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) : Prop :=
  (f₁, k₁) ≠ (f₂, k₂) ∧ T.side f₁ k₁ = T.side f₂ k₂ ∧ T'.side = flipSide T.side f₁ k₁ f₂ k₂ ∧
    (∀ e, e ≠ T.side f₁ k₁ → T'.edgeSet e = T.edgeSet e) ∧
    (f₁ = f₂ → T'.edgeSet (T.side f₁ k₁) = T.edgeSet (T.side f₁ k₁)) ∧
    (f₁ ≠ f₂ → T'.edgeSet (T.side f₁ k₁) ⊆ T.faceSet f₁ ∪ T.faceSet f₂ ∧
      (∀ ε > (0 : ℝ), ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) (k₁ + 2) ∧
        T.faceMap f₁ x ∈ T'.edgeSet (T.side f₁ k₁)) ∧
      ∀ ε > (0 : ℝ), ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) (k₂ + 2) ∧
        T.faceMap f₂ x ∈ T'.edgeSet (T.side f₁ k₁))

/-- Two ideal triangulations `T` and `T'` of the same surface are *isotopic*, the edge of `T`
labelled `e` corresponding to the edge of `T'` labelled `σ e`, when some homeomorphism of the
surface onto itself that is isotopic to the identity carries, for every label `e`, the edge `e`
of `T` onto the edge `σ e` of `T'`.  On an oriented surface, as in the source, with both
triangulations compatible with the orientation, the faces and the cyclic order of their sides then
correspond as well (`Surface.IdealTriangulation.IsSmooth.isIsotopic_iff`), and the two have the same
edge form (`Surface.IdealTriangulation.IsSmooth.edgeForm_eq_of_isIsotopic`).  The coordinate changes
of the quantum trace never pass through a mirror image, which has the same edges:
`Skein.IsHiattChange.induction_of_isSmooth`.

With `σ` the identity this says that the two triangulations, with their edges indexed, are the same
up to isotopy; in general `T'` is, up to isotopy, the triangulation `T` with its edges re-indexed
through `σ`.  The faces of the two triangulations may be indexed by different sets.

The edges alone are compared.  An ideal triangulation also says in which direction its faces are
turned, since it lists the sides of each face counterclockwise, while `S` has no orientation here.
So a triangulation is isotopic to its mirror image, which lists the sides in the opposite order, and
the antisymmetric form of Chekhov and Fock (`Surface.edgeForm`) of the one is minus that of the
other.

The surface of the source is oriented, and all its triangulations are turned in the direction of
this orientation: they lift to one universal cover with the same cyclic order of its cusps.  The
faces of isotopic triangulations then have corresponding sides in the same cyclic order
(`RefinedNotions.exists_side_eq_of_isIsotopic`), and the two triangulations have the same form
(`RefinedNotions.edgeForm_eq_of_isIsotopic`).  Where the form matters, this order is asked for besides
the isotopy, as in `Skein.IsHiattChange`; the relation that compares the faces too is
`Published3.IdealTriangulation.IsFaceIsotopic`.

See more: hiatt-quantum-traces p.3
Convention: the isotopy is through homeomorphisms of the surface, as in Homeomorph.Isotopic; the bijection of labels is a datum, the identity for triangulations with the same indexing; nothing is asked of the indexing of the faces nor of their parametrisations. -/
def IsIsotopic (T : IdealTriangulation S F E) (T' : IdealTriangulation S F' E') (σ : E ≃ E') :
    Prop :=
  ∃ h : S ≃ₜ S, Homeomorph.IsotopicB (Homeomorph.refl S) h ∧
    ∀ e, h '' T.edgeSet e = T'.edgeSet (σ e)

end IdealTriangulation

end Surface
