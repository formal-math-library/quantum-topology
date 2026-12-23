/-
Triangulations of all polyhedra of the canonical decomposition.
-/
import Canon.Hyperbolic.IdealVertex
import Canon.Published3.ThreeDIndex.RegularIdealTriangulation

/-!
# Triangulations of the polyhedra of the canonical decomposition

The polyhedra of the Epstein–Penner decomposition of a hyperbolic manifold are given by their lifts
to hyperbolic space.  To triangulate every polyhedron is to triangulate every lift, in such a way
that deck transformations carry the triangulation of a lift to that of its image.

## Main definitions

* `Published3.deckMapsAtInfinity S`: the deck transformations on the sphere at infinity.
* `Published3.IsCellTriangulation S g τ`: a regular ideal triangulation of every polyhedron.
-/

namespace Published3

open Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- The maps of the sphere at infinity to itself by which the deck transformations of the hyperbolic
manifold extend there. -/
def deckMapsAtInfinity (S : CompleteStructure X) : Set (OnePoint ℂ → OnePoint ℂ) :=
  {f | ∃ γ ∈ S.Γ, ∀ p, Filter.Tendsto γ (idealNhds p) (idealNhds (f p))}

/-- `τ` **inserts a regular ideal triangulation into each polyhedron** of the canonical
Epstein–Penner decomposition of a hyperbolic manifold, for lifts `g` of cusp neighbourhoods of equal
volume: `τ P` is a regular ideal triangulation of the lifted polyhedron with the vertices `P`, and
deck transformations carry it to that of the image of the polyhedron.  A triangulation of the
manifold that is subordinate to the decomposition, `TuraevViro.GluedTetrahedra.IsSubordinate`,
consists of such triangulations of the polyhedra and of layered ones of the pillows between them.

See more: ghrs-1-efficient-triangulations p.35
See more: ghrs-1-efficient-triangulations p.37
Convention: the first of the two steps of the source, without the pillows between the polyhedra; the values of `τ` at other sets than the vertex sets of polyhedra do not matter. -/
def IsCellTriangulation (S : CompleteStructure X) {k : ℕ}
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (τ : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ))) : Prop :=
  ∀ P, S.IsCanonicalCell g P → IsRegularIdealTriangulation P (τ P) ∧
    ∀ f ∈ deckMapsAtInfinity S, τ (f '' P) = Set.image f '' τ P

end Published3
