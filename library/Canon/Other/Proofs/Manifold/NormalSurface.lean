import Canon.Other.Proofs.Manifold.Triangulation
import Canon.Other.Proofs.Manifold.Slope
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Normal surfaces

Elementary discs in tetrahedra, normal coordinates, the matching equations and the quadrilateral
condition, normal surfaces, vertex solutions of the normal cone, and spanning discs.
-/

open Set Topology

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The seven types of elementary discs in each tetrahedron: a type consists of a tetrahedron and
a part of its vertex set that the disc separates from the rest, one vertex for a triangle, two
for a quadrilateral.



-/
abbrev NormalDiscType : Type :=
  {p : Finset (Fin T.numVertices) × Finset (Fin T.numVertices) //
    p.1 ∈ T.simplicesOfDim 3 ∧ p.2 ⊆ p.1 ∧
      (p.2.card = 1 ∨ (p.2.card = 2 ∧ ∃ a ∈ p.2, ∀ b ∈ p.1, a ≤ b))}

/-- The tetrahedron of a disc type. -/
def NormalDiscType.tetrahedron {T : Triangulation M} (d : T.NormalDiscType) :
    Finset (Fin T.numVertices) :=
  d.1.1

/-- The vertices cut off by a disc type. -/
def NormalDiscType.part {T : Triangulation M} (d : T.NormalDiscType) :
    Finset (Fin T.numVertices) :=
  d.1.2

/-- An elementary disc of a given type in its tetrahedron, in barycentric coordinates: the image,
under a homeomorphism of the tetrahedron which maps each face to itself, of the flat triangle or
quadrilateral on which the coordinates of the vertices cut off add up to one half.



-/
def IsElementaryDisc (d : T.NormalDiscType) (E : Set (Fin T.numVertices → ℝ)) : Prop :=
  ∃ h : closedSimplex d.tetrahedron ≃ₜ closedSimplex d.tetrahedron,
    (∀ t ⊆ d.tetrahedron, ∀ x, (h x).1 ∈ closedSimplex t ↔ x.1 ∈ closedSimplex t) ∧
    E = (fun x ↦ (h x).1) '' {x | ∑ v ∈ d.part, x.1 v = 1 / 2}

/-- A normal surface with normal coordinates `v` in a triangulated 3-manifold: a properly embedded
surface that meets each tetrahedron in pairwise disjoint elementary discs, exactly `v d` of them
being of type `d`.

-/
structure IsNormalSurfaceWithCoordinates (S : Set M) (v : T.NormalDiscType → ℕ) : Prop where
  properlyEmbedded : IsTopologicalManifoldWithBoundary 3 M ∧ IsProperlyEmbeddedSurface S
  exists_discs : ∀ s ∈ T.simplicesOfDim 3,
    ∃ E : (Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (v d.1)) →
        Set (Fin T.numVertices → ℝ),
      (∀ i, T.IsElementaryDisc i.1.1 (E i)) ∧ Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
      ⋃ i, E i = Subtype.val '' (T.homeo ⁻¹' S) ∩ closedSimplex s

/-- A normal surface with respect to a triangulation: one having some normal coordinates.

-/
def IsNormalSurface (S : Set M) : Prop :=
  ∃ v, T.IsNormalSurfaceWithCoordinates S v

open Classical in
/-- The number of arcs which discs counted by `v` in a tetrahedron `s` leave on its face `F`
around the corner `a` of that face: one for each disc whose type separates `a` from the other two
corners. -/
noncomputable def arcCount {R : Type*} [AddCommMonoid R] (v : T.NormalDiscType → R)
    (s F : Finset (Fin T.numVertices)) (a : Fin T.numVertices) : R :=
  ∑ d with d.tetrahedron = s ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a), v d

/-- The matching equations: two tetrahedra with a common face induce equally many arcs around
each corner of that face.

-/
def SatisfiesMatchingEquations {R : Type*} [AddCommMonoid R] (v : T.NormalDiscType → R) : Prop :=
  ∀ s ∈ T.simplicesOfDim 3, ∀ s' ∈ T.simplicesOfDim 3, ∀ F ∈ T.simplicesOfDim 2,
    F ⊆ s → F ⊆ s' → ∀ a ∈ F, T.arcCount v s F a = T.arcCount v s' F a

/-- The quadrilateral condition: in each tetrahedron at most one type of quadrilateral has a
non-zero coordinate.

-/
def SatisfiesQuadrilateralCondition (v : T.NormalDiscType → ℕ) : Prop :=
  ∀ d d' : T.NormalDiscType, d.tetrahedron = d'.tetrahedron → d.part.card = 2 → d'.part.card = 2 →
    v d ≠ 0 → v d' ≠ 0 → d = d'

/-- The Haken normal cone: the real vectors with non-negative entries that satisfy the matching
equations.

-/
def normalCone : Set (T.NormalDiscType → ℝ) :=
  {x | (∀ d, 0 ≤ x d) ∧ T.SatisfiesMatchingEquations x}

/-- A vector of natural numbers lies on an extremal ray of the normal cone: it is non-zero, lies
in the cone, and two vectors of the cone which add up to it are multiples of it.


-/
def SpansExtremeRay (v : T.NormalDiscType → ℕ) : Prop :=
  v ≠ 0 ∧ (fun d ↦ (v d : ℝ)) ∈ T.normalCone ∧
    ∀ x ∈ T.normalCone, ∀ y ∈ T.normalCone, x + y = (fun d ↦ (v d : ℝ)) →
      ∃ c : ℝ, x = c • fun d ↦ (v d : ℝ)

/-- A vertex solution: the normal coordinates `v(S)` of a normal surface `S` that lie on an
extremal ray of the normal cone.

-/
def IsVertexSolution (v : T.NormalDiscType → ℕ) : Prop :=
  (∃ S : Set M, T.IsNormalSurfaceWithCoordinates S v) ∧ T.SpansExtremeRay v

/-- A minimal vertex solution: the smallest non-zero integral point of an extreme ray of the
normal cone.


-/
def IsMinimalVertexSolution (v : T.NormalDiscType → ℕ) : Prop :=
  T.SpansExtremeRay v ∧ ∀ w : T.NormalDiscType → ℕ, w ≠ 0 →
    (∃ c : ℝ, (fun d ↦ (w d : ℝ)) = c • fun d ↦ (v d : ℝ)) → ∀ d, v d ≤ w d

/-- A vertex surface: a normal surface whose normal coordinates form a vertex solution.



-/
def IsVertexSurface (S : Set M) : Prop :=
  ∃ v, T.IsNormalSurfaceWithCoordinates S v ∧ T.IsVertexSolution v

end Triangulation

/-- A spanning disc, or essential disc, in a compact 3-manifold with boundary, such as a knot
exterior: a properly embedded disc whose rim is a non-trivial simple closed curve in the boundary
surface.



-/
def IsSpanningDisc {M : Type*} [TopologicalSpace M] (D : Set M) : Prop :=
  (IsTopologicalManifoldWithBoundary 3 M ∧ CompactSpace M) ∧
    IsProperlyEmbeddedSurface D ∧ Nonempty (D ≃ₜ ClosedDisc) ∧
    IsNontrivialSimpleClosedCurve (Subtype.val ⁻¹' D : Set (manifoldBoundary 3 M))

end Canon
