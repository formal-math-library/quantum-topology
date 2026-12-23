import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing

noncomputable section
open JacobiDiagram (HalfEdge)

/-- A linear section, not the canonical one: a linear map `A'(X) → A(X)`, `X` without circles,
that is a section of the quotient map (hence injective). Every such section is a term, and
sections are in general not unique: adding a nonzero linear map into the framing relations gives
another (over `ℚ`, one interval: `exists_embedding_toLinearMap_ne`). Not
claimed: that a term is the canonical embedding `A'(X) ↪ A(X)` of the source, which is not
built here.
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
structure FramingFreeJacobiSpace.Embedding (R : Type*) [CommRing R] (X : TangleSkeleton)
    (Y : Type*) where
  toLinearMap : FramingFreeJacobiSpace R X Y →ₗ[R] JacobiSpace R X Y
  mkQ_comp : (JacobiSpace.framingRelations R X Y).mkQ ∘ₗ toLinearMap = LinearMap.id
  circles_eq_zero : X.circles = 0
