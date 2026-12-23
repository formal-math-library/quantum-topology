import Canon.Lemmas.Manifold3.SeifertBall
import Canon.Manifold3.GeometricDecomposition.Sanity
import Canon.Published3.Manifold3.GeometricPiece

/-!
# Tests for the geometric pieces of a 3-manifold

The pieces of a geometric decomposition are geometric, and where the boundary consists of tori the
decompositions are the families of disjoint incompressible tori whose pieces are Seifert fibred or
hyperbolic of finite volume.  The 3-sphere is Seifert fibred, the closed ball is hyperbolic of
infinite volume only, a point is neither.
-/

namespace Published3.Manifold3.GeometricPieceSanity

open _root_.Manifold3 Set

variable {M : Type*} [TopologicalSpace M]

/-- The pieces of a geometric decomposition are geometric. -/
theorem isGeometricPiece_of_isGeometricDecomposition {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) {x : M} (hx : x ∉ ⋃₀ 𝒯) :
    IsGeometricPiece (connectedComponentIn (⋃₀ 𝒯)ᶜ x) :=
  (h.2.2.2 x hx).imp id fun ⟨S, _⟩ => ⟨S⟩

/-- In a compact manifold with a boundary component that is not a torus, a geometric decomposition
is a finite family of disjoint two-sided incompressible tori with geometric pieces. -/
theorem isGeometricDecomposition_iff_isGeometricPiece [CompactSpace M] {𝒯 : Set (Set M)}
    (hM : ∃ y ∈ TopManifold.boundary 3 M,
      IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) :
    IsGeometricDecomposition 𝒯 ↔ 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
      ∀ x ∉ ⋃₀ 𝒯, IsGeometricPiece (connectedComponentIn (⋃₀ 𝒯)ᶜ x) :=
  isGeometricDecomposition_iff_nonempty_completeStructure hM

/-- In a manifold that is not compact or whose boundary components are tori, a geometric
decomposition is a finite family of disjoint two-sided incompressible tori with pieces that are
Seifert fibred or hyperbolic of finite volume. -/
theorem isGeometricDecomposition_iff_hasFiniteVolumePieces {𝒯 : Set (Set M)}
    (hM : CompactSpace M → ∀ y ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) :
    IsGeometricDecomposition 𝒯 ↔ 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
      HasFiniteVolumePieces (⋃₀ 𝒯) := by
  simp only [HasFiniteVolumePieces, ← lt_top_iff_ne_top]
  exact isGeometricDecomposition_iff_exists_volume_lt_top hM

/-- Pieces that are Seifert fibred or hyperbolic of finite volume are geometric. -/
theorem HasFiniteVolumePieces.isGeometricPiece {A : Set M} (h : HasFiniteVolumePieces A) {x : M}
    (hx : x ∉ A) : IsGeometricPiece (connectedComponentIn Aᶜ x) :=
  (h x hx).imp id fun ⟨S, _⟩ => ⟨S⟩

/-- The 3-sphere is a geometric piece: it is Seifert fibred. -/
theorem isGeometricPiece_sphere3 : IsGeometricPiece (univ : Set sphere3) :=
  Or.inl (nonempty_seifertFibration_sphere.map fun S => S.map (Homeomorph.Set.univ _).symm)

/-- The closed ball is a geometric piece: its interior is homeomorphic to hyperbolic space. -/
theorem isGeometricPiece_closedBall3 : IsGeometricPiece (univ : Set closedBall3) :=
  Or.inr nonempty_completeStructure_closedBall_diff_boundary

/-- The closed ball is not Seifert fibred, and its interior carries no complete hyperbolic structure
of finite volume. -/
theorem not_hasFiniteVolumePieces_closedBall3 : ¬HasFiniteVolumePieces (∅ : Set closedBall3) := by
  intro h
  have : PreconnectedSpace closedBall3 :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  have h0 := h ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (notMem_empty _)
  rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h0
  rcases h0 with ⟨⟨F⟩⟩ | ⟨S, hS⟩
  · exact isEmpty_seifertFibration_closedBall.false (F.map (Homeomorph.Set.univ _))
  · exact hS ((minimal_isGeometricDecomposition_closedBall3_iff ∅).2.2 S)

/-- A cusped hyperbolic manifold of finite volume. -/
theorem hasFiniteVolumePieces_picard :
    HasFiniteVolumePieces (∅ : Set (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma
      Hyperbolic.UpperHalfSpace)) := by
  have hvol : Hyperbolic.picardModel.volume < ⊤ :=
    lt_of_le_of_lt (Hyperbolic.picardModel.volume_le_of_covers
      Hyperbolic.Picard.measurableSet_coverSet Hyperbolic.Picard.exists_mem_isomGamma_mem_coverSet)
      Hyperbolic.Picard.volume_coverSet_lt_top
  have h := (isGeometricDecomposition_iff_hasFiniteVolumePieces fun _ y hy =>
    absurd hy (by simp [Hyperbolic.picardModel.boundary_eq_empty])).1
    (isGeometricDecomposition_empty_of_completeStructure Hyperbolic.picardModel hvol)
  simpa only [sUnion_empty] using h.2.2.2

/-- A point is neither Seifert fibred nor hyperbolic. -/
theorem not_isGeometricPiece_of_subsingleton {P : Set M} (hP : P.Subsingleton)
    (hne : P.Nonempty) : ¬IsGeometricPiece P := by
  have : Nonempty P := hne.to_subtype
  have : Subsingleton P := hP.coe_sort
  have : Subsingleton ↥(P \ TopManifold.boundary 3 M) := (hP.anti sdiff_subset).coe_sort
  rintro (⟨⟨S⟩⟩ | ⟨⟨S⟩⟩)
  · exact (isEmpty_seifertFibration_of_subsingleton _).false S
  · exact (isEmpty_completeStructure_of_subsingleton _).false S

end Published3.Manifold3.GeometricPieceSanity
