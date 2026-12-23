/-
Tests for compact connected oriented surfaces.
-/
import Canon.Surface.CompactConnectedOriented
import Canon.Surface.ClosedOriented
import Canon.Surface.Basic.Sanity
import Canon.Surface.Torus
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Bordism.Basic
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Tests for `Surface.CompactConnectedOriented`

* Examples: the unit sphere of `ℝ³` and the torus, which have no boundary; the closed unit disc,
  whose boundary is the unit circle; the annulus `S¹ × [0, 1]`, whose boundary is not empty; the
  square `[0, 1] × [0, 1]`, a disc with corners.
* Non-examples: the plane, which is not compact; the interval, the circle and the 3-sphere,
  which are not of dimension two; a disjoint union of two non-empty surfaces, which is not
  connected; a surface that is not orientable.
* Properties: a compact connected oriented surface is not empty, has a countable basis and has
  `n` distinct points in its interior for every `n`; the orientation is the only datum, there
  are exactly two structures on such a surface, and the reversed orientation gives the other
  one; the thickened surface `S × [0, 1]` is a compact connected Hausdorff manifold of dimension
  three.
* Links: a closed oriented surface of genus `g` is a compact connected oriented surface, and a
  compact connected oriented surface modelled on the plane is a closed oriented manifold of
  dimension two.
-/

namespace Surface.CompactConnectedOrientedSanity

open scoped Manifold ContDiff

/-! ### Examples -/

/-- The unit sphere of `ℝ³` is connected. -/
theorem connectedSpace_sphere :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Example.  The unit sphere of `ℝ³` with its standard orientation is a compact connected
oriented surface. -/
theorem exists_orientation_eq_sphereOrientation :
    ∃ T : CompactConnectedOriented (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1),
      T.orientation = Manifold.sphereOrientation 2 :=
  ⟨⟨Manifold.sphereOrientation 2, finrank_euclideanSpace_fin, inferInstance, inferInstance,
    connectedSpace_sphere⟩, rfl⟩

/-- The circle is connected. -/
theorem connectedSpace_circle : ConnectedSpace Circle :=
  Circle.exp_surjective.connectedSpace Circle.exp.continuous

/-- The product of two lines has dimension two. -/
theorem finrank_prod_line :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
  simp

/-- Example.  The torus `S¹ × S¹` with its standard orientation is a compact connected oriented
surface. -/
theorem exists_orientation_eq_torusOrientation :
    ∃ T : CompactConnectedOriented ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      T.orientation = torusOrientation := by
  have := connectedSpace_circle
  exact ⟨⟨torusOrientation, finrank_prod_line, inferInstance, inferInstance, inferInstance⟩, rfl⟩

/-- Example (the disc).  The closed unit disc of the plane with its standard orientation is a
compact connected oriented surface.  Its boundary is the unit circle and its interior is the
open unit disc. -/
theorem exists_orientation_eq_closedBallOrientation :
    (∃ T : CompactConnectedOriented (𝓡∂ 2) (Manifold.ClosedBall 2),
      T.orientation = Manifold.ClosedBall.orientation 2) ∧
      (𝓡∂ 2).boundary (Manifold.ClosedBall 2) = {x | ‖x.val‖ = 1} ∧
      (𝓡∂ 2).interior (Manifold.ClosedBall 2) = {x | ‖x.val‖ < 1} :=
  ⟨⟨⟨Manifold.ClosedBall.orientation 2, finrank_euclideanSpace_fin, inferInstance, inferInstance,
    inferInstance⟩, rfl⟩, Manifold.ClosedBall.boundary_eq, Manifold.ClosedBall.interior_eq⟩

/-- Example (a surface with boundary).  The annulus `S¹ × [0, 1]`, with the product of the
counterclockwise orientation of the circle and the orientation of the interval, is a compact
connected oriented surface, and its boundary is not empty. -/
theorem exists_annulus :
    (∃ T : CompactConnectedOriented ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1),
      T.orientation = circleOrientation.prod (Manifold.Orientation.icc 0 1)) ∧
      (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)).Nonempty := by
  have := connectedSpace_circle
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  refine ⟨⟨⟨circleOrientation.prod (Manifold.Orientation.icc 0 1), finrank_prod_line,
    inferInstance, inferInstance, inferInstance⟩, rfl⟩, ?_⟩
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  exact ⟨(1, ⊥), Set.mem_univ _, Set.mem_insert _ _⟩

/-- Example (a disc, with corners).  The square `[0, 1] × [0, 1]`, with the product of the
orientations of the two intervals, is a compact connected oriented surface. -/
theorem exists_square :
    ∃ T : CompactConnectedOriented ((𝓡∂ 1).prod (𝓡∂ 1)) (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
      T.orientation = (Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1) := by
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  exact ⟨⟨(Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1), finrank_prod_line,
    inferInstance, inferInstance, inferInstance⟩, rfl⟩

/-! ### Non-examples -/

/-- Non-example (compactness).  The plane is a connected oriented surface, but it is not
compact: it carries no structure of a compact connected oriented surface. -/
theorem isEmpty_plane : IsEmpty (CompactConnectedOriented (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
  ⟨fun T => by
    have := T.compactSpace
    exact not_compactSpace_iff.2 inferInstance this⟩

/-- Non-example (dimension).  The interval `[0, 1]` is compact, connected and oriented, but of
dimension one. -/
theorem isEmpty_interval : IsEmpty (CompactConnectedOriented (𝓡∂ 1) (Set.Icc (0 : ℝ) 1)) :=
  ⟨fun T => by
    have h := T.finrank_eq_two
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

/-- Non-example (dimension).  The circle is compact, connected and oriented, but of dimension
one. -/
theorem isEmpty_circle : IsEmpty (CompactConnectedOriented (𝓡 1) Circle) :=
  ⟨fun T => by
    have h := T.finrank_eq_two
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

/-- Non-example (dimension).  The 3-sphere is compact, connected and oriented, but of dimension
three. -/
theorem isEmpty_threeSphere :
    IsEmpty (CompactConnectedOriented (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :=
  ⟨fun T => by
    have h := T.finrank_eq_two
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Non-example (connectedness).  The disjoint union of two non-empty surfaces carries no
structure of a compact connected oriented surface. -/
theorem isEmpty_sum {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
    [Nonempty S] [Nonempty S'] : IsEmpty (CompactConnectedOriented I (S ⊕ S')) :=
  ⟨fun T => by
    have := T.connectedSpace
    have h1 : IsClopen (Set.range (Sum.inl : S → S ⊕ S')) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    rcases isClopen_iff.1 h1 with h3 | h3
    · exact (Set.range_nonempty (Sum.inl : S → S ⊕ S')).ne_empty h3
    · have h4 : (Sum.inr (Classical.arbitrary S') : S ⊕ S') ∈
          Set.range (Sum.inl : S → S ⊕ S') := h3 ▸ Set.mem_univ _
      obtain ⟨x, hx⟩ := h4
      exact Sum.inl_ne_inr hx⟩

/-- Non-example (orientation).  A surface that is not orientable carries no structure of a
compact connected oriented surface. -/
theorem isEmpty_of_not_isOrientable [FiniteDimensional ℝ E] (h : ¬ Manifold.IsOrientableB I S) :
    IsEmpty (CompactConnectedOriented I S) :=
  ⟨fun T => h ⟨T.orientation⟩⟩

/-! ### Properties -/

/-- Characterisation.  A smooth manifold has the structure of a compact connected oriented
surface exactly when it is orientable, of dimension two, Hausdorff, compact and connected. -/
theorem nonempty_iff [FiniteDimensional ℝ E] :
    Nonempty (CompactConnectedOriented I S) ↔
      Manifold.IsOrientableB I S ∧ Module.finrank ℝ E = 2 ∧ T2Space S ∧ CompactSpace S ∧
        ConnectedSpace S :=
  ⟨fun ⟨T⟩ => ⟨⟨T.orientation⟩, T.finrank_eq_two, T.t2Space, T.compactSpace, T.connectedSpace⟩,
    fun ⟨⟨o⟩, h1, h2, h3, h4⟩ => ⟨⟨o, h1, h2, h3, h4⟩⟩⟩

/-- Property.  A compact connected oriented surface is not empty. -/
theorem nonempty (T : CompactConnectedOriented I S) : Nonempty S :=
  T.connectedSpace.toNonempty

/-- Property.  The model vector space of a compact connected oriented surface has finite
dimension. -/
theorem finiteDimensional (T : CompactConnectedOriented I S) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by rw [T.finrank_eq_two]; norm_num)

/-- Property.  A compact connected oriented surface has a countable basis of open sets. -/
theorem secondCountableTopology (T : CompactConnectedOriented I S) :
    SecondCountableTopology S := by
  have := finiteDimensional T
  have := T.compactSpace
  have := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H S

/-- Property (points of the interior).  A compact connected oriented surface has `n` distinct
points in its interior, for every `n`; the interior is dense in the surface. -/
theorem exists_injective_mem_interior (T : CompactConnectedOriented I S) (n : ℕ) :
    (∃ x : Fin n → S, Function.Injective x ∧ ∀ i, x i ∈ I.interior S) ∧
      Dense (I.interior S) := by
  have := nonempty T
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [T.finrank_eq_two]; norm_num)
  exact ⟨I.exists_injective_mem_interior n, I.dense_interior⟩

/-- Property.  Two structures of a compact connected oriented surface with the same orientation
are equal: the orientation is the only datum. -/
theorem eq_iff_orientation_eq (T T' : CompactConnectedOriented I S) :
    T = T' ↔ T.orientation = T'.orientation :=
  ⟨fun h => h ▸ rfl, fun h => by cases T; cases T'; cases h; rfl⟩

/-- Property.  Reversing the orientation of a compact connected oriented surface gives another
structure of a compact connected oriented surface. -/
theorem exists_orientation_eq_neg (T : CompactConnectedOriented I S) :
    ∃ T' : CompactConnectedOriented I S, T'.orientation = -T.orientation ∧ T' ≠ T := by
  have := nonempty T
  refine ⟨⟨-T.orientation, T.finrank_eq_two, T.t2Space, T.compactSpace, T.connectedSpace⟩, rfl,
    fun h => ?_⟩
  exact T.orientation.neg_ne_self (congrArg CompactConnectedOriented.orientation h)

/-- Value.  A compact connected oriented surface has exactly two structures of a compact
connected oriented surface: its orientation and the reversed one. -/
theorem natCard_eq_two (T : CompactConnectedOriented I S) :
    Nat.card (CompactConnectedOriented I S) = 2 := by
  have := finiteDimensional T
  have := T.connectedSpace
  rw [← T.orientation.card_eq_two]
  exact Nat.card_congr
    { toFun := fun T' => T'.orientation
      invFun := fun o => ⟨o, T.finrank_eq_two, T.t2Space, T.compactSpace, T.connectedSpace⟩
      left_inv := fun T' => by cases T'; rfl
      right_inv := fun _ => rfl }

/-- Property (the thickened surface).  The product of a compact connected oriented surface with
the interval `[0, 1]` is a compact connected Hausdorff manifold of dimension three. -/
theorem thickened (T : CompactConnectedOriented I S) :
    CompactSpace (S × Set.Icc (0 : ℝ) 1) ∧ ConnectedSpace (S × Set.Icc (0 : ℝ) 1) ∧
      T2Space (S × Set.Icc (0 : ℝ) 1) ∧ Module.finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3 := by
  have := finiteDimensional T
  have := T.compactSpace
  have := T.connectedSpace
  have := T.t2Space
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Module.finrank_prod, T.finrank_eq_two, finrank_euclideanSpace_fin]

end General

/-- Value.  The unit sphere of `ℝ³` has exactly two structures of a compact connected oriented
surface. -/
theorem natCard_sphere :
    Nat.card (CompactConnectedOriented (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) = 2 := by
  obtain ⟨T, -⟩ := exists_orientation_eq_sphereOrientation
  exact natCard_eq_two T

/-! ### Closed oriented surfaces -/

/-- Link.  A closed oriented surface of genus `g` is a compact connected oriented surface, with
the same orientation. -/
theorem exists_of_closedOriented {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : ClosedOriented S g) :
    ∃ T : CompactConnectedOriented (𝓡 2) S, T.orientation = Sg.orientation :=
  ⟨⟨Sg.orientation, finrank_euclideanSpace_fin,
    Surface.BasicSanity.t2Space_of_isOfType Sg.isOfType,
    Surface.BasicSanity.compactSpace_of_isOfType Sg.isOfType,
    Surface.BasicSanity.connectedSpace_of_isOfType Sg.isOfType⟩, rfl⟩

/-- Link.  A compact connected oriented surface modelled on the plane, so without boundary, is a
closed oriented manifold of dimension two: there is one with the same points, the same smooth
structure and the same orientation. -/
theorem exists_closedOrientedManifold {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (T : CompactConnectedOriented (𝓡 2) S) :
    ∃ (M : BordismB.ClosedOrientedManifold 2) (e : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S),
      M.orientation.Preserves T.orientation e := by
  have := T.compactSpace
  have := T.t2Space
  exact ⟨⟨S, T.orientation⟩, Diffeomorph.refl _ _ _, T.orientation.preserves_id_self⟩

end Surface.CompactConnectedOrientedSanity
