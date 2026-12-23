/-
Tests for closed oriented surfaces of genus `g`.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.CompactConnectedOriented
import Canon.Surface.Basic.Sanity
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Bordism.Basic

/-!
# Tests for `Surface.ClosedOriented`

* Examples: the standard surface of genus `g` in `ℝ³`, with the orientation given by its outward
  normal, is a closed oriented surface of genus `g`, and of no other genus; the unit sphere with
  its standard orientation is one of genus `0`, and of no other genus.
* Non-examples: the plane, which is oriented but not compact, has no such structure; neither has
  a surface that is not orientable or not homeomorphic to a standard closed surface, nor the
  disjoint union of two spheres, which is compact but not connected.
* Properties: a closed oriented surface is compact, connected and Hausdorff; it is homeomorphic
  to the standard surface of its genus, so one of genus zero is a sphere and one of genus one is
  a torus `Circle × Circle`; the genus is determined by the surface, and homeomorphic surfaces
  have the same genus; the first Betti number is twice the genus.
* The orientation is the only datum: two structures with the same orientation are equal, the
  reversed orientation gives another structure, and a closed orientable surface of genus `g` has
  exactly two structures of a closed oriented surface of genus `g`.  On the standard surface the
  half turn preserves the orientation and the reflection in the plane `z = 0` reverses it.
* A closed oriented surface is a closed oriented manifold of dimension two in the sense of
  `BordismB.ClosedOrientedManifold`, and a compact connected oriented surface in the sense of
  `Surface.CompactConnectedOriented`, which forgets the genus and allows a boundary.
-/

namespace Surface.ClosedOrientedSanity

open scoped Manifold ContDiff
open Surface.BasicSanity

/-! ### Examples and non-examples -/

/-- Example and value.  The standard surface of genus `g`, with the orientation given by its
outward normal, is a closed oriented surface of genus `g`, and it is one of no other genus. -/
theorem nonempty_standard_iff (g g' : ℕ) : Nonempty (ClosedOriented (standard g) g') ↔ g' = g :=
  ⟨fun ⟨Sg⟩ => isOfType_standard_iff.1 Sg.isOfType,
    fun h => ⟨⟨standardOrientation g, isOfType_standard_iff.2 h⟩⟩⟩

/-- Example.  There is a closed oriented surface of every genus, whose orientation is the one
given by the outward normal of the standard surface. -/
theorem exists_orientation_eq_standardOrientation (g : ℕ) :
    ∃ Sg : ClosedOriented (standard g) g, Sg.orientation = standardOrientation g :=
  ⟨⟨standardOrientation g, isOfType_standard_iff.2 rfl⟩, rfl⟩

/-- Example and value.  The unit sphere of `ℝ³` with its standard orientation is a closed
oriented surface of genus `0`, and it is one of no other genus. -/
theorem nonempty_sphere_iff (g : ℕ) :
    Nonempty (ClosedOriented (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g) ↔ g = 0 :=
  ⟨fun ⟨Sg⟩ => ((isOfType_sphere_iff g 0 0).1 Sg.isOfType).1,
    fun h => ⟨⟨Manifold.sphereOrientation 2, h ▸ isOfType_sphere⟩⟩⟩

/-- Non-example.  The plane is an oriented surface, but not a closed one: it carries no structure
of a closed oriented surface, of any genus. -/
theorem isEmpty_plane (g : ℕ) : IsEmpty (ClosedOriented (EuclideanSpace ℝ (Fin 2)) g) :=
  ⟨fun Sg => not_isOfType_plane g 0 Sg.isOfType⟩

/-- Non-example.  The plane is orientable, so it is closedness that fails for it. -/
theorem isOrientable_plane : Manifold.IsOrientableB (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  Manifold.isOrientable_euclideanSpace 2

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Characterisation.  A smooth surface has the structure of a closed oriented surface of genus
`g` exactly when it is orientable and homeomorphic to the standard closed surface of genus
`g`. -/
theorem nonempty_iff :
    Nonempty (ClosedOriented S g) ↔
      Manifold.IsOrientableB (𝓡 2) S ∧ Nonempty (S ≃ₜ standard g) :=
  ⟨fun ⟨Sg⟩ => ⟨⟨Sg.orientation⟩, Sg.isOfType.nonempty_homeomorph_standard⟩,
    fun ⟨⟨o⟩, ⟨e⟩⟩ => ⟨⟨o, isOfType_of_homeomorph_standard e⟩⟩⟩

/-- Non-example.  A surface that is not orientable has no structure of a closed oriented
surface. -/
theorem isEmpty_of_not_isOrientable (h : ¬ Manifold.IsOrientableB (𝓡 2) S) :
    IsEmpty (ClosedOriented S g) :=
  ⟨fun Sg => h ⟨Sg.orientation⟩⟩

/-! ### Properties -/

/-- Property.  A closed oriented surface is compact. -/
theorem compactSpace (Sg : ClosedOriented S g) : CompactSpace S :=
  compactSpace_of_isOfType Sg.isOfType

/-- Property.  A closed oriented surface is connected; in particular it is not empty. -/
theorem connectedSpace (Sg : ClosedOriented S g) : ConnectedSpace S :=
  connectedSpace_of_isOfType Sg.isOfType

/-- Property.  A closed oriented surface is a Hausdorff space. -/
theorem t2Space (Sg : ClosedOriented S g) : T2Space S :=
  t2Space_of_isOfType Sg.isOfType

/-- Property.  A closed oriented surface of genus `g` is homeomorphic to the standard surface of
genus `g`. -/
theorem nonempty_homeomorph_standard (Sg : ClosedOriented S g) : Nonempty (S ≃ₜ standard g) :=
  Sg.isOfType.nonempty_homeomorph_standard

/-- Value.  A closed oriented surface of genus zero is a sphere: it is homeomorphic to the unit
sphere of `ℝ³`. -/
theorem nonempty_homeomorph_sphere (Sg : ClosedOriented S 0) :
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_standard Sg
  obtain ⟨e'⟩ := isOfType_sphere.nonempty_homeomorph_standard
  exact ⟨e.trans e'.symm⟩

/-- Value.  A closed oriented surface of genus one is a torus: it is homeomorphic to the product
`Circle × Circle` of two circles. -/
theorem nonempty_homeomorph_torus (Sg : ClosedOriented S 1) : Nonempty (S ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := nonempty_homeomorph_standard Sg
  exact ⟨e.trans torusHomeomorphStandard.symm⟩

/-- Property.  The genus is determined by the surface. -/
theorem genus_unique {g' : ℕ} (Sg : ClosedOriented S g) (Sg' : ClosedOriented S g') : g = g' :=
  Sg.isOfType.genus_eq Sg'.isOfType

/-- Property.  Homeomorphic closed oriented surfaces have the same genus. -/
theorem genus_eq_of_homeomorph {S' : Type*} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] {g' : ℕ}
    (Sg : ClosedOriented S g) (Sg' : ClosedOriented S' g') (e : S ≃ₜ S') : g = g' :=
  ((isOfType_congr e g 0 0).1 Sg.isOfType).genus_eq Sg'.isOfType

/-- Value.  The first Betti number of a closed oriented surface of genus `g` is `2 g`: there are
`2 g` nowhere vanishing continuous complex functions on it such that every nowhere vanishing
continuous complex function is, for exactly one choice of the integer exponents, a product of
powers of them times the exponential of a continuous function. -/
theorem exists_log_basis (Sg : ClosedOriented S g) :
    ∃ V : Fin (2 * g) → S → ℂ, (∀ i, Continuous (V i)) ∧ (∀ i x, V i x ≠ 0) ∧
      ∀ f : S → ℂ, Continuous f → (∀ x, f x ≠ 0) →
        ∃! n : Fin (2 * g) → ℤ, ∃ φ : S → ℂ, Continuous φ ∧
          ∀ x, f x = (∏ i, V i x ^ n i) * Complex.exp (φ x) :=
  exists_log_basis_of_isOfType Sg.isOfType

/-! ### The orientation is the only datum -/

/-- Property.  Two structures of a closed oriented surface with the same orientation are
equal. -/
theorem eq_iff_orientation_eq (Sg Sg' : ClosedOriented S g) :
    Sg = Sg' ↔ Sg.orientation = Sg'.orientation :=
  ⟨fun h => h ▸ rfl, fun h => by cases Sg; cases Sg'; cases h; rfl⟩

/-- Property.  Reversing the orientation of a closed oriented surface gives another structure of
a closed oriented surface of the same genus. -/
theorem exists_orientation_eq_neg (Sg : ClosedOriented S g) :
    ∃ Sg' : ClosedOriented S g, Sg'.orientation = -Sg.orientation ∧ Sg' ≠ Sg := by
  have := connectedSpace Sg
  refine ⟨⟨-Sg.orientation, Sg.isOfType⟩, rfl, fun h => ?_⟩
  exact Sg.orientation.neg_ne_self (congrArg ClosedOriented.orientation h)

/-- Value.  A closed oriented surface of genus `g` has exactly two structures of a closed
oriented surface of genus `g`: its orientation and the reversed one. -/
theorem natCard_eq_two (Sg : ClosedOriented S g) : Nat.card (ClosedOriented S g) = 2 := by
  have := connectedSpace Sg
  rw [← Sg.orientation.card_eq_two]
  exact Nat.card_congr
    { toFun := fun Sg' => Sg'.orientation
      invFun := fun o => ⟨o, Sg.isOfType⟩
      left_inv := fun Sg' => by cases Sg'; rfl
      right_inv := fun _ => rfl }

end General

/-- Non-example.  Two disjoint spheres form a compact surface without boundary, but not a
connected one: their disjoint union carries no structure of a closed oriented surface, of any
genus. -/
theorem isEmpty_sphere_sum_sphere (g : ℕ) :
    IsEmpty (ClosedOriented (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g) := by
  refine ⟨fun Sg => ?_⟩
  have hc := connectedSpace Sg
  obtain ⟨Sg'⟩ := (nonempty_sphere_iff 0).2 rfl
  obtain ⟨x⟩ := (connectedSpace Sg').toNonempty
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨x⟩
  rcases isClopen_iff.1 (isClopen_range_inl (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) with h0 | h1
  · exact (Set.range_nonempty _).ne_empty h0
  · have h := Set.mem_univ (Sum.inr x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    rw [← h1] at h
    simp at h

/-- Value.  The standard surface of genus `g` has exactly two structures of a closed oriented
surface of genus `g`. -/
theorem natCard_standard (g : ℕ) : Nat.card (ClosedOriented (standard g) g) = 2 :=
  natCard_eq_two ⟨standardOrientation g, isOfType_standard_iff.2 rfl⟩

/-- Property.  The orientation is not decoration: on the standard closed oriented surface of genus
`g` the half turn `(x, y, z) ↦ (x, -y, -z)` preserves the orientation, while the reflection
`(x, y, z) ↦ (x, y, -z)` reverses it and does not preserve it. -/
theorem preserves_standardHalfTurn_and_reverses_standardMirror (g : ℕ)
    (Sg : ClosedOriented (standard g) g) (h : Sg.orientation = standardOrientation g) :
    Sg.orientation.Preserves Sg.orientation (standardHalfTurn g) ∧
      Sg.orientation.Reverses Sg.orientation (standardMirror g) ∧
      ¬ Sg.orientation.Preserves Sg.orientation (standardMirror g) := by
  rw [h]
  exact ⟨Surface.preserves_standardHalfTurn g, Surface.reverses_standardMirror g,
    Surface.not_preserves_standardMirror g⟩

/-! ### Closed oriented manifolds of dimension two -/

/-- Link.  A closed oriented surface is a closed oriented manifold of dimension two: there is one
with the same points, the same smooth structure and the same orientation. -/
theorem exists_closedOrientedManifold {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : ClosedOriented S g) :
    ∃ (M : BordismB.ClosedOrientedManifold 2) (e : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S),
      M.orientation.Preserves Sg.orientation e := by
  have := compactSpace Sg
  have := t2Space Sg
  exact ⟨⟨S, Sg.orientation⟩, Diffeomorph.refl _ _ _, Sg.orientation.preserves_id_self⟩

/-! ### Compact connected oriented surfaces -/

/-- Link.  A closed oriented surface of genus `g` is a compact connected oriented surface in the
sense of `Surface.CompactConnectedOriented`, with the same orientation, and there is exactly one
such structure.  That notion forgets the genus and allows a boundary; here the model is the
plane, so the boundary is empty. -/
theorem existsUnique_compactConnectedOriented {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : ClosedOriented S g) :
    ∃! T : CompactConnectedOriented (𝓡 2) S, T.orientation = Sg.orientation :=
  ⟨⟨Sg.orientation, finrank_euclideanSpace_fin, t2Space Sg, compactSpace Sg, connectedSpace Sg⟩,
    rfl, fun T hT => by cases T; cases hT; rfl⟩

/-- Link.  The two structures of a closed oriented surface of genus `g` on a surface give two
different structures of a compact connected oriented surface: the passage to
`Surface.CompactConnectedOriented` loses the genus only. -/
theorem compactConnectedOriented_injective {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg Sg' : ClosedOriented S g) (T T' : CompactConnectedOriented (𝓡 2) S)
    (hT : T.orientation = Sg.orientation) (hT' : T'.orientation = Sg'.orientation)
    (h : T = T') : Sg = Sg' :=
  (eq_iff_orientation_eq Sg Sg').2 (by rw [← hT, ← hT', h])

end Surface.ClosedOrientedSanity
