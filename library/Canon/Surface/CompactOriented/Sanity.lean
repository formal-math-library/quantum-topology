/-
Tests for compact oriented surfaces of genus `g` with `n` boundary circles.
-/
import Canon.Surface.CompactOriented
import Canon.Surface.CompactConnectedOriented
import Canon.Surface.ClosedOriented
import Canon.Surface.Basic.Sanity
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Sanity
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Surface.MarkedClassification
import Canon.Lemmas.Surface.DiscBoundaryArcs
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Lemmas.Surface.TypeOrientable
import Canon.Surface.Basic.Witnesses.AllTypes
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# Tests for `Surface.CompactOriented`

* Examples and values: the closed unit disc, with either orientation, is `Σ_{0,1}` and no other
  `Σ_{g,n}`; the torus is `Σ_{1,0}` and no other; the torus less an open disc carries the
  structure of `Σ_{1,1}`; there is a `Σ_{g,n}` for every pair `(g, n)`.
* Non-examples: the half-plane and the interior of a surface with boundary, such as the open
  disc, which are not compact; the Klein bottle, which is compact, connected and without
  boundary but not orientable.
* The content of `g` and `n`: the boundary has `n` components, and the first cohomology group has
  rank `2 g + n - 1`, or `2 g` for a closed surface; the surface is orientable.
* Properties: the surface is compact, connected and Hausdorff, its genus and its number of
  boundary circles are determined by it, and its boundary is empty exactly when `n = 0`.
* Links: the compact connected oriented surfaces in the sense of
  `Surface.CompactConnectedOriented` are exactly the compact oriented surfaces `Σ_{g,n}` for
  some `(g, n)`, with the same orientation.
-/

namespace Surface.CompactOrientedSanity

open scoped Manifold ContDiff
open Surface.BasicSanity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g n : ℕ}

/-- Example and value.  The closed unit disc is a compact oriented surface of genus `0` with one
boundary circle, and of no other type. -/
theorem nonempty_closedBall_iff (g n : ℕ) :
    Nonempty (CompactOriented (Manifold.ClosedBall 2) g n) ↔ g = 0 ∧ n = 1 := by
  have h : IsOfType (Manifold.ClosedBall 2) 0 1 0 := isOfType_closedDisc
  constructor
  · rintro ⟨T⟩
    exact ⟨T.isOfType.genus_unique h, T.isOfType.boundaryCount_unique h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Manifold.ClosedBall.orientation 2, h⟩⟩

/-- Example and value.  The torus, charted over the half-plane, is a compact oriented surface of
genus `1` with no boundary circle, and of no other type. -/
theorem nonempty_torus_iff (g n : ℕ) :
    Nonempty (CompactOriented Manifold.TorusOverHalfSpace g n) ↔ g = 1 ∧ n = 0 := by
  have h : IsOfType Manifold.TorusOverHalfSpace 1 0 0 := isOfType_torusOverHalfSpace
  constructor
  · rintro ⟨T⟩
    exact ⟨T.isOfType.genus_unique h, T.isOfType.boundaryCount_unique h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Manifold.TorusOverHalfSpace.orientation, h⟩⟩

/-- A topological surface of type `(g, n, 0)` is homeomorphic to a smooth surface over the
half-plane that carries the structure of `Σ_{g,n}`. -/
theorem exists_of_isOfType {X : Type} [TopologicalSpace X] {g n : ℕ} (h : IsOfType X g n 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S), Nonempty (CompactOriented S g n) ∧ Nonempty (S ≃ₜ X) := by
  obtain ⟨N, W, ⟨e⟩⟩ := h.exists_bordism
  exact ⟨W.carrier, inferInstance, inferInstance, inferInstance,
    ⟨⟨W.orientation, h.of_homeomorph e.symm⟩⟩, ⟨e⟩⟩

/-- Example.  For all `g` and `n` there is a compact oriented surface `Σ_{g,n}`. -/
theorem exists_all_types (g n : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S), Nonempty (CompactOriented S g n) := by
  obtain ⟨A, hA⟩ := exists_isOfType g n 0
  obtain ⟨S, i₁, i₂, i₃, h, -⟩ := exists_of_isOfType hA
  exact ⟨S, i₁, i₂, i₃, h⟩

/-- Example and value.  The torus `S¹ × S¹` less an open disc, the set of the points `(z, w)`
with `Re z + Re w + 3 Re z Re w ≤ 1`, is homeomorphic to a `Σ_{1,1}`. -/
theorem exists_oneHoledTorus :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S), Nonempty (CompactOriented S 1 1) ∧
        Nonempty (S ≃ₜ ↥{p : Circle × Circle |
          (p.1 : ℂ).re + (p.2 : ℂ).re + 3 * (p.1 : ℂ).re * (p.2 : ℂ).re ≤ 1}) :=
  exists_of_isOfType isOfType_oneHoledTorus

/-- Non-example.  The Klein bottle is a compact connected smooth surface without boundary, and it
is no `Σ_{g,n}`: it has no orientation. -/
theorem isEmpty_kleinBottle (g n : ℕ) :
    IsEmpty (CompactOriented Manifold.KleinBottle g n) :=
  ⟨fun T => Manifold.KleinBottle.not_isOrientable ⟨T.orientation⟩⟩

/-- Property.  The underlying type forces orientability: a surface of the type of `Σ_{g,n}` has
an orientation, and so has such a structure. -/
theorem nonempty_iff : Nonempty (CompactOriented S g n) ↔ IsOfType S g n 0 := by
  refine ⟨fun ⟨T⟩ => T.isOfType, fun h => ?_⟩
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := h.isOrientable
  exact ⟨⟨o, h⟩⟩

/-- Value.  The boundary of `Σ_{g,n}` has `n` connected components. -/
theorem natCard_boundary_components (T : CompactOriented S g n) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n :=
  T.isOfType.card_connectedComponents_boundary (𝓡∂ 2) (by simp)

/-- Value.  The first cohomology group of `Σ_{g,n}`, the homotopy classes of its maps to the
circle, is free of rank `2 g + n - 1` if `n > 0` and of rank `2 g` if `n = 0`. -/
theorem finrank_H1 {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (T : CompactOriented S g n) :
    (0 < n → Module.finrank ℤ (Bruschlinsky.H1 S) + 1 = 2 * g + n) ∧
      (n = 0 → Module.finrank ℤ (Bruschlinsky.H1 S) = 2 * g) :=
  T.isOfType.finrank_H1.2

/-- Non-example.  The closed half-plane is an oriented surface with boundary, but it is not
compact: it is no `Σ_{g,n}`. -/
theorem isEmpty_halfPlane : IsEmpty (CompactOriented (EuclideanHalfSpace 2) g n) :=
  ⟨fun T => DiscBoundary.not_compactSpace_euclideanHalfSpace (compactSpace_of_isOfType T.isOfType)⟩

/-- Property.  A compact oriented surface is compact, connected and Hausdorff. -/
theorem compact_connected_t2 (T : CompactOriented S g n) :
    CompactSpace S ∧ ConnectedSpace S ∧ T2Space S :=
  ⟨compactSpace_of_isOfType T.isOfType, connectedSpace_of_isOfType T.isOfType,
    t2Space_of_isOfType T.isOfType⟩

/-- Non-example.  The interior of a compact surface with boundary, for example the open disc, is
an oriented smooth surface with punctures instead of boundary circles.  It is not compact: it is
no `Σ_{g,n}`. -/
theorem isEmpty_interior [T2Space S] (T : CompactOriented S g n) (hn : n ≠ 0)
    (U : TopologicalSpace.Opens S) (hU : (U : Set S) = (𝓡∂ 2).interior S) (g' n' : ℕ) :
    IsEmpty (CompactOriented U g' n') := by
  refine ⟨fun T' => ?_⟩
  have hc : CompactSpace U := compactSpace_of_isOfType T'.isOfType
  have hclosed : IsClosed ((𝓡∂ 2).interior S) :=
    hU ▸ (isCompact_iff_compactSpace.2 hc).isClosed
  have := compactSpace_of_isOfType T.isOfType
  have : CompactSpace ((𝓡∂ 2).interior S) :=
    isCompact_iff_compactSpace.1 hclosed.isCompact
  have h := (T.isOfType.interior (𝓡∂ 2) (by simp)).eq_zero_of_compactSpace
  omega

/-- Property.  The genus and the number of boundary circles are determined by the surface. -/
theorem type_unique {g' n' : ℕ} (T : CompactOriented S g n) (T' : CompactOriented S g' n') :
    g = g' ∧ n = n' :=
  ⟨T.isOfType.genus_unique T'.isOfType, T.isOfType.boundaryCount_unique T'.isOfType⟩

/-- Property.  The boundary of the manifold is empty exactly when there is no boundary circle,
that is for a closed surface. -/
theorem boundary_eq_empty_iff (T : CompactOriented S g n) : (𝓡∂ 2).boundary S = ∅ ↔ n = 0 := by
  rw [← T.isOfType.topManifold_boundary_eq_empty_iff,
    T.isOfType.topManifold_boundary_eq_setOf_not_isPlanarAt,
    boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) (by simp)]

/-- Link.  A smooth surface with boundary is a compact connected oriented surface exactly when
it is a compact oriented surface `Σ_{g,n}` for some `g` and `n`, with the same orientation. -/
theorem exists_iff_compactConnectedOriented (o : Manifold.Orientation (𝓡∂ 2) S) :
    (∃ T : CompactConnectedOriented (𝓡∂ 2) S, T.orientation = o) ↔
      ∃ (g n : ℕ) (T : CompactOriented S g n), T.orientation = o := by
  constructor
  · rintro ⟨T, rfl⟩
    have := T.t2Space
    have := T.compactSpace
    have := T.connectedSpace
    obtain ⟨L, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact T.orientation
    obtain ⟨g, n, hS⟩ := W.exists_isOfType_of_connectedSpace e.toHomeomorph
    exact ⟨g, n, ⟨T.orientation, hS⟩, rfl⟩
  · rintro ⟨g, n, T, rfl⟩
    exact ⟨⟨T.orientation, finrank_euclideanSpace_fin, t2Space_of_isOfType T.isOfType,
      compactSpace_of_isOfType T.isOfType, connectedSpace_of_isOfType T.isOfType⟩, rfl⟩

/-- Value.  The orientation is the only datum, and its reversal gives the other structure: there
are exactly two structures of `Σ_{g,n}` on such a surface. -/
theorem natCard_eq_two (T : CompactOriented S g n) : Nat.card (CompactOriented S g n) = 2 := by
  have := connectedSpace_of_isOfType T.isOfType
  rw [← T.orientation.card_eq_two]
  exact Nat.card_congr
    { toFun := fun T' => T'.orientation
      invFun := fun o => ⟨o, T.isOfType⟩
      left_inv := fun T' => by cases T'; rfl
      right_inv := fun _ => rfl }

end Surface.CompactOrientedSanity
