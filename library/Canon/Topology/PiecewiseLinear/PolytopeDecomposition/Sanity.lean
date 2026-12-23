import Canon.Lemmas.RefinedNotions.ClosedPLManifold
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.FiniteCompact
import Canon.Lemmas.CWComplex.HomotopyType

/-!
# Tests for closed oriented piecewise-linear manifolds
-/

namespace RefinedNotions.ClosedPLManifold

open Set Geometry Topology

variable {n m : ℕ} {M : Type*} [TopologicalSpace M]

/-- A closed manifold is compact. -/
theorem compactSpace (X : ClosedPLManifold n M) : CompactSpace M := by
  have : CompactSpace X.complex.space := isCompact_iff_compactSpace.1
    (SimplicialComplex.isCompact_space_of_finite_faces X.finite_faces)
  exact X.homeo.compactSpace

/-- The same manifold with the opposite orientation. -/
theorem exists_reverse (X : ClosedPLManifold n M) : ∃ Y : ClosedPLManifold n M,
    Y.N = X.N ∧ HEq Y.complex X.complex ∧ HEq Y.orientation fun s f => -X.orientation s f :=
  ⟨reverse X, rfl, HEq.rfl, HEq.rfl⟩

/-- The spheres of dimension 1, 2 and 3, as boundaries of simplices. -/
theorem exists_sphere (hm : m ≤ 2) :
    ∃ (X : ClosedPLManifold (m + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))
      (v : Fin (m + 3) ↪ EuclideanSpace ℝ (Fin X.N)), ∀ t, t ∈ X.complex.faces ↔
        ∃ s : Finset (Fin (m + 3)), s.Nonempty ∧ s ≠ Finset.univ ∧ s.map v = t := by
  refine ⟨sphere hm, ⟨ComplementaryLemmas.TetrahedronCap.unit,
    ComplementaryLemmas.TetrahedronCap.unit_injective⟩, fun t => ?_⟩
  refine ComplementaryLemmas.TetrahedronCap.mem_faces_facets.trans (exists_congr fun s => ?_)
  simp only [Finset.map_eq_image, ne_eq, Finset.eq_univ_iff_forall, Finset.mem_univ, true_and,
    not_forall]
  exact Iff.rfl

open scoped Classical in
/-- The notion is for dimensions up to 3, where triangulations are piecewise linear. -/
theorem isEmpty_of_three_lt (hn : 3 < n) :
    IsEmpty {X : ClosedPLManifold n M // ¬ X.complex.IsCombinatorialManifold n} :=
  ⟨fun X => X.2 (X.1.dim_le.resolve_left hn.not_ge)⟩

/-- The projective plane, triangulated with six vertices, carries no orientation. In the source
manifolds are oriented, so it is none. -/
theorem not_exists_projectivePlane (T : OrientedTriangulation 2 M)
    {v : Fin 6 → EuclideanSpace ℝ (Fin T.N)} (hv : Function.Injective v) :
    ¬ ∀ k, ∃ s ∈ T.complex.faces, (s : Set (EuclideanSpace ℝ (Fin T.N))) =
      range (v ∘ HemiIcosahedron.facet k) :=
  not_projectivePlane T hv

/-- An open set of the line that contains `p` is disconnected without `p`. -/
theorem not_isPreconnected_sdiff {V : Set (EuclideanSpace ℝ (Fin 1))} (hV : IsOpen V)
    {p : EuclideanSpace ℝ (Fin 1)} (hp : p ∈ V) : ¬ IsPreconnected (V \ {p}) := by
  intro h
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hV p hp
  have hdist : ∀ t : ℝ, dist (p + EuclideanSpace.single 0 t) p = |t| := fun t => by simp
  have hmem : ∀ t : ℝ, t ≠ 0 → |t| < δ → p + EuclideanSpace.single 0 t ∈ V \ {p} :=
    fun t ht h => ⟨hb (by rwa [Metric.mem_ball, hdist]), fun e => ht (by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) e
      simpa using this)⟩
  have hc := (h.image (fun x => x 0) (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) =>
    x 0).continuousOn).ordConnected
  have h1 := hc.out (mem_image_of_mem _ (hmem (-(δ / 2)) (by linarith) (by
    rw [abs_neg, abs_of_pos] <;> linarith))) (mem_image_of_mem _ (hmem (δ / 2) (by linarith) (by
    rw [abs_of_pos] <;> linarith)))
  obtain ⟨x, hx, hxp⟩ := h1 (show p 0 ∈ Icc _ _ by constructor <;> simp <;> linarith)
  exact hx.2 (by ext i; fin_cases i; exact hxp)

/-- An interval has a boundary, so it is no closed manifold. -/
theorem isEmpty_interval : IsEmpty (ClosedPLManifold 1 (Icc (0 : ℝ) 1)) := by
  refine ⟨fun X => ?_⟩
  let := X.chartedSpace
  let z : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 1)) z
  have hz : z ∈ e.source := mem_chart_source _ z
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 e.open_source z hz
  have hU : IsPreconnected (Metric.ball z ε \ {z}) := by
    have : Metric.ball z ε \ {z} = (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' (Ioo 0 ε) := by
      ext x
      have hx := x.2.1
      simp only [mem_sdiff, Metric.mem_ball, Subtype.dist_eq, mem_singleton_iff, mem_preimage,
        mem_Ioo, z, Real.dist_eq, sub_zero, abs_of_nonneg hx, Subtype.ext_iff]
      constructor
      · exact fun h => ⟨lt_of_le_of_ne hx (Ne.symm h.2), h.1⟩
      · exact fun h => ⟨h.2, h.1.ne'⟩
    rw [this]
    refine OrdConnected.isPreconnected ?_
    exact ordConnected_Ioo.preimage_mono (fun _ _ h => h)
  have := hU.image e (e.continuousOn.mono (sdiff_subset.trans hb))
  refine not_isPreconnected_sdiff (e.isOpen_image_of_subset_source Metric.isOpen_ball hb)
    (mem_image_of_mem e (Metric.mem_ball_self hε)) ?_
  rwa [← image_singleton, ← (e.injOn.mono hb).image_sdiff_subset (by simpa using hε)]

end RefinedNotions.ClosedPLManifold
