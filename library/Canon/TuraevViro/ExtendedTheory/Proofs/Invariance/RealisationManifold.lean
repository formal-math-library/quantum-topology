/-
The realisation of a combinatorial 3-manifold with boundary as a topological manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Bridge.Proofs.Triangulation.PLEquiv
import Canon.Lemmas.SimplicialComplex.ImageBoundary

/-!
# The standard realisation of a combinatorial 3-manifold

The standard realisation of an abstract complex whose complex in the free space on the vertices
is a combinatorial 3-manifold with boundary is a topological 3-manifold with boundary, and its
boundary points are those supported on a simplex of the boundary complex.

## Main results

* `ShortProofs.TVInvariance.isTopologicalManifoldWithBoundary_stdRealization`
* `ShortProofs.TVInvariance.mem_manifoldBoundary_stdRealization_iff`
-/

open Set Function Geometry Geometry.SimplicialComplex

noncomputable section

namespace ShortProofs.TVInvariance

variable {m : ℕ} (L : AbstractSimplicialComplex (Fin m))

open Classical in
/-- The standard realisation of a combinatorial 3-manifold with boundary is a topological
3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_stdRealization
    (hL : (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex
      ).IsCombinatorialManifoldWithBoundary 3) :
    Canon.IsTopologicalManifoldWithBoundary 3 L.stdRealization :=
  space_coordinateRealisation L ▸
    Canon.GluingSpines.isTopologicalManifoldWithBoundary_of_links
      (hL.imageOfInjOn (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).toLinearMap
        (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).injective)

open Classical in
/-- A point of the standard realisation of a combinatorial 3-manifold with boundary is a boundary
point exactly when its carrier lies in a simplex of the boundary complex. -/
theorem mem_manifoldBoundary_stdRealization_iff
    (hL : (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex
      ).IsCombinatorialManifoldWithBoundary 3) (x : L.stdRealization) :
    x ∈ Canon.manifoldBoundary 3 L.stdRealization ↔
      ∃ s : Finset (Fin m), (s.image fun i => Finsupp.single i (1 : ℝ)) ∈
          ((onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex).boundary 3).faces ∧
        ∀ i, (x : Fin m → ℝ) i ≠ 0 → i ∈ s := by
  set Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).toLinearMap
  have hΦ : Injective Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).injective
  have hK := hL.imageOfInjOn Φ hΦ
  have hT := Canon.GluingSpines.isTopologicalManifoldWithBoundary_of_links hK
  let h : (coordinateRealisation L).space ≃ₜ L.stdRealization :=
    Homeomorph.setCongr (space_coordinateRealisation L)
  rw [← Canon.image_manifoldBoundary h]
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [h.injective.mem_set_image,
    Canon.GluingSpines.mem_manifoldBoundary_iff_mem_space_boundary hK.1 hT,
    boundary_imageOfInjOn _ _ hΦ, space_imageOfInjOn]
  constructor
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 hz
    obtain ⟨s, hs, rfl⟩ := ht.1
    refine ⟨s, ht, fun i hi => by_contra fun his => hi ?_⟩
    show (y : Fin m → ℝ) i = 0
    rw [← hzy]
    refine (show convexHull ℝ (↑(s.image fun j => Finsupp.single j (1 : ℝ)) : Set (Fin m →₀ ℝ)) ⊆
      {f : Fin m →₀ ℝ | ∀ j, j ∉ s → f j = 0} from convexHull_min ?_ ?_) hzt i his
    · intro f hf j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
      exact Finsupp.single_eq_of_ne (fun h => hj (h ▸ hk))
    · intro f hf g hg a b _ _ _ j hj
      simp [hf j hj, hg j hj]
  · rintro ⟨s, hs, hys⟩
    refine ⟨Finsupp.equivFunOnFinite.symm y.1, mem_space_iff.2 ⟨_, hs, ?_⟩, by ext; simp [Φ]⟩
    have hy : (y : Fin m → ℝ) ∈ L.stdRealization := (h y).2
    obtain ⟨t, -, ⟨h0, h1⟩, -⟩ := mem_iUnion₂.1 hy
    have hsum : ∑ i ∈ s, (y : Fin m → ℝ) i = 1 := by
      rw [← h1]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by_contra fun h => hi (hys i h)
    rw [Finset.coe_image]
    have : Finsupp.equivFunOnFinite.symm y.1 =
        ∑ i ∈ s, (y : Fin m → ℝ) i • Finsupp.single i (1 : ℝ) := by
      ext j
      by_cases hj : j ∈ s
      · simp [Finsupp.single_apply, hj]
      · simp [Finsupp.single_apply, hj,
          show (y : Fin m → ℝ) j = 0 from by_contra fun h => hj (hys j h)]
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hsum
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

end ShortProofs.TVInvariance
