/-
The orbit map of a hyperelliptic involution.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.Quotient
import Canon.Lemmas.Surface.BirmanHilden.Deck
import Canon.Lemmas.Topology.OrbitMap
import Canon.Lemmas.Topology.SphereMappingClass.Model

/-!
# The orbit map of a hyperelliptic involution

The orbits of a hyperelliptic involution of a closed surface are the points of a sphere.

## Main results

* `Surface.exists_isOrbitMap_sphere`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The orbit space of a hyperelliptic involution is the sphere. -/
theorem exists_isOrbitMap_sphere {g : ℕ} (Sg : ClosedOriented S g)
    {ι : homeoGroup Sg.orientation (∅ : Set S)}
    (hι : IsHyperellipticHomeomorph Sg.orientation g ι) :
    ∃ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q := by
  have := Sg.isOfType.compactSpace
  obtain ⟨q, hq, hfib⟩ := BirmanHilden.exists_isBranchedOver Sg hι
  obtain ⟨e, -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
  refine ⟨⟨fun x => e.symm (q x), e.symm.continuous.comp hq.continuous_fun⟩,
    (Homeomorph.isOrbitMap_iff_of_involutive hι.1).2
      ⟨map_continuous _, e.symm.surjective.comp hq.surjective, fun x y => ?_⟩⟩
  change e.symm (q x) = e.symm (q y) ↔ _
  rw [e.symm.injective.eq_iff, hfib]

end Surface
