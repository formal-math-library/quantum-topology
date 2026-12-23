/-
Tests for reducing spheres.
-/
import Canon.Lemmas.Topology.Separating
import Canon.Manifold3.Irreducible.Sanity
import Canon.Published2.ThreeManifold.ReducingSphere

/-!
# Tests for reducing spheres

A space is irreducible exactly when it has no reducing sphere, so there are none in `ℝ³` and in `S³`
(Alexander's theorem).  In `S¹ × S²` every slice `{u} × S²` is one, and so is every bicollared
sphere that does not separate.
-/

namespace Published2.ThreeManifold.ReducingSphereSanity

open Metric Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Comparison. A space is irreducible exactly when it contains no reducing sphere. -/
theorem isIrreducible_iff : Manifold3.IsIrreducible M ↔ ∀ S : Set M, ¬ IsReducingSphere S := by
  constructor
  · rintro h S ⟨⟨c, hc, rfl⟩, hS⟩
    exact hS (h c hc)
  · intro h c hc
    by_contra hS
    exact h _ ⟨⟨c, hc, rfl⟩, hS⟩

/-- Property. Homeomorphisms carry reducing spheres to reducing spheres. -/
theorem isReducingSphere_image (e : M ≃ₜ N) {S : Set M} (h : IsReducingSphere S) :
    IsReducingSphere (e '' S) := by
  obtain ⟨⟨c, hc, rfl⟩, hS⟩ := h
  refine ⟨⟨e ∘ c, e.isOpenEmbedding.comp hc, Set.range_comp e fun x => c (x, 0)⟩, fun h => hS ?_⟩
  have := h.image_homeomorph e.symm
  rwa [← Set.image_comp, e.symm_comp_self, Set.image_id] at this

/-- Property. A bicollared sphere of a Hausdorff space whose complement is connected is a reducing
sphere. -/
theorem isReducingSphere_of_isPreconnected_compl [T2Space M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (h : IsPreconnected (Set.range fun x => c (x, 0))ᶜ) :
    IsReducingSphere (Set.range fun x => c (x, 0)) :=
  ⟨⟨c, hc, rfl⟩, fun hS => Manifold3.not_isPreconnected_compl_of_boundsBall c hc hS h⟩

/-- Example. The sphere `{u} × S²` is a reducing sphere of `S¹ × S²`. -/
theorem isReducingSphere_singleton_prod (u : Circle) :
    IsReducingSphere (({u} : Set Circle) ×ˢ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp) 0 zero_le_one)
  obtain ⟨c, hc, hr⟩ := Circle.exists_isOpenEmbedding_range_eq_singleton_prod
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine ⟨⟨Prod.map (u * ·) id ∘ c, ((Homeomorph.mulLeft u).isOpenEmbedding.prodMap
    IsOpenEmbedding.id).comp hc, ?_⟩, ?_⟩
  · have h : (Set.range fun x => (Prod.map (u * ·) id ∘ c) (x, 0)) =
        Prod.map (u * ·) id '' Set.range fun x => c (x, 0) := (Set.range_comp _ _)
    rw [h, hr, Set.prodMap_image_prod]
    simp
  · rintro ⟨f, hf, hopen, himg⟩
    exact Circle.image_sphere_ne_singleton_prod_univ _ u hf hopen himg

/-- Non-example. Euclidean 3-space contains no reducing sphere. -/
theorem not_isReducingSphere_euclideanSpace (S : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsReducingSphere S :=
  isIrreducible_iff.1 Manifold3.isIrreducible_euclideanSpace S

/-- Non-example. The 3-sphere contains no reducing sphere. -/
theorem not_isReducingSphere_sphere (S : Set {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) :
    ¬ IsReducingSphere S :=
  isIrreducible_iff.1 Manifold3.isIrreducible_sphere3 S

/-- Non-example. A point bounds no ball either, but it is no sphere, and so no reducing sphere. -/
theorem not_isReducingSphere_singleton (p : M) : ¬ IsReducingSphere ({p} : Set M) := by
  rintro ⟨⟨c, hc, h⟩, -⟩
  have h1 : c (⟨EuclideanSpace.single 0 1, by simp⟩, 0) ∈ ({p} : Set M) := h ▸ ⟨_, rfl⟩
  have h2 : c (⟨-EuclideanSpace.single 0 1, by simp⟩, 0) ∈ ({p} : Set M) := h ▸ ⟨_, rfl⟩
  have h3 := congrArg (fun q => (q.1 : EuclideanSpace ℝ (Fin 3)) 0)
    (hc.injective (h1.trans h2.symm))
  norm_num at h3

end Published2.ThreeManifold.ReducingSphereSanity
