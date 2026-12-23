/-
Images of peripheral classes exist and are unique on a manifold bounded by tori.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Torus
import Canon.Bridge.Proofs.TuraevViro.TorusBoundary
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Images of peripheral classes

The truncation triangles of an ideal triangulation make up the boundary of the manifold.  When
the boundary consists of tori, the peripheral homology of a triangulation is its first singular
homology, so every class has exactly one image under every homeomorphism.

## Main results

* `SpineCalculus.truncationSurface_eq_boundary`: the truncation surface is the boundary.
* `SpineCalculus.existsUnique_isImageClass`: images exist and are unique.
-/

noncomputable section

open scoped Manifold
open TuraevViro TuraevViro.GluedTetrahedra

universe u v

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N] [T2Space N]
  [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- **The truncation surface is the boundary** of the manifold. -/
theorem truncationSurface_eq_boundary (T : GluedTetrahedra N) :
    T.truncationSurface = (𝓡∂ 3).boundary N := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have hman : Canon.IsTopologicalManifoldWithBoundary 3 N :=
    ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N,
      fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  rw [← Canon.manifoldBoundary_eq_boundary,
    ← T.toOtherGluing.image_truncationTriangles_eq_manifoldBoundary
      (T.otherSpaceHomeomorph.symm.trans T.homeo) hman]
  ext x
  constructor
  · rintro ⟨t, a, p, ha, hpa, rfl⟩
    exact ⟨Quot.mk _ (T.otherPieces ⟨t, p⟩), ⟨_, rfl, a, ha, hpa⟩, rfl⟩
  · rintro ⟨_, ⟨q, rfl, a, ha, hqa⟩, rfl⟩
    obtain ⟨⟨t, p⟩, rfl⟩ := T.otherPieces.surjective q
    exact ⟨t, a, p, ha, hqa, rfl⟩

omit [T2Space N] [CompactSpace N] in
/-- The data of the boundary tori, for the surfaces of all triangulations of the manifold. -/
theorem exists_tori {r : ℕ} (hN : Nonempty (Manifold3.BoundaryTori N r)) :
    ∃ e : Fin r → Circle × Circle → N, (∀ i, Topology.IsEmbedding (e i)) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (e i)) ∧
      ⋃ i, Set.range (e i) = (𝓡∂ 3).boundary N :=
  let ⟨b⟩ := hN
  ⟨b.torus, b.isEmbedding, b.disjoint, b.iUnion_range⟩

/-- **Images of peripheral classes exist and are unique** under every homeomorphism onto a
manifold bounded by tori. -/
theorem existsUnique_isImageClass {r : ℕ} (hN : Nonempty (Manifold3.BoundaryTori N r))
    (f : M ≃ₜ N) {T : GluedTetrahedra M} (h : T.IsOrientedIdeal) {T' : GluedTetrahedra N}
    (h' : T'.IsOrientedIdeal) (x : T.PeripheralHomology) :
    ∃! x', T.IsImageClass f T' x x' := by
  obtain ⟨e, he, hd, hu⟩ := exists_tori hN
  exact existsUnique_isImageClass_refl (T := transport T f) h
    (h'.isTorusCusped hN) (truncationSurface_eq_boundary _) (truncationSurface_eq_boundary _)
    he hd hu x

end SpineCalculus

end
