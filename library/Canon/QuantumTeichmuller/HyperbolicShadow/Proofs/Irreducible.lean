/-
Mapping tori of punctured surfaces are irreducible.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ThurstonNorm.Proofs.CoverIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CoveringMap
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Surface.Punctured

/-!
# Irreducibility of mapping tori of open surfaces

The universal cover of a connected noncompact surface without boundary is an open simply
connected surface, so the product of the surface and the line is covered by three-space and is
irreducible.  Spheres of a mapping torus lift to that product, so the mapping torus is irreducible
too.  This applies to every surface with at least one puncture.

## Main results

* `Manifold3.isIrreducible_prod_real_of_noncompact`: the product with the line.
* `Manifold3.isIrreducible_mappingTorus_of_noncompact`: the mapping torus.
* `Surface.IsPuncturedSurface.isIrreducible_prod_real`,
  `Surface.IsPuncturedSurface.isIrreducible_mappingTorus`: the case of a punctured surface.
-/

open Set Topology Canon

noncomputable section

namespace Manifold3

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [NoncompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **The product of a connected noncompact surface and the line is irreducible**: it is covered
by three-space. -/
theorem isIrreducible_prod_real_of_noncompact : IsIrreducible (S × ℝ) := by
  have hS : IsTopologicalManifoldWithBoundary 2 S :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨V, _, q, hq⟩ := hS.exists_isUniversalCover
  have := hq.simplyConnectedSpace
  have : T2Space V := t2Space_of_isCoveringMap hq.isCoveringMap
  have : SecondCountableTopology V := secondCountableTopology_of_isCoveringMap hq.isCoveringMap
  have : NoncompactSpace V := not_compactSpace_iff.1 fun h =>
    not_compactSpace_iff.2 ‹NoncompactSpace S›
      (hq.surjective.compactSpace hq.isCoveringMap.continuous)
  let cV : ChartedSpace (EuclideanSpace ℝ (Fin 2)) V :=
    hq.isCoveringMap.isLocalHomeomorph.pullbackChartedSpace_o
  have hV : IsTopologicalManifoldWithBoundary 2 V :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have := hV.locallyPathConnectedSpace
  have : SimplyConnectedSpace (V × ℝ) := SimplyConnectedSpace.prod
  have hp : IsCoveringMap (Prod.map q (id : ℝ → ℝ)) := by
    have := (isCoveringMap_iff_isCoveringMapOn_univ.1 hq.isCoveringMap).prodMap_id (Y := ℝ)
    rwa [univ_prod_univ, ← isCoveringMap_iff_isCoveringMapOn_univ] at this
  exact isIrreducible_of_homeomorph_prod hp (hq.surjective.prodMap Function.surjective_id) hV
    (Homeomorph.refl (V × ℝ))

/-- **The mapping torus of a homeomorphism of a connected noncompact surface is irreducible.** -/
theorem isIrreducible_mappingTorus_of_noncompact (f : S ≃ₜ S) :
    IsIrreducible (MappingTorusB f) := fun _ hc =>
  exists_ball_of_bicollar_of_isPresentation (MappingTorusB.isPresentation_mk f)
    isIrreducible_prod_real_of_noncompact hc

end Manifold3

namespace Surface.IsPuncturedSurface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g k : ℕ}

/-- A surface with a puncture is not compact. -/
theorem noncompactSpace (h : IsPuncturedSurface ι g k) (hk : 1 ≤ k) : NoncompactSpace S := by
  obtain ⟨hbar, hι, hfin, hcard⟩ := h
  have := hbar.t2Space
  have := hbar.connectedSpace
  refine not_compactSpace_iff.1 fun _ => ?_
  have hne : (range ι).Nonempty :=
    have := (IsPuncturedSurface.isOfType ⟨hbar, hι, hfin, hcard⟩).connectedSpace
    range_nonempty ι
  have huniv : range ι = univ :=
    IsClopen.eq_univ ⟨(isCompact_range hι.continuous).isClosed, hι.isOpen_range⟩ hne
  rw [huniv, compl_univ, ncard_empty] at hcard
  omega

variable [ChartedSpace ℂ S]

/-- A punctured surface times the line is irreducible. -/
theorem isIrreducible_prod_real (h : IsPuncturedSurface ι g k) (hk : 1 ≤ k) :
    Manifold3.IsIrreducible (S × ℝ) := by
  have := h.isOfType.t2Space
  have := h.isOfType.connectedSpace
  have := h.noncompactSpace hk
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h.isOfType
  have := e.secondCountableTopology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
      rfl
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := ChartedSpace.comp _ ℂ S
  exact Manifold3.isIrreducible_prod_real_of_noncompact

/-- **The mapping torus of a homeomorphism of a punctured surface is irreducible.** -/
theorem isIrreducible_mappingTorus (h : IsPuncturedSurface ι g k) (hk : 1 ≤ k) (f : S ≃ₜ S) :
    Manifold3.IsIrreducible (MappingTorusB f) := by
  have := h.isOfType.t2Space
  have := h.isOfType.connectedSpace
  exact fun _ hc => Manifold3.exists_ball_of_bicollar_of_isPresentation
    (MappingTorusB.isPresentation_mk f) (h.isIrreducible_prod_real hk) hc

end Surface.IsPuncturedSurface

end
