import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleLevel
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.RegionMap
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.RegionSqueeze
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback

/-!
# Links of the thickened graph come from the middle surface

Every framed link of the open thickening of a graph model is isotopic to one of the thickened middle
surface, on which the test functions of the middle parts of the slabs have the same variation.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a link of the open thickening is that of a link of the thickened middle surface
along which each test function varies as along the given link. -/
theorem exists_regionSkein_eq (L : FramedLink I Γ.regionOpens) :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval),
      Γ.regionSkein R A (SkeinAlgebra.mk Γ.middleOrientation R A L') =
          SkeinModule.mk (o.restrict Γ.regionOpens) R A L ∧
        ∀ e, L'.variation (fun x => Γ.middleLevel e (Γ.thickMap x)) =
          (pieceLink L).variation (Γ.middleLevel e) := by
  obtain ⟨k, hk, hinj, himm, hk0, hk1, hfix⟩ := Γ.exists_squeeze_thickMap L.isCompact_image
  have hk' : ∀ s, ContMDiff I I ∞ (k s) := fun s =>
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  set K := L.map (hk' 1) (hinj 1) (himm 1)
  have hbij : ∀ x, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) I Γ.thickRegion x) := fun x =>
    (Γ.isOrientationPreserving_thickRegion x).bijective
  have hK : K.image ⊆ range Γ.thickRegion := by
    rw [FramedLink.image_map]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := hk1 x hx
    exact ⟨z, Subtype.ext hz⟩
  obtain ⟨L', hL'⟩ := K.exists_map_eq Γ.contMDiff_thickRegion Γ.injective_thickRegion hbij hK
  refine ⟨L', ?_, fun e => ?_⟩
  · rw [regionSkein_mk, regionLink, hL']
    refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ (.symm _ _ (.rel _ _
      (L.isotopyStep_map_family hk hinj himm hk0 rfl contMDiff_id (hk' 1) injective_id (hinj 1)
        (fun x => by simp [mfderiv_id, injective_id]) (himm 1)))) ?_)
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_map, tangentMap_id, image_id]
  · rw [show (pieceLink L).variation (Γ.middleLevel e) = L.variation fun x => Γ.middleLevel e x from
      rfl]
    have hvar : K.variation (fun x => Γ.middleLevel e x) =
        L.variation fun x => Γ.middleLevel e (k 1 x) := rfl
    rw [show L'.variation (fun x => Γ.middleLevel e (Γ.thickMap x)) =
        (L'.map Γ.contMDiff_thickRegion Γ.injective_thickRegion fun x => (hbij x).1).variation
          (fun x => Γ.middleLevel e x) from rfl, hL', hvar]
    exact congrArg L.variation (funext fun x => Γ.middleLevel_comp_eq e (hinj 1)
      (fun p hp hp0 y hy => (hfix e p hp hp0 y hy 1).self_of_nhds) x)

end Canon.Skein.GraphModel
