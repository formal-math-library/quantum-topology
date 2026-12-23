import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelBandGraph
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.RealisedStates
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateBound
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProducts
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SurfaceLinks

/-!
# The states of a graph model span

For a connected graph model, if the links of the thickened middle surface of bounded variation of
the test functions are combinations of diagrams of proportionally many chords, and the diagrams
obey the rules of the chord calculus, then the states of the graph span the links of bounded
variation of the open thickening: crossingless diagrams without turns suffice, they are no more
than the states of the graph at a proportional level, and their standard links vary linearly in the
number of chords.
-/

noncomputable section

open Set Function Submodule Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

open BandModel (BandData diagramSkein weightSpan)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) {K : Type*} [Field K] (A : Kˣ)

/-- States span, given the rules of the chord calculus for the skeins of diagrams and diagrams of
proportional weight for the links of bounded variation. -/
theorem hasStateSpanning_of_rules (hc : Γ.IsConnectedGraph)
    (C : Rules (Fin Γ.bandGraph.numEdges) K (SkeinAlgebra Γ.middleOrientation K A))
    (hdisc : C.disc = Γ.bandGraph.sideDisc)
    (hval : C.val = diagramSkein Γ.middleOrientation K A Γ.bandGraph)
    (hweight : ∃ c, ∀ (N : ℕ)
      (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval)),
      (∀ e, L.variation (fun x => Γ.middleLevel e (Γ.thickMap x)) ≤ N) →
        SkeinAlgebra.mk Γ.middleOrientation K A L ∈
          weightSpan Γ.middleOrientation K A Γ.bandGraph (c * (N + 1))) :
    Γ.HasStateSpanning A := by
  classical
  obtain ⟨c, hweight⟩ := hweight
  obtain ⟨K₁, hK₁⟩ := Γ.exists_stateCount_bandGraph_le hc
  have hG := Γ.isBandGraph_bandGraph
  obtain ⟨Q, link, hQ, hlink, hvar⟩ := hG.exists_realisedLinks
  have hside : ∀ s t, C.disc s = C.disc t →
      Γ.bandGraph.sideSquare s = Γ.bandGraph.sideSquare t := fun s t h => by
    rw [hdisc] at h
    exact Fin.ext h
  choose S₀ hfin hcard hmem hspan using fun N : ℕ =>
    C.exists_spanning_states Γ.bandGraph.sideSquare hside (c * (N + 1))
  have hstate : ∀ N, ∀ l ∈ S₀ N, IsState Γ.bandGraph.sideDisc l ∧ l.length ≤ c * (N + 1) :=
    fun N l hl => ⟨hdisc ▸ (hmem N l hl).1, (hmem N l hl).2.2.2.1⟩
  refine ⟨Fintype.card Γ.Edge, fun j => Γ.middleLevel ((Fintype.equivFin Γ.Edge).symm j), K₁ * c,
    Γ.thickMap '' Q, fun N => (fun l => Γ.regionLink (link l)) '' S₀ N,
    fun j => Γ.contMDiff_middleLevel _, hQ.image Γ.contMDiff_thickMap.continuous,
    image_subset_iff.2 fun x _ => Γ.thickMap_mem_region x,
    fun N => ⟨(hfin N).image _, ?_⟩, ?_, fun h hh => ?_, fun N L hL => ?_⟩
  · have h := (hcard N).trans (hK₁ (c * (N + 1)))
    rw [mul_assoc]
    exact (ncard_image_le (hfin N)).trans (by exact_mod_cast h)
  · rintro N _ ⟨l, hl, rfl⟩
    rw [show pieceLink (Γ.regionLink (link l)) = ((link l).map Γ.contMDiff_thickRegion
      Γ.injective_thickRegion Γ.isOrientationPreserving_thickRegion.injective_mfderiv).map
      contMDiff_subtype_val Subtype.val_injective
      (injective_mfderiv_opens_val_of_isManifold Γ.regionOpens) from rfl,
      FramedLink.image_map, FramedLink.image_map, image_image]
    exact image_mono (hlink l (hstate N l hl).1).2
  · obtain ⟨D, hD⟩ := hvar (fun x => h (Γ.thickMap x)) (hh.comp Γ.contMDiff_thickMap)
    refine ⟨D * c, ?_⟩
    rintro N _ ⟨l, hl, rfl⟩
    obtain ⟨hs, hlen⟩ := hstate N l hl
    rw [show (pieceLink (Γ.regionLink (link l))).variation h =
      (link l).variation (fun x => h (Γ.thickMap x)) from rfl]
    refine (hD l hs).trans ?_
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) (Nat.cast_nonneg _)
  · obtain ⟨L', hL', hvar'⟩ := Γ.exists_regionSkein_eq K A L
    have hle : weightSpan Γ.middleOrientation K A Γ.bandGraph (c * (N + 1)) ≤
        span K (diagramSkein Γ.middleOrientation K A Γ.bandGraph '' S₀ N) := by
      refine span_le.2 ?_
      rintro _ ⟨l, ⟨hs, hlen⟩, rfl⟩
      exact hval ▸ hspan N l (hdisc.symm ▸ hs) hlen
    have h := apply_mem_span_image_of_mem_span (Γ.regionSkein K A) (hle (hweight N L' fun e =>
      (hvar' e).trans_le (by simpa using hL (Fintype.equivFin Γ.Edge e))))
    rw [hL'] at h
    refine span_mono ?_ h
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    have hs := (hstate N l hl).1
    refine ⟨Γ.regionLink (link l), mem_image_of_mem _ hl, ?_⟩
    rw [BandModel.diagramSkein_eq Γ.middleOrientation K A hG hs (hG.isAdmissible_rankLayout hs)
      (hlink l hs).1, regionSkein_mk]

end Canon.Skein.GraphModel
