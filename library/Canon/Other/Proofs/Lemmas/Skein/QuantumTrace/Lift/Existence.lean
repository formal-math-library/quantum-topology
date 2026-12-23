import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeInjective
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ArcBands
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ZeroLevel
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Admissible
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.CutBands
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Preimage

/-!
# Inverse images for gluings compatible with triangulations

A gluing compatible with triangulations has bands along its cuts at whose zero lines the admissible
tangles are exactly those with inverse images. So every stated tangle is isotopic to one with an
inverse image.

## Main results

* `Canon.SurfaceGluing.IsCompatible.exists_bands`
* `Canon.SurfaceGluing.IsCompatible.exists_isIsotopic_isPreimage`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing.IsCompatible

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- Bands with the cuts as zero lines, at which admissibility means having an inverse image. -/
theorem exists_bands (h : G.IsCompatible T Tp π) :
    ∃ b : Fin G.numCuts → LevelBand S.punctured, Pairwise (Disjoint on fun c => (b c).range) ∧
      (∀ x, (∀ c, x ∉ (b c).strip 0 0) → x ∈ G.offCut) ∧
      ∀ α : Tangle S.punctured,
        IsAdmissible b (fun _ => 0) α.strands ↔ ∃ β, G.IsPreimage α β := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  refine ⟨b, hb, mem_offCut_of_cutBands hzero, fun α => ⟨fun hα => ?_, fun ⟨β, hβ⟩ => ?_⟩⟩
  · exact exists_isPreimage_of_isAdmissible hb (mem_offCut_of_cutBands hzero)
      (fun k x y hs hp hc => h.eq_of_sameBoundaryEdge hs hp hc) hα
  · exact isAdmissible_of_isPreimage hb (mem_offCut_of_cutBands hzero)
      (fun c => ⟨c, (hzero c).subset⟩)
      (fun k x c y hx hxc hy => h.exists_sameBoundaryEdge_over hx hxc hy) hβ

/-- Every stated tangle is isotopic to one with an inverse image. -/
theorem exists_isIsotopic_isPreimage (h : G.IsCompatible T Tp π)
    (α : StatedTangle S.punctured) :
    ∃ α' β, α.IsIsotopic α' ∧ G.IsPreimage α'.toTangle β := by
  obtain ⟨b, hb, -, hiff⟩ := h.exists_bands
  obtain ⟨α', hiso, hα'⟩ := exists_isIsotopic_isAdmissible_zero hb α
  obtain ⟨β, hβ⟩ := (hiff α'.toTangle).1 hα'
  exact ⟨α', β, hiso, hβ⟩

end Canon.SurfaceGluing.IsCompatible

end
