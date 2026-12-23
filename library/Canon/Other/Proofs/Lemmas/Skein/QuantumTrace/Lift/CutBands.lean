import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeBands
import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Bands

/-!
# Side bands as level bands

A band along a side of a triangulation is a level band of the punctured surface with the edge as
zero line, and bands with the cuts as zero lines leave only points off the cuts outside these lines.

## Main declarations

* `Canon.IdealTriangulation.SideBand.toLevelBand`
* `Canon.SurfaceGluing.mem_offCut_of_cutBands`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A band along a side, read with the height above the edge as level. -/
def IdealTriangulation.SideBand.toLevelBand {p : Fin T.numFaces × Fin 3} (B : T.SideBand p) :
    LevelBand S.punctured where
  toFun q := B.toPunctured (Prod.swap q)
  isOpenEmbedding := B.isOpenEmbedding_toPunctured.comp
    (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding
  contMDiff := B.contMDiff_toPunctured.comp
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contMDiff
  bijective_mfderiv q := by
    rw [show (fun q : ℝ × ℝ => B.toPunctured (Prod.swap q)) =
      B.toPunctured ∘ ⇑(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) from rfl,
      mfderiv_comp q ((B.contMDiff_toPunctured _).mdifferentiableAt (by simp))
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).fderiv]
    exact (B.bijective_mfderiv_toPunctured _).comp
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).bijective
  isClosed_strip a c := by
    convert B.isClosed_image (A := univ ×ˢ Icc a c) (isClosed_univ.prod isClosed_Icc)
      (fun z hz => hz.2) using 1
    ext x
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact ⟨q.swap, ⟨trivial, hq⟩, rfl⟩
    · rintro ⟨z, ⟨-, hz⟩, hzx⟩
      exact ⟨z.swap, ⟨hz, trivial⟩, Subtype.ext hzx⟩

/-- The zero line of the level band along a side is the edge of the side. -/
lemma IdealTriangulation.SideBand.strip_zero {p : Fin T.numFaces × Fin 3} (B : T.SideBand p) :
    B.toLevelBand.strip 0 0 =
      (Subtype.val : S.punctured → S.carrier) ⁻¹' (T.edge (T.side p.1 p.2)).inner := by
  ext x
  constructor
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact (B.mem_inner_iff q.swap).2 (le_antisymm hq.2 hq.1)
  · intro hx
    rw [mem_preimage, ← B.range_line] at hx
    obtain ⟨s, hs⟩ := hx
    exact ⟨(0, s), ⟨⟨le_rfl, le_rfl⟩, trivial⟩, Subtype.ext hs⟩

/-- Bands with the cuts as zero lines leave only points off the cuts outside these lines. -/
lemma SurfaceGluing.mem_offCut_of_cutBands {G : SurfaceGluing S}
    {b : Fin G.numCuts → LevelBand S.punctured}
    (hzero : ∀ c, (b c).strip 0 0 = (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner)
    (x : S.punctured) (hx : ∀ c, x ∉ (b c).strip 0 0) : x ∈ G.offCut := fun c hc => by
  apply hx c
  rw [hzero c]
  exact hc

end Canon

end
