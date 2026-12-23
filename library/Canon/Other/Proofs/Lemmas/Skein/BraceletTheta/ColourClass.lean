import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.InjectiveNormal

/-!
# The colouring determines the isotopy class

Two diagrams with one colouring are isotopic: moved into normal position they have equal numbers
of points on the edges, so a motion carries one to the other. Hence distinct curves of a
lamination have distinct colourings.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.isIsotopic`
* `Canon.MarkedSurface.IntegerLamination.injective_of_hasNormalColour`
-/

noncomputable section

open Set

namespace Canon.MarkedSurface

open Skein TriangleGluing

variable {S : MarkedSurface} {B : ShiftBoxes S} {T : IdealTriangulation S}

/-- A crossingless diagram with normal slid shadow has a colouring, which adds up on each side to
the points of the shadow on its edge. -/
theorem ShiftBoxes.exists_hasNormalColour_edgePoints {D : CurveDiagram S} (hD : D.IsCrossingless)
    (hN : T.faceGluing.IsNormalShadow (fun _ => triangleTriangulation) (B.slidImage D)) :
    ∃ c, B.HasNormalColour T D c ∧
      ∀ l, (ShiftBoxes.edgePoints T (B.slidImage D) (T.gluing.side l.1 l.2) : ℤ) =
        TriangleGluing.sideTotal c l := by
  obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
  obtain ⟨α, β, hi, hp, hn, himg⟩ := hN _
    (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
    (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
  obtain ⟨c, hc⟩ :=
    hn.exists_isNormalWithColour T.isIdealTriangle_faceGluing T.isCompatible_faceGluing
  refine ⟨c, ⟨hD, _, hK.isShiftHeight, α, hi, hp, hc⟩, fun l => ?_⟩
  rw [← hc.crossingCount_side, IdealTriangulation.crossingCount, ShiftBoxes.edgePoints, ← himg,
    image_image]

namespace ShiftBoxes.HasNormalColour

variable {D D' : CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- **Diagrams with one colouring are isotopic.** -/
theorem isIsotopic (hS : S.BoundaryMarked) (h : B.HasNormalColour T D c)
    (h' : B.HasNormalColour T D' c) : D.IsIsotopic D' := by
  -- each is isotopic to one in normal position, with the same colouring
  have key : ∀ {E : CurveDiagram S}, B.HasNormalColour T E c → ∃ E₁ : CurveDiagram S,
      E.IsIsotopic E₁ ∧ E₁.IsCrossingless ∧
      T.faceGluing.IsNormalShadow (fun _ => triangleTriangulation) (B.slidImage E₁) ∧
      ∀ e, (ShiftBoxes.edgePoints T (B.slidImage E₁) e : ℤ) =
        T.gluing.edgeSum (fun a => (c a : ℤ)) e := fun {E} hE => by
    obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := B.exists_isNormalShadow_slideMotion
      T.isIdealTriangle_faceGluing T.isCompatible_faceGluing (hE.isIrreducible hS)
    obtain ⟨E₁, hE₁, hiso, himg, -⟩ := B.exists_diagram_of_slide_motion Φ hΦ hE.1 h0 hland
    obtain ⟨c₁, hc₁, hp⟩ := exists_hasNormalColour_edgePoints hE₁ (himg ▸ hN)
    refine ⟨E₁, hiso, hE₁, himg ▸ hN, fun e => ?_⟩
    obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
    rw [hp l, edgeSum_side hE.isCornerData l, hE.eq_of_isIsotopic hc₁ hiso]
    simp [TriangleGluing.sideTotal]
  obtain ⟨E, hDE, hE, hN, hp⟩ := key h
  obtain ⟨E', hDE', hE', hN', hp'⟩ := key h'
  obtain ⟨Φ, ⟨hΦ, h0, hland⟩, h1⟩ := B.exists_slideMotion_of_isNormalShadow
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hE hE' hN hN'
    (funext fun e => by exact_mod_cast (hp e).trans (hp' e).symm)
  exact .trans _ _ _ hDE (.trans _ _ _ (B.isIsotopic_of_slide_motion Φ hΦ hE h0 hland h1)
    (.symm _ _ hDE'))

end ShiftBoxes.HasNormalColour

/-- Distinct curves of a lamination have distinct colourings. -/
theorem IntegerLamination.injective_of_hasNormalColour (μ : IntegerLamination S)
    (hS : S.BoundaryMarked) {cs : Fin μ.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, B.HasNormalColour T (μ.single i) (cs i)) : Function.Injective cs :=
  fun i j e => by_contra fun hij =>
    μ.not_isotopic i j hij ((hcs i).isIsotopic hS (e ▸ hcs j))

end Canon.MarkedSurface

end
