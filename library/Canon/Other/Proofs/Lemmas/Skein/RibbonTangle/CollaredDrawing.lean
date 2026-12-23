import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Drawing

/-!
# Drawings inside an embedded cube

A closed graph collared along an embedded cube is isotopic to one that shows, inside the cube, a
drawing of a sliced diagram with nothing on the top and is unchanged outside.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {δ : ℝ}

/-- A collared graph is isotopic to one that consists of the old graph off the closed cube and
the image of a boxed tangle that crosses the faces transversally and is a drawing of a sliced
diagram with nothing on the top. -/
theorem IsCollared.exists_drawing (hT : IsCollared φ T δ) (hφ : IsPositiveEmbedding o φ) :
    ∃ (G : Tangle κ Coupon) (δ' : ℝ) (s : List (TangleEnd κ)) (d : SlicedTangle κ Coupon s [])
      (T' : ClosedEmbeddedRibbonGraph κ Coupon I M),
      T.IsIsotopic T' ∧ IsBoxed G δ' ∧ IsDrawing (RibbonPicture.ofGraph G) d ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G (-1)) s ∧
        (∀ x ∈ (RibbonPicture.ofGraph G).ribbons,
          |x.framed.proj 1| = 1 → coord 1 x.direction ≠ 0) ∧
        Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points
          (φ '' closedBox) ∧
        RibbonPicture.ofGraph T'.1 =
          ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
            ((RibbonPicture.ofGraph G).map φ) := by
  obtain ⟨G₀, δ₀, hbox, hcut⟩ := hT.exists_isCutOut hφ
  obtain ⟨G, δ', s, d, hrel, hG, hd, hs⟩ :=
    hbox.exists_drawing_of_top_empty (hcut.levelSet_one_eq_empty hT hbox)
  obtain ⟨T', hT', -, heq⟩ := hcut.exists_glued hrel
  exact ⟨G, δ', s, d, T', hT', hG, hd, hs, fun x hx => hG.transversal hx,
    hT.disjoint_points hcut, heq.trans (hcut.union_eq_closed hφ hT hbox hG hrel)⟩

end Canon.Skein.RibbonTangle
