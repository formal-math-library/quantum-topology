import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedRealisation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.VariationExistence

/-!
# Variations that show a composite with a straight middle row

A decorated cobordism that shows a diagram in a cube can be varied there so that it shows a
composite of two diagrams, straight and framed horizontally in a slab round the middle height, at
given places of the ends between the two.

## Main results

* `Canon.DecoratedCobordism.exists_isVariation_slab`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture ShowsInCube IsPositiveEmbedding closedBox columnBox)
open Skein.RibbonLevel (lineRibbons)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}
  {s l t : List (TangleEnd (UnrolledWeightModule r))} {δ : ℝ} {x : Fin s.length → ℝ}
  {x' : Fin t.length → ℝ} (M₀ : DecoratedCobordism S T) {φ : E3 → M₀.Carrier}
  (hφ : IsPositiveEmbedding M₀.bordism.orientation φ) (hδ : 0 < δ)
  {d₀ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
  {P₀ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  (h₀ : ShowsInCube φ M₀.graph d₀ δ x x' P₀)

include hφ hδ h₀

/-- **A variation that shows a composite with a straight middle row.** -/
theorem exists_isVariation_slab (hP : ∃ e ∈ s ++ t, Projective e.1)
    (d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s l)
    (d₂ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) l t)
    {y : Fin l.length → ℝ} (hy : StrictMono y) (hym : ∀ i, |y i| < 1)
    (deg : UnrolledWeightModule r → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hends : ∀ e ∈ s ++ t, ∀ g, UnrolledWeightModule.weightDegree g e.1 → g = deg e.1)
    (hdeg : ∀ c ∈ (d₁.comp d₂).slices, ∀ e ∈ c.gen.src ++ c.gen.tgt,
      UnrolledWeightModule.weightDegree (deg e.1) e.1)
    (hbal : ∀ c ∈ (d₁.comp d₂).slices,
      (c.gen.src.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
        (c.gen.tgt.map fun e => if e.2 then deg e.1 else -deg e.1).sum) :
    ∃ (M : DecoratedCobordism S T)
      (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier)
      (P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) (μ : ℝ),
      M₀.IsVariation M ψ (φ '' closedBox) ∧
      ShowsInCube (ψ.symm ∘ φ) M.graph (d₁.comp d₂) δ x x' P ∧ 0 < μ ∧ μ < 1 ∧
      P.restrict {z | z 1 ∈ Icc (-μ) μ} = (lineRibbons l y (Icc (-μ) μ), ∅) ∧
      (Disjoint (φ '' closedBox) (range M₀.bordism.outCollar) → M₀.HasAdaptedCollar →
        M.HasAdaptedCollar) ∧
      (Disjoint (φ '' closedBox) (range M₀.bordism.inCollar) → M₀.HasAdaptedInCollar →
        M.HasAdaptedInCollar) := by
  have hend : ∀ i k m, M₀.graph.endpoint (i, k) = Sum.inr m →
      M₀.graph.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' columnBox (-(1 + δ)) (1 + δ) :=
    fun i k m hk ⟨z, _, hz⟩ =>
      IsCubeFamily.notMem_boundary hφ z (hz ▸ M₀.free_mem_boundary hk)
  obtain ⟨W, hW, hW2, hW0, hWP⟩ :=
    h₀.below.exists_framing hφ h₀.restrict_eq (Skein.columnBox_subset le_rfl (by linarith)) hend
      (by linarith)
  obtain ⟨W', hW', hW2', hW0', hWP'⟩ :=
    h₀.above.exists_framing hφ h₀.restrict_eq (Skein.columnBox_subset (by linarith) le_rfl) hend
      (by linarith)
  obtain ⟨G₁, μ, hμ, hμ1, hG₁, -, hG₁e, hGW, hGW', hslab, A, hA, hcores, hcoupons⟩ :=
    Skein.exists_framed_realisation_comp d₁ d₂ hδ h₀.below.strictMono h₀.below.abs_lt hy hym
      h₀.above.strictMono h₀.above.abs_lt W hW hW2 hW0 W' hW' hW2' hW0'
  obtain ⟨G, hG, hoff, hfree⟩ :=
    h₀.exists_replace_of_tangle hφ hδ hend hWP hWP' hG₁ hG₁e hGW hGW'
  obtain ⟨M, ψ, hM, hshow, hout, hin⟩ :=
    M₀.exists_isVariation_of_showsInCube hφ hδ h₀ hP hG hoff
      (fun k b m hk => by
        obtain ⟨k', b', m', hk', he⟩ := hfree k b m hk
        exact (show (G.edge k ((b : ℕ) : ℝ)).proj = _ from he) ▸ M₀.free_mem_boundary hk')
      hA hcores hcoupons deg hends hdeg hbal
  exact ⟨M, ψ, _, μ, hM, hshow, hμ, hμ1, hslab, hout, hin⟩

end DecoratedCobordism

end Canon

end
