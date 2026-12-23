/-
Lines read downwards and columns of reversed arcs, for the exchange of handles.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod

/-!
# Lines read downwards

In a reversed handle space the coordinates about the lines are read from the top down, and the
column of the arc has its height reflected.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.regular_discCoord_down`.
* `BordismPresentation.ModularFunctor.map_arcCocolumn`: images of columns with reflected height.
* `BordismPresentation.ModularFunctor.isGluing_reverse_reverse_left`,
  `isGluing_reverse_reverse_right`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The reflection of the parameter of a line. -/
def lineFlip : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun p := (p.1, 1 - p.2)
  invFun p := (p.1, 1 - p.2)
  left_inv p := Prod.ext rfl (sub_sub_cancel 1 p.2)
  right_inv p := Prod.ext rfl (sub_sub_cancel 1 p.2)
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {q : X.surface.carrier × ℝ → B.carrier}
  {r : ℝ}

/-- The lines of a handle space are regular read from the top down. -/
theorem IsHandleMap.regular_discCoord_down (hq : IsHandleMap G X Y B q r) (i : S.index)
    {p : ℂ × ℝ} (hp : p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (discCoord X i fun x => q (x.1, 1 - x.2)) p :=
  IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier
    (g := fun p : ℂ × ℝ => q (X.disc i p.1, p.2)) (lineFlip.isLocalDiffeomorph p)
    (hq.regular_disc i (p := (p.1, 1 - p.2))
      ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V V' : C}
  {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] [TopologicalSpace W']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] [IsManifold (𝓡∂ (2 + 1)) ∞ W']

/-- **A map which commutes with the coordinates about two arcs carries the column with reflected
height of one onto that of the other.** -/
theorem map_arcCocolumn (X : SmoothModel S) {j : W → W'} {S' : ParametrizedSurface}
    {X' : SmoothModel S'} {c d : S'.index} {q : X.surface.carrier × ℝ → W}
    {q' : X'.surface.carrier × ℝ → W'}
    (E : RibbonDiagramB C (.of (V', false)) (.of (V, true)))
    (hreg : ∀ p ∈ arcNhd, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (arcMap X a b q) p)
    (hj : ∀ p ∈ arcNhd, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (arcMap X a b q p))
    (he : ∀ p ∈ arcNhd, j (arcMap X a b q p) = arcMap X' c d q' p) :
    BordismFigure.map j
        (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight)
          (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X' c d q' (1 / 4) ∘ CGP.UnitBall.flipHeight)
        (columnFigure E) := by
  rw [map_figureImage _ _ (columnFigure E)
    (fun z hz => (mdifferentiableAt_arcChart X hreg
      (flipHeight_mem_column (columnSlab_subset_column hz.2))).comp z.1
        (hasFDerivAt_flipHeight z.1).differentiableAt.mdifferentiableAt)
    fun z hz => hj _ (arcPlace_mem_arcNhd (flipHeight_mem_column (columnSlab_subset_column hz.2)))]
  have hev : ∀ p ∈ column, j ∘ arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight =ᶠ[𝓝 p]
      arcChart X' c d q' (1 / 4) ∘ CGP.UnitBall.flipHeight := fun p hp => by
    filter_upwards [((contDiff_arcPlace (1 / 4)).continuous.comp
      CGP.UnitBall.contDiff_flipHeight.continuous).continuousAt
        (isOpen_arcNhd.mem_nhds (arcPlace_mem_arcNhd (flipHeight_mem_column hp)))] with x hx
    exact he _ hx
  refine Prod.ext (image_congr fun z hz => ?_) ?_
  · have e := hev z.1 (columnSlab_subset_column hz.2)
    refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;> rw [e.mfderiv_eq] <;> rfl
  · refine Set.ext fun w => exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
    rw [show (j ∘ arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight) ∘ w₀.1 =
        (arcChart X' c d q' (1 / 4) ∘ CGP.UnitBall.flipHeight) ∘ w₀.1 from
      funext fun s => (hev _ (mem_column_of_mem_cocoupon hw₀ s)).self_of_nhds]

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {Z : BordismB M P} {j₁ : W₁.carrier → Z.carrier} {j₂ : W₂.carrier → Z.carrier}

/-- A gluing is one of the first piece reversed twice. -/
theorem isGluing_reverse_reverse_left (hg : BordismB.IsGluing W₁ W₂ Z j₁ j₂) :
    BordismB.IsGluing (BordismB.reverse (BordismB.reverse W₁)) W₂ Z j₁ j₂ := by
  obtain ⟨h1, h2, h3, h4, h⟩ := hg
  refine ⟨h1, h2, h3, fun w hw => ⟨(h4 w hw).1, ?_⟩, h⟩
  exact Eq.mpr (congrArg (fun o => o.PreservesAt Z.orientation j₁ w)
    (Manifold.Orientation.neg_neg W₁.orientation)) (h4 w hw).2

/-- A gluing is one of the second piece reversed twice. -/
theorem isGluing_reverse_reverse_right (hg : BordismB.IsGluing W₁ W₂ Z j₁ j₂) :
    BordismB.IsGluing W₁ (BordismB.reverse (BordismB.reverse W₂)) Z j₁ j₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h⟩ := hg
  refine ⟨h1, h2, h3, h4, fun w hw => ⟨(h5 w hw).1, ?_⟩, h⟩
  exact Eq.mpr (congrArg (fun o => o.PreservesAt Z.orientation j₂ w)
    (Manifold.Orientation.neg_neg W₂.orientation)) (h5 w hw).2

end BordismPresentation.ModularFunctor

end
