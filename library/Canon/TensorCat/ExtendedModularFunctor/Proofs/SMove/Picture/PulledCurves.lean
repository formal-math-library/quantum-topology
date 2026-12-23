/-
The picture of the S-move pulled back to the slab, as six curves and four squares.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Coupons
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Slabs

/-!
# The curves of the pulled picture

Read by a diffeomorphism of space after `slabCoord`, the picture consists of the six curves of
`slabLeg` and `slabColeg` moved by it, framed by their moved framings, and the four moved squares
of its coupons.

## Main results

* `BordismPresentation.ModularFunctor.curveFigureOn_map_comp`: a curve through a chart, moved.
* `BordismPresentation.ModularFunctor.pulledPicture_eq_curves`: the pulled picture.
-/

open scoped Manifold ContDiff
open Set CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C]

/-- A map of space after a chart moves a curve framed in the chart to the moved curve framed by
the moved framing. -/
theorem curveFigureOn_map_comp {Φ c : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {s : Set ℝ}
    (hc : ∀ t ∈ s, DifferentiableAt ℝ c (γ t)) (v : ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn s γ (fun _ => v) σ X).map (Φ ∘ c) =
      curveFigureOn s (Φ ∘ c ∘ γ) (fun t => fderiv ℝ Φ (c (γ t)) (fderiv ℝ c (γ t) v)) σ X := by
  rw [curveFigureOn_map_of_differentiableAt (fun t ht => (hΦ _).comp (γ t) (hc t ht))
    fun t _ => hγ t]
  refine Prod.ext (Set.ext fun z => exists_congr fun t => and_congr_right fun ht => ?_) rfl
  beta_reduce
  rw [fderiv_comp (γ t) (hΦ _) (hc t ht)]
  rfl

variable [MonoidalCategory C] [RightRigidCategory C] {V X X' Y Y' : C}

/-- **The picture in the slab, moved.** -/
theorem pulledPicture_eq_curves
    (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞)
    (hleg : ∀ k : Fin 3, ∀ t ∈ Icc (7 / 12 : ℝ) (25 / 12),
      DifferentiableAt ℝ (slabCoord ∘ hopfChart holeMotion) (legPath k t))
    (hcoleg : ∀ k : Fin 3, ∀ t ∈ Icc (-(13 / 12) : ℝ) (1 / 3),
      DifferentiableAt ℝ (slabCoord ∘ hopfCochart turnedMotion) (colegPath k t))
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (wordRow [V, X, X']))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of (X', true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (X, false)))
    (φ : RibbonDiagramB.obj (wordRow [V, Y, Y']) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (g : RibbonDiagramB.obj (FreeMonoidalCategory.of (Y, false)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (Y', true))) :
    pulledPicture (Φ ∘ slabCoord) u f φ g =
      curveFigureOn (Icc (7 / 12) 2) (Φ ∘ slabLeg 0)
            (fun t => fderiv ℝ Φ (slabLeg 0 t) (slabLegFraming 0 t)) 1 V ⊔
          curveFigureOn (Icc (7 / 12) (25 / 12)) (Φ ∘ slabLeg 1)
            (fun t => fderiv ℝ Φ (slabLeg 1 t) (slabLegFraming 1 t)) 1 X ⊔
          curveFigureOn (Icc (7 / 12) (11 / 6)) (Φ ∘ slabLeg 2)
            (fun t => fderiv ℝ Φ (slabLeg 2 t) (slabLegFraming 2 t)) 1 X' ⊔
        (∅, {(unitSquare.domRestrict (Φ ∘ firstPlaque),
          Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫ u ≫
            (RibbonDiagramB.rowIso (wordRow [V, X, X'])).inv))}) ⊔
        (∅, {(unitSquare.domRestrict (Φ ∘ capPlaque),
          Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X', true))).hom ≫ f ≫
            (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X, false))).inv))}) ⊔
      (curveFigureOn (Ioc (-1) (1 / 3)) (Φ ∘ slabColeg 0)
            (fun t => fderiv ℝ Φ (slabColeg 0 t) (slabColegFraming 0 t)) 1 V ⊔
          curveFigureOn (Icc (-(13 / 12)) (1 / 3)) (Φ ∘ slabColeg 1)
            (fun t => fderiv ℝ Φ (slabColeg 1 t) (slabColegFraming 1 t)) 1 Y ⊔
          curveFigureOn (Icc (-(5 / 6)) (1 / 3)) (Φ ∘ slabColeg 2)
            (fun t => fderiv ℝ Φ (slabColeg 2 t) (slabColegFraming 2 t)) 1 Y' ⊔
        (∅, {(unitSquare.domRestrict (Φ ∘ lastPlaque),
          Arrow.mk ((RibbonDiagramB.rowIso (wordRow [V, Y, Y'])).hom ≫ φ ≫
            (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))}) ⊔
        (∅, {(unitSquare.domRestrict (Φ ∘ cupPlaque),
          Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y, false))).hom ≫ g ≫
            (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y', true))).inv))})) := by
  have hΦ : Differentiable ℝ Φ := Φ.contMDiff.contDiff.differentiable (by simp)
  have hl : ∀ (k : Fin 3) (s : Set ℝ), s ⊆ Icc (7 / 12 : ℝ) (25 / 12) → ∀ A : C,
      (curveFigureOn s (legPath k) (fun _ => (1, 0, 0)) 1 A).map
          ((Φ ∘ slabCoord) ∘ hopfChart holeMotion) =
        curveFigureOn s (Φ ∘ slabLeg k)
          (fun t => fderiv ℝ Φ (slabLeg k t) (slabLegFraming k t)) 1 A :=
    fun k s hs A => curveFigureOn_map_comp hΦ ((contDiff_legPath k).differentiable (by simp))
      (fun t ht => hleg k t (hs ht)) (1, 0, 0) 1 A
  have hc : ∀ (k : Fin 3) (s : Set ℝ), s ⊆ Icc (-(13 / 12) : ℝ) (1 / 3) → ∀ A : C,
      (curveFigureOn s (colegPath k) (fun _ => (1, 0, 0)) 1 A).map
          ((Φ ∘ slabCoord) ∘ hopfCochart turnedMotion) =
        curveFigureOn s (Φ ∘ slabColeg k)
          (fun t => fderiv ℝ Φ (slabColeg k t) (slabColegFraming k t)) 1 A :=
    fun k s hs A => curveFigureOn_map_comp hΦ ((contDiff_colegPath k).differentiable (by simp))
      (fun t ht => hcoleg k t (hs ht)) (1, 0, 0) 1 A
  simp only [pulledPicture, legFigures, colegFigures, Figure.map_sup]
  have h₀ := hl 0 (Icc (7 / 12) 2) (Icc_subset_Icc le_rfl (by norm_num))
  have h₁ := hl 1 (Icc (7 / 12) (25 / 12)) subset_rfl
  have h₂ := hl 2 (Icc (7 / 12) (11 / 6)) (Icc_subset_Icc le_rfl (by norm_num))
  have k₀ := hc 0 (Ioc (-1) (1 / 3))
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
  have k₁ := hc 1 (Icc (-(13 / 12)) (1 / 3)) subset_rfl
  have k₂ := hc 2 (Icc (-(5 / 6)) (1 / 3)) (Icc_subset_Icc (by norm_num) le_rfl)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h₀ h₁ h₂ k₀ k₁ k₂
  rw [h₀, h₁, h₂, k₀, k₁, k₂]
  simp only [Figure.map, image_empty, image_singleton]
  rfl

end BordismPresentation.ModularFunctor

end
