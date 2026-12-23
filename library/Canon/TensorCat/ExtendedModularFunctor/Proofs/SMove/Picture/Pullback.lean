/-
The picture of the S-move read in coordinates of a slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Figure

/-!
# The picture read in a slab

Coordinates on the sphere which a chart inverts near the legs and on the coupons pull the picture
back to a figure of the slab whose image under the chart is the picture again.

## Main definitions

* `BordismPresentation.ModularFunctor.legSupport`: the points of the five ribbons.
* `BordismPresentation.ModularFunctor.pulledPicture`: the figure in the slab.

## Main results

* `BordismPresentation.ModularFunctor.image_pulledPicture_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory MonoidalCategory RibbonGraphB
open DGGPR.Spanning (column)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The points of the five ribbons of the picture. -/
def legSupport : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  hopfLeg 0 '' Icc (7 / 12) 2 ∪ hopfLeg 1 '' Icc (7 / 12) (25 / 12) ∪
      hopfLeg 2 '' Icc (7 / 12) (11 / 6) ∪
    (hopfColeg 0 '' Ioc (-1) (1 / 3) ∪ hopfColeg 1 '' Icc (-(13 / 12)) (1 / 3) ∪
      hopfColeg 2 '' Icc (-(5 / 6)) (1 / 3))

/-- The points of the four coupons of the picture. -/
def couponSupport : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  hopfChart holeMotion '' (heightMap cubeHeight ∘ RibbonDiagramB.square '' unitSquare) ∪
      hopfColumn '' (squeeze false ∘ RibbonDiagramB.square '' unitSquare) ∪
    (hopfCochart turnedMotion '' (RibbonDiagramB.square '' unitSquare) ∪
      hopfCocolumn '' (squeeze true ∘ RibbonDiagramB.square '' unitSquare))

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {V X X' Y Y' : C}

/-- The picture with the coupons `u`, `f`, `φ`, `g` read by `σ`. -/
def pulledPicture (σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × ℝ × ℝ)
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (wordRow [V, X, X']))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of (X', true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (X, false)))
    (φ : RibbonDiagramB.obj (wordRow [V, Y, Y']) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (g : RibbonDiagramB.obj (FreeMonoidalCategory.of (Y, false)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (Y', true))) : Figure C :=
  Figure.map (σ ∘ hopfChart holeMotion) (legFigures V X X' ⊔
      (∅, {(unitSquare.domRestrict (heightMap cubeHeight ∘ RibbonDiagramB.square),
        Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫ u ≫
          (RibbonDiagramB.rowIso (wordRow [V, X, X'])).inv))})) ⊔
    Figure.map (σ ∘ hopfColumn)
      (∅, {(unitSquare.domRestrict (squeeze false ∘ RibbonDiagramB.square),
        Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X', true))).hom ≫ f ≫
          (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X, false))).inv))}) ⊔
  (Figure.map (σ ∘ hopfCochart turnedMotion) (colegFigures V Y Y' ⊔
      (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso (wordRow [V, Y, Y'])).hom ≫ φ ≫
          (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))})) ⊔
    Figure.map (σ ∘ hopfCocolumn)
      (∅, {(unitSquare.domRestrict (squeeze true ∘ RibbonDiagramB.square),
        Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y, false))).hom ≫ g ≫
          (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y', true))).inv))}))

/-- **The chart shows the pulled picture as the picture.** -/
theorem image_pulledPicture_eq {χ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × ℝ × ℝ}
    (hchart : ∀ k : Fin 3, ∀ t ∈ Icc (7 / 12 : ℝ) (25 / 12),
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (hopfChart holeMotion) (legPath k t))
    (hcochart : ∀ k : Fin 3, ∀ t ∈ Icc (-(13 / 12) : ℝ) (1 / 3),
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (hopfCochart turnedMotion) (colegPath k t))
    (hσ : ∀ x ∈ legSupport, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) σ x)
    (hχ : ∀ x ∈ legSupport, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) χ (σ x))
    (hinv : ∀ x ∈ legSupport, ∀ᶠ y in 𝓝 x, χ (σ y) = y)
    (hinv' : ∀ x ∈ couponSupport, χ (σ x) = x)
    {B B' : Boundary C} {Da : Diagram (Boundary.empty : Boundary C) B}
    {Db : Diagram B' (Boundary.empty : Boundary C)}
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (wordRow [V, X, X']))
    (hDa : Da.figure = (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit _ u)
      (RibbonDiagramB.id (wordRow [V, X, X']))).figure)
    (φ : RibbonDiagramB.obj (wordRow [V, Y, Y']) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (hDb : Db.figure =
      (RibbonDiagramB.coupon (wordRow [V, Y, Y']) FreeMonoidalCategory.unit φ).figure)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of (X', true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (X, false)))
    (g : RibbonDiagramB.obj (FreeMonoidalCategory.of (Y, false)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (Y', true))) :
    Figure.image (𝓡 3) χ (pulledPicture σ u f φ g) =
      hopfFigure holeMotion turnedMotion Da Db V
        ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (X', true))
          (FreeMonoidalCategory.of (X, false)) f).comp
            (RibbonDiagramB.id (FreeMonoidalCategory.of (X, false))))
        ((RibbonDiagramB.id (FreeMonoidalCategory.of (Y, false))).comp
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (Y, false))
            (FreeMonoidalCategory.of (Y', true)) g)) := by
  have hleg : ∀ z ∈ (legFigures V X X').1, ∃ k : Fin 3, ∃ t ∈ Icc (7 / 12 : ℝ) (25 / 12),
      z.1 = legPath k t ∧ hopfChart holeMotion z.1 ∈ legSupport := by
    rintro z ((⟨t, ht, _, -, _, -, _, rfl⟩ | ⟨t, ht, _, -, _, -, _, rfl⟩) |
      ⟨t, ht, _, -, _, -, _, rfl⟩)
    · exact ⟨0, t, ⟨ht.1, by linarith [ht.2]⟩, rfl, Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))⟩
    · exact ⟨1, t, ht, rfl, Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))⟩
    · exact ⟨2, t, ⟨ht.1, by linarith [ht.2]⟩, rfl, Or.inl (Or.inr ⟨t, ht, rfl⟩)⟩
  have hcoleg : ∀ z ∈ (colegFigures V Y Y').1, ∃ k : Fin 3,
      ∃ t ∈ Icc (-(13 / 12) : ℝ) (1 / 3), z.1 = colegPath k t ∧
        hopfCochart turnedMotion z.1 ∈ legSupport := by
    rintro z ((⟨t, ht, _, -, _, -, _, rfl⟩ | ⟨t, ht, _, -, _, -, _, rfl⟩) |
      ⟨t, ht, _, -, _, -, _, rfl⟩)
    · exact ⟨0, t, ⟨by linarith [ht.1], ht.2⟩, rfl, Or.inr (Or.inl (Or.inl ⟨t, ht, rfl⟩))⟩
    · exact ⟨1, t, ht, rfl, Or.inr (Or.inl (Or.inr ⟨t, ht, rfl⟩))⟩
    · exact ⟨2, t, ⟨by linarith [ht.1], ht.2⟩, rfl, Or.inr (Or.inr ⟨t, ht, rfl⟩)⟩
  rw [hopfFigure_eq_legs isSupportedFamily_holeMotion isSupportedFamily_turnedMotion u hDa φ hDb f
    g, pulledPicture, Figure.image_sup, Figure.image_sup, Figure.image_sup]
  congr 2
  · refine image_map_comp_eq _ (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
      (fun z hz => ?_) ?_
    iterate 4
      rcases hz with hz | hz
      swap
      · exact absurd hz (notMem_empty z)
      obtain ⟨k, t, ht, he, hmem⟩ := hleg z hz
      first
        | exact he ▸ hchart k t ht
        | exact hσ _ hmem
        | exact hχ _ hmem
        | exact hinv _ hmem
    rintro w (hw | hw) q
    · rcases hw with (hw | hw) | hw <;> exact absurd hw (notMem_empty w)
    · rw [mem_singleton_iff.1 hw]
      exact hinv' _ (Or.inl (Or.inl ⟨_, ⟨q.1, q.2, rfl⟩, rfl⟩))
  · refine image_map_comp_eq _ (fun z hz => absurd hz (notMem_empty z))
      (fun z hz => absurd hz (notMem_empty z)) (fun z hz => absurd hz (notMem_empty z))
      (fun z hz => absurd hz (notMem_empty z)) fun w hw q => ?_
    rw [mem_singleton_iff.1 hw]
    exact hinv' _ (Or.inl (Or.inr ⟨_, ⟨q.1, q.2, rfl⟩, rfl⟩))
  · refine image_map_comp_eq _ (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
      (fun z hz => ?_) ?_
    iterate 4
      rcases hz with hz | hz
      swap
      · exact absurd hz (notMem_empty z)
      obtain ⟨k, t, ht, he, hmem⟩ := hcoleg z hz
      first
        | exact he ▸ hcochart k t ht
        | exact hσ _ hmem
        | exact hχ _ hmem
        | exact hinv _ hmem
    rintro w (hw | hw) q
    · rcases hw with (hw | hw) | hw <;> exact absurd hw (notMem_empty w)
    · rw [mem_singleton_iff.1 hw]
      exact hinv' _ (Or.inr (Or.inl ⟨_, ⟨q.1, q.2, rfl⟩, rfl⟩))
  · refine image_map_comp_eq _ (fun z hz => absurd hz (notMem_empty z))
      (fun z hz => absurd hz (notMem_empty z)) (fun z hz => absurd hz (notMem_empty z))
      (fun z hz => absurd hz (notMem_empty z)) fun w hw q => ?_
    rw [mem_singleton_iff.1 hw]
    exact hinv' _ (Or.inr (Or.inr ⟨_, ⟨q.1, q.2, rfl⟩, rfl⟩))

end BordismPresentation.ModularFunctor

end
