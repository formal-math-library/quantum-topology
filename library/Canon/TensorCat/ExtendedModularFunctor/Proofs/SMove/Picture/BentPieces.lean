/-
The pieces of the cup and of the cap in their quarters.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ArcSheared
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentValue

/-!
# The pieces of the cup and of the cap

An arc of a slab that is bent gives a diagram between two points and the empty row with the value
of a cup, resp. of a cap, and the coupon.  For a sheared arc piece this is the piece that the slab
of the cup, resp. of the cap, takes in the quarter between its upright ribbons.

## Main results

* `BordismPresentation.ModularFunctor.IsBentArc.exists_cup`, `IsBentArc.exists_cap`.
* `BordismPresentation.ModularFunctor.IsArcPiece.exists_cupPiece`, `IsArcPiece.exists_capPiece`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter TensorCat
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

variable {l₀ l₁ m : ℝ} {a b : Fin 2 → ℝ} {γ μ : Fin 2 → ℝ → ℝ × ℝ × ℝ} {Q : ℝ × ℝ → ℝ × ℝ × ℝ}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The comparison with the empty row. -/
theorem rowComparison_empty :
    (rowComparison (Boundary.empty : Boundary C) .unit map_ptObj_empty).hom =
    eqToHom Boundary.evalObj_empty :=
  Category.comp_id _

include hθ in
/-- **The piece of the cup.** -/
theorem IsBentArc.exists_cup (hb : IsBentArc true a b γ Q m)
    (h : IsSlabArc true 0 l₀ l₁ a b γ μ Q) {Y Y' : C} (g : Yᘁ ⟶ Y') :
    ∃ (M : Boundary C) (hM : M.IsCentred)
      (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
        ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true))))
      (K : Diagram Boundary.empty M),
      M.pts = (range fun i => ((1 / 2, ![(γ 0 (b 0)).2.1, (γ 1 (b 1)).2.1] i),
        ((1 : ℝ), (0 : ℝ)), ![Y, Y'] i, true)) ∧
      K.presentedVal hθ Boundary.isCentred_empty hM =
        (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ (η_ Y Yᘁ ≫ Y ◁ g) ≫
          (rowComparison M _ eM).inv ∧
      K.figure.map (heightMap fun T => l₀ + (l₁ - l₀) * T) =
        curveFigureOn (Icc (a 0) (b 0)) (γ 0) (μ 0) 1 Y ⊔
          curveFigureOn (Icc (a 1) (b 1)) (γ 1) (μ 1) 1 Y' ⊔
            (∅, {(unitSquare.domRestrict Q, Arrow.mk g)}) := by
  obtain ⟨σ, ν, κ, hd, hσ, hν, hκ, hc, hq⟩ := h.exists_isArcData (C := C)
  have hlt := hb.end_lt h rfl hd hσ hν hκ ![Y, Y'] g
  have hy : (fun i => (γ i (arcParam (a i) (b i) true)).2.1) =
      ![(γ 0 (b 0)).2.1, (γ 1 (b 1)).2.1] := funext fun i => by fin_cases i <;> rfl
  have hp : (arcBoundary ![Y, Y'] _ hd.place hd.place_injective).pts =
      range fun i => ((1 / 2, ![(γ 0 (b 0)).2.1, (γ 1 (b 1)).2.1] i),
        ((1 : ℝ), (0 : ℝ)), ![Y, Y'] i, true) := by rw [← hy]; rfl
  have e : (arcBoundary ![Y, Y'] _ hd.place hd.place_injective).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true))) := by
    rw [map_ptObj_of_range (Fin.strictMono_iff_lt_succ.2 (by simpa using hlt)) rfl]
    rfl
  refine ⟨_, isCentred_of_range rfl, e, arcDiagram hd ![Y, Y'] g, hp, ?_,
    map_figure_arcDiagram hd ![Y, Y'] g (hc _) hq⟩
  rw [rowComparison_empty]
  exact presentedVal_bentCup hθ (isCentred_of_range rfl)
    (hb.isBentCoupon h rfl hd hσ hν hκ ![Y, Y'] g) (Y := Y) (Y' := Y') rfl rfl g rfl e

include hθ in
/-- **The piece of the cap.** -/
theorem IsBentArc.exists_cap (hb : IsBentArc false a b γ Q m)
    (h : IsSlabArc false 1 l₀ l₁ a b γ μ Q) {X X' : C} (f : X' ⟶ Xᘁ) :
    ∃ (M : Boundary C) (hM : M.IsCentred)
      (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
        ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true))))
      (K : Diagram M Boundary.empty),
      M.pts = (range fun i => ((1 / 2, ![(γ 0 (a 0)).2.1, (γ 1 (a 1)).2.1] i),
        ((1 : ℝ), (0 : ℝ)), ![X, X'] i, true)) ∧
      K.presentedVal hθ hM Boundary.isCentred_empty =
        (rowComparison M _ eM).hom ≫ (X ◁ f ≫ rightEval θ X) ≫
          (rowComparison Boundary.empty .unit map_ptObj_empty).inv ∧
      K.figure.map (heightMap fun T => l₀ + (l₁ - l₀) * T) =
        curveFigureOn (Icc (a 0) (b 0)) (γ 0) (μ 0) 1 X ⊔
          curveFigureOn (Icc (a 1) (b 1)) (γ 1) (μ 1) 1 X' ⊔
            (∅, {(unitSquare.domRestrict Q, Arrow.mk f)}) := by
  obtain ⟨σ, ν, κ, hd, hσ, hν, hκ, hc, hq⟩ := h.exists_isArcData (C := C)
  have hlt := hb.end_lt h rfl hd hσ hν hκ ![X, X'] f
  have hy : (fun i => (γ i (arcParam (a i) (b i) false)).2.1) =
      ![(γ 0 (a 0)).2.1, (γ 1 (a 1)).2.1] := funext fun i => by fin_cases i <;> rfl
  have hp : (arcBoundary ![X, X'] _ hd.place hd.place_injective).pts =
      range fun i => ((1 / 2, ![(γ 0 (a 0)).2.1, (γ 1 (a 1)).2.1] i),
        ((1 : ℝ), (0 : ℝ)), ![X, X'] i, true) := by rw [← hy]; rfl
  have e : (arcBoundary ![X, X'] _ hd.place hd.place_injective).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true))) := by
    rw [map_ptObj_of_range (Fin.strictMono_iff_lt_succ.2 (by simpa using hlt)) rfl]
    rfl
  refine ⟨_, isCentred_of_range rfl, e, arcDiagram hd ![X, X'] f, hp, ?_,
    map_figure_arcDiagram hd ![X, X'] f (hc _) hq⟩
  rw [show (rowComparison (Boundary.empty : Boundary C) .unit map_ptObj_empty).inv =
    eqToHom Boundary.evalObj_empty.symm from Iso.inv_eq_inv (f := rowComparison _ _ _)
      (g := eqToIso Boundary.evalObj_empty) |>.2 rowComparison_empty]
  exact presentedVal_bentCap hθ (isCentred_of_range rfl)
    (hb.isBentCoupon h rfl hd hσ hν hκ ![X, X'] f) (X := X) (X' := X') rfl rfl f rfl e


omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- A sheared ribbon stretched to its quarter and put back is the sheared ribbon. -/
theorem curveFigureOn_map_stretched {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    {I : Set ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) (σ : ℝ) (X : C) :
    (curveFigureOn I (sideMap (-2) 4 ∘ Φ ∘ γ)
        (fun t => fderiv ℝ (sideMap (-2) 4 ∘ Φ) (γ t) (ν t)) σ X).map (sideMap (1 / 2) (1 / 4)) =
      curveFigureOn I (Φ ∘ γ) (fun t => fderiv ℝ Φ (γ t) (ν t)) σ X := by
  have hS := differentiable_sideMap
  rw [curveFigureOn_map_of_differentiableAt (fun t _ => hS _ _ _) (fun t ht =>
    (hS _ _ _).comp t ((hΦ _).comp t (hγ t ht)))]
  congr 1
  · funext t
    simp [sideMap]
    ring_nf
  · funext t
    simp only [Function.comp_apply, fderiv_sideMap, fderiv_comp (γ t) (hS _ _ _) (hΦ _),
      ContinuousLinearMap.comp_apply]
    exact Prod.ext rfl (Prod.ext (by ring) rfl)

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- The figure of a stretched piece, put back into its quarter. -/
theorem figure_map_stretched {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    {γ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ i, ∀ t ∈ Icc (a i) (b i), DifferentiableAt ℝ (γ i) t)
    (Z Z' : C) (A : Arrow C) :
    (curveFigureOn (Icc (a 0) (b 0)) (sideMap (-2) 4 ∘ Φ ∘ γ 0)
        (fun t => fderiv ℝ (sideMap (-2) 4 ∘ Φ) (γ 0 t) (ν 0 t)) 1 Z ⊔
      curveFigureOn (Icc (a 1) (b 1)) (sideMap (-2) 4 ∘ Φ ∘ γ 1)
        (fun t => fderiv ℝ (sideMap (-2) 4 ∘ Φ) (γ 1 t) (ν 1 t)) 1 Z' ⊔
      (∅, {(unitSquare.domRestrict (sideMap (-2) 4 ∘ Q), A)})).map (sideMap (1 / 2) (1 / 4)) =
    curveFigureOn (Icc (a 0) (b 0)) (Φ ∘ γ 0) (fun t => fderiv ℝ Φ (γ 0 t) (ν 0 t)) 1 Z ⊔
      curveFigureOn (Icc (a 1) (b 1)) (Φ ∘ γ 1) (fun t => fderiv ℝ Φ (γ 1 t) (ν 1 t)) 1 Z' ⊔
      (∅, {(unitSquare.domRestrict Q, A)}) := by
  rw [Figure.map_sup, Figure.map_sup, curveFigureOn_map_stretched hΦ (hγ 0),
    curveFigureOn_map_stretched hΦ (hγ 1)]
  congr 1
  refine Prod.ext (image_empty _) ?_
  simp only [Figure.map, image_singleton]
  congr 2
  funext q
  simp [sideMap, Set.domRestrict]
  ring_nf

variable {Φ : Diffeomorph (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ))
    (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞} {δ : ℝ}
  {ν : Fin 2 → ℝ → ℝ × ℝ × ℝ}

include hθ in
/-- **The piece of the cup in the slab of the cup.** -/
theorem IsArcPiece.exists_cupPiece (h : IsArcPiece true a b γ ν Q m) (hΦ : IsLineShear Φ δ)
    (hS : IsSlabArc true 0 (lowCut true) (highCut true) a b (fun i => sideMap (-2) 4 ∘ Φ ∘ γ i)
      (fun i t => fderiv ℝ (sideMap (-2) 4 ∘ Φ) (γ i t) (ν i t)) (sideMap (-2) 4 ∘ Q))
    (hB : IsBentArc true a b (fun i => sideMap (-2) 4 ∘ Φ ∘ γ i) (sideMap (-2) 4 ∘ Q) m)
    {Y Y' : C} (g : Yᘁ ⟶ Y') :
    ∃ (M : Boundary C) (hM : M.IsCentred)
      (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
        ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true))))
      (K : Diagram Boundary.empty M),
      M.pts = (range fun i => ((1 / 2, ![-2 + 4 * (γ 0 (b 0)).2.1, -2 + 4 * (γ 1 (b 1)).2.1] i),
        ((1 : ℝ), (0 : ℝ)), ![Y, Y'] i, true)) ∧
      K.presentedVal hθ Boundary.isCentred_empty hM =
        (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ (η_ Y Yᘁ ≫ Y ◁ g) ≫
          (rowComparison M _ eM).inv ∧
      (K.figure.map (heightMap (cutHeight 1))).map (sideMap (1 / 2) (1 / 4)) =
        curveFigureOn (Icc (a 0) (b 0)) (Φ ∘ γ 0) (fun t => fderiv ℝ Φ (γ 0 t) (ν 0 t)) 1 Y ⊔
          curveFigureOn (Icc (a 1) (b 1)) (Φ ∘ γ 1) (fun t => fderiv ℝ Φ (γ 1 t) (ν 1 t)) 1 Y' ⊔
            (∅, {(unitSquare.domRestrict Q, Arrow.mk g)}) := by
  obtain ⟨M, hM, eM, K, hp, hK, hfig⟩ := hB.exists_cup hθ hS g
  have hfree : ∀ i, Φ (γ i (b i)) = γ i (b i) := fun i => hΦ.level _ (by
    have := h.face i
    simp only [arcParam, if_true] at this
    rw [this]
    simp [cutLevels, highCut])
  refine ⟨M, hM, eM, K, ?_, hK, ?_⟩
  · rw [hp]
    simp only [Function.comp_apply, hfree]
    rfl
  · have hc : (fun T => lowCut true + (highCut true - lowCut true) * T) = cutHeight 1 :=
      funext fun T => by
        simp [cutHeight, lowCut, highCut]
        norm_num
    rw [hc] at hfig
    rw [hfig]
    exact figure_map_stretched (Φ.contMDiff.contDiff.differentiable (by simp)) (fun i t ht => by
      obtain ⟨U, hU, hUs, hg, -⟩ := h.smooth_ribbon i
      exact (hg.contDiffAt (hU.mem_nhds (hUs ht))).differentiableAt (by simp)) _ _ _

include hθ in
/-- **The piece of the cap in the slab of the cap.** -/
theorem IsArcPiece.exists_capPiece (h : IsArcPiece false a b γ ν Q m) (hΦ : IsLineShear Φ δ)
    (hS : IsSlabArc false 1 (lowCut false) (highCut false) a b
      (fun i => sideMap (-2) 4 ∘ Φ ∘ γ i)
      (fun i t => fderiv ℝ (sideMap (-2) 4 ∘ Φ) (γ i t) (ν i t)) (sideMap (-2) 4 ∘ Q))
    (hB : IsBentArc false a b (fun i => sideMap (-2) 4 ∘ Φ ∘ γ i) (sideMap (-2) 4 ∘ Q) m)
    {X X' : C} (f : X' ⟶ Xᘁ) :
    ∃ (M : Boundary C) (hM : M.IsCentred)
      (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
        ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true))))
      (K : Diagram M Boundary.empty),
      M.pts = (range fun i => ((1 / 2, ![-2 + 4 * (γ 0 (a 0)).2.1, -2 + 4 * (γ 1 (a 1)).2.1] i),
        ((1 : ℝ), (0 : ℝ)), ![X, X'] i, true)) ∧
      K.presentedVal hθ hM Boundary.isCentred_empty =
        (rowComparison M _ eM).hom ≫ (X ◁ f ≫ rightEval θ X) ≫
          (rowComparison Boundary.empty .unit map_ptObj_empty).inv ∧
      (K.figure.map (heightMap (cutHeight 3))).map (sideMap (1 / 2) (1 / 4)) =
        curveFigureOn (Icc (a 0) (b 0)) (Φ ∘ γ 0) (fun t => fderiv ℝ Φ (γ 0 t) (ν 0 t)) 1 X ⊔
          curveFigureOn (Icc (a 1) (b 1)) (Φ ∘ γ 1) (fun t => fderiv ℝ Φ (γ 1 t) (ν 1 t)) 1 X' ⊔
            (∅, {(unitSquare.domRestrict Q, Arrow.mk f)}) := by
  obtain ⟨M, hM, eM, K, hp, hK, hfig⟩ := hB.exists_cap hθ hS f
  have hfree : ∀ i, Φ (γ i (a i)) = γ i (a i) := fun i => hΦ.level _ (by
    have := h.face i
    simp only [arcParam, Bool.false_eq_true, if_false] at this
    rw [this]
    simp [cutLevels, lowCut])
  refine ⟨M, hM, eM, K, ?_, hK, ?_⟩
  · rw [hp]
    simp only [Function.comp_apply, hfree]
    rfl
  · have hc : (fun T => lowCut false + (highCut false - lowCut false) * T) = cutHeight 3 :=
      funext fun T => by
        simp [cutHeight, lowCut, highCut]
        norm_num
    rw [hc] at hfig
    rw [hfig]
    exact figure_map_stretched (Φ.contMDiff.contDiff.differentiable (by simp)) (fun i t ht => by
      obtain ⟨U, hU, hUs, hg, -⟩ := h.smooth_ribbon i
      exact (hg.contDiffAt (hU.mem_nhds (hUs ht))).differentiableAt (by simp)) _ _ _

end BordismPresentation.ModularFunctor

end
