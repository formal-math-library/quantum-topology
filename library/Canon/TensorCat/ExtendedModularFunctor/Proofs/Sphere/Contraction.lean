/-
The vectors of the sphere without points.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Pairing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso

/-!
# The sphere without points

A vector of a ball on the sphere without points is that of an endomorphism of the unit as soon as
its pairing with the empty cap is the trace of the endomorphism.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.vector_drawnBall_eq_wordBall_nil`.
-/

open scoped ContDiff
open Set Function BordismB RibbonGraphB CategoryTheory MonoidalCategory
open DGGPR DGGPR.Spanning TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C}

/-- **The vectors of the sphere without points** are known by their pairings with the empty
cap. -/
theorem HasInvariantValue.vector_drawnBall_eq_wordBall_nil (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th)
    (Da : Diagram (Boundary.empty : Boundary C)
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
    (hA : (drawnBall M Da).IsAdmissible) (x : 𝟙_ C ⟶ 𝟙_ C)
    (hv : ∀ Db : Diagram
        (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
        (Boundary.empty : Boundary C),
      Db.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).figure →
      Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
          (T := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩)
            (drawnBall M Da) hA ≫
        Cob.homMk (S := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩)
          (T := 𝟙_ _) (drawnCap M Db) (isAdmissible_drawnCap M Db)) =
        D⁻¹ * I.modTrace ⟨𝟙_ C, allProjective h _⟩ x) :
    Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
        (T := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩) (drawnBall M Da)
          hA) =
      wordBall M hθ (allProjective h) [] x := by
  have := h.1.1
  have hc : (D⁻¹ : ℂ) ≠ 0 := inv_ne_zero_of_sq h hD
  have : IsIso (RibbonDiagramB.eval θ (unitRoof (C := C))) := IsIso.id (𝟙_ C)
  obtain ⟨w, hw⟩ := (hT.bijective_ballMap_roof h hD hθ (allProjective h) M
    (Y := FreeMonoidalCategory.of ((𝟙_ C), true)) (List.cons_ne_nil _ _) unitRoof).2
    (Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
      (T := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩) (drawnBall M Da) hA))
  refine hw.symm.trans (congrArg (ballMap (allProjective h)
    (Y := FreeMonoidalCategory.of ((𝟙_ C), true)) (List.cons_ne_nil _ _) M unitRoof hθ)
    (?_ : w = _))
  obtain ⟨Db, hDb⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :
      RibbonDiagramB C _ _)
  have hp := congrArg (Th.closeFun (Cob.homMk
    (S := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩) (T := 𝟙_ _)
    (drawnCap M Db) (isAdmissible_drawnCap M Db))) hw
  replace hp := (Th.closeFun_vector _ _).symm.trans (hp.trans (Th.closeFun_vector _ _))
  replace hp := (hT.value_ballExpr_comp_drawnCap h M (Y := FreeMonoidalCategory.of ((𝟙_ C), true))
      (List.cons_ne_nil _ _) _ unitRoof _ Db (figure_couponDrawing _ w) hDb _).symm.trans
    (hp.trans (hv Db hDb))
  have key : ∀ y : 𝟙_ C ⟶ 𝟙_ C, I.modTrace ⟨𝟙_ C, allProjective h _⟩ y =
      I.modTrace ⟨𝟙_ C, allProjective h _⟩ x → y = x := fun y hy => by
    by_contra hne
    obtain ⟨f, hf⟩ := I.exists_trace_ne_zero h (sub_ne_zero.2 hne)
    obtain ⟨c, rfl⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) f
    refine hf ?_
    rw [Linear.smul_comp, Category.id_comp, map_smul, map_sub, hy, sub_self, smul_zero]
  exact key w ((congrArg _ (Category.id_comp w).symm).trans (mul_left_cancel₀ hc hp))

end BordismPresentation.ModularFunctor

end
