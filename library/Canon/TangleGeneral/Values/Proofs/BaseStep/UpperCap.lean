import Canon.TangleGeneral.Values.Proofs.BaseStep.Gluing
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid

/-!
# The reversed upper cap over a lower cap

In a solid the square of the second short edge of a universal cap in the edge plane and the
triangle on the top of a lower cap, whose square is that of the first short edge, make a corner of
the bottom plane read backwards.  It is a universal cap.

## Main results

* `TangleGeneral.Values.IsSolid.exists_isUniversalCap_reverse`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Local (pairCorner)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {X : Local.Diagram 3}

/-- The squares of two consecutive edges of a triangle of the edge plane share a vertex: the
target of the first is the source of the second. -/
theorem edgeSquare_edgeOf_shared
    (τ : levelPoint (NUpleSimplicialSpace.cells 1 (edgePlane X)) 2) :
    ((NUpleSimplicialSpace.cells 1 (bottomPlane X) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (edgeSquare (edgeOf _ τ 0 1)) =
      ((NUpleSimplicialSpace.cells 1 (bottomPlane X) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (edgeSquare (edgeOf _ τ 1 2)) := by
  simp only [edgeSquare, edgeOf]
  change (X.map _).app _ ((X.map _).app _ ((X.map _).app _ τ)) =
    (X.map _).app _ ((X.map _).app _ ((X.map _).app _ τ))
  simp only [← NatTrans.comp_app_apply, ← X.map_comp]
  have key : ∀ {A B C : (Fin 3 → SimplexCategory)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
      (t : (X.obj A).obj (op ⦋0⦌)),
      (X.map g).app (op ⦋0⦌) ((X.map f).app (op ⦋0⦌) t) = (X.map (f ≫ g)).app (op ⦋0⦌) t :=
    fun f g t ↦ by rw [X.map_comp, NatTrans.comp_app_apply]
  refine (key _ _ τ).trans (Eq.trans ?_ (key _ _ τ).symm)
  refine congrArg (fun m ↦ (X.map m).app (op ⦋0⦌) τ) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  have he : ∀ {A B : Fin 3 → SimplexCategory} (h : A = B) (i : Fin 3),
      (eqToHom h : A ⟶ B) i = eqToHom (congrFun h i) := fun h i ↦ by subst h; rfl
  simp only [unop_comp, eqToHom_unop, Pi.comp_apply, he]
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
    fin_cases x <;> rfl))

/-- **Over a lower cap a universal cap makes a reversed universal upper cap**, with the square of
its second short edge and the triangle on the top of the lower cap. -/
theorem IsSolid.exists_isUniversalCap_reverse (hX : IsSolid X) (hA : AdmitsAdjoints 2 X)
    {b : (mapSpace (shape pairCorner).toDiagram (edgePlane X)) _⦋0⦌}
    {c : (mapSpace (shape pairCorner).toDiagram (bottomPlane X)) _⦋0⦌}
    (hb : IsUniversalCap hX.isPlane_edgePlane b) (hc : IsUniversalCap hX.isPlane_bottomPlane c)
    (h01 : edgeSquare (edgeOf _ (capTop b) 0 1) = capBox c) :
    ∃ v : (mapSpace (shape pairCorner).toDiagram (Values.reverse 1 (bottomPlane X))) _⦋0⦌,
      IsUniversalCap hX.isPlane_bottomPlane.reverse_snd v ∧
        capBox v = edgeSquare (edgeOf _ (capTop b) 1 2) ∧ capTop v = capTop c := by
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (capBox_target (Y := bottomPlane X)) (op ⦋0⦌)) c
  erw [NatTrans.comp_app_apply, faceEval_app_zero, NatTrans.comp_app_apply,
    faceEval_app_zero] at e
  obtain ⟨v, hv₁, hv₂⟩ := exists_capBox_capTop (Y := Values.reverse 1 (bottomPlane X))
    (edgeSquare (edgeOf _ (capTop b) 1 2)) (capTop (Y := bottomPlane X) c) (by
      refine Eq.trans ?_ (e.trans ?_)
      · change _ = ((NUpleSimplicialSpace.cells 1 (bottomPlane X) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (capBox c)
        rw [← h01, edgeSquare_edgeOf_shared]
        refine congrArg (fun m ↦ ((bottomPlane X).map m).app (op ⦋0⦌)
          (edgeSquare (edgeOf _ (capTop b) 1 2))) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
        fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
          fin_cases x <;> rfl))
      · refine congrArg (fun m ↦ ((bottomPlane X).map m).app (op ⦋0⦌)
          (capTop (Y := bottomPlane X) c)) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
        fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
          fin_cases x <;> rfl)))
  exact ⟨v, hX.isUniversalCap_reverse hA hb hc v h01 hv₁.symm hv₂, hv₁, hv₂⟩

end TangleGeneral.Values

end
