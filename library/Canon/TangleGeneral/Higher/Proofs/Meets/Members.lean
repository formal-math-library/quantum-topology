import Canon.TangleGeneral.Higher.Proofs.MeetPairs

/-!
# Members of restricted families

When a family of maps is, up to homotopy, another restricted along a map of parameters, its
members are joined to members of that family.

## Main results

* `TangleGeneral.Higher.mk_member_eq_of_restriction`: the members.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- The members of families homotopic to restricted ones are joined to members of these. -/
theorem mk_member_eq_of_restriction {J : Type} [SmallCategory J] {O X : J ⥤ SSet.{0}}
    {B B₁ : SSet.{0}} (ρ : B ⟶ B₁) {u : O ⋙ tensorRight B ⟶ X} {u₁ : O ⋙ tensorRight B₁ ⟶ X}
    (h : SSet.π₀.mk (mapSpace.ofHom u) =
      SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft O ((tensoringRight SSet.{0}).map ρ) ≫ u₁)))
    (b : B _⦋0⦌) :
    SSet.π₀.mk ((Local.member O X B).app (op ⦋0⦌) (b, mapSpace.ofHom u)) =
      SSet.π₀.mk ((Local.member O X B₁).app (op ⦋0⦌) (ρ.app (op ⦋0⦌) b, mapSpace.ofHom u₁)) := by
  rw [← member_app_whiskerLeft ρ b, Canon.mapSpace.precomp_ofHom]
  have e := congrArg (SSet.mapπ₀ (lift (SSet.const b) (𝟙 _) ≫ Local.member O X B)) h
  simp only [SSet.mapπ₀_mk, NatTrans.comp_app_apply] at e
  have key : ∀ y : (mapSpace (O ⋙ tensorRight B) X) _⦋0⦌,
      (lift (SSet.const b) (𝟙 (mapSpace (O ⋙ tensorRight B) X))).app (op ⦋0⦌) y = (b, y) :=
    fun y ↦ Prod.ext
      (show B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b by
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
        exact ConcreteCategory.congr_hom (B.map_id _) b) rfl
  rwa [key, key] at e

end TangleGeneral.Higher
