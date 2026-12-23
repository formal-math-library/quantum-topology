/-
Composites of decorated cobordisms with isomorphisms of decorated surfaces.
-/
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category

/-!
# Isomorphisms read the ends

In the category of decorated cobordisms, composing with the morphism of an isomorphism of
decorated surfaces reads an end of a cobordism through it.

## Main results

* `BordismPresentation.ModularFunctor.homMk_comp_ofIso_eq_relabelOut`.
* `BordismPresentation.ModularFunctor.ofIso_comp_homMk_eq_relabelIn`.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T U : Cob (cobordismLaws C)}

/-- An isomorphism after a cobordism reads the outgoing end through it. -/
theorem homMk_comp_ofIso_eq_relabelOut {M : DecoratedCobordism S.surface T.surface}
    (hM : M.IsAdmissible) (g : SurfaceIso T.surface U.surface) :
    Cob.homMk M hM ≫ Cob.ofIso g = Cob.homMk (M.relabelOut g) (hM.relabelOut g) := by
  obtain ⟨N, hN, hcyl⟩ := (cobordismLaws C).exists_cylinder g
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing M N
  rw [Cob.ofIso_eq_homMk g hN hcyl, Cob.homMk_comp hM hN (hG.isAdmissible hM hN) hG]
  exact Cob.homMk_congr _ _ (hcyl.gluing_right hG)

/-- An isomorphism before a cobordism reads the incoming end through it. -/
theorem ofIso_comp_homMk_eq_relabelIn {M : DecoratedCobordism T.surface U.surface}
    (hM : M.IsAdmissible) (g : SurfaceIso S.surface T.surface) :
    Cob.ofIso g ≫ Cob.homMk M hM = Cob.homMk (M.relabelIn g) (hM.relabelIn g) := by
  obtain ⟨N, hN, hcyl⟩ := (cobordismLaws C).exists_cylinder g
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing N M
  rw [Cob.ofIso_eq_homMk g hN hcyl, Cob.homMk_comp hN hM (hG.isAdmissible hN hM) hG]
  exact Cob.homMk_congr _ _ (hcyl.gluing_left hG)

end BordismPresentation.ModularFunctor

end
