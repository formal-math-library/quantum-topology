/-
Equal classes of cells from equivalent module categories, for any sub-4-category with all 3-cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCells
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.VectLinearRight

/-!
# Classes of cells at loops of the vector spaces

In a presented space with every centred bimodule functor, cells with a centred equivalence between
them have one class. At loops of the vector spaces a cocontinuous linear equivalence of right
module categories out of the identity, or of left module categories into it, is enough.

* `BraidedDualizability.AdjointOne.twoClass_eq_of_hom`: centred equivalences give equal classes.
* `BraidedDualizability.AdjointOne.twoClass_eq_of_areEquivalent`: so do equivalences of the
  translated centred bimodules.
* `BraidedDualizability.AdjointOne.twoClass_eq_of_rightLinear`: cells out of the identity.
* `BraidedDualizability.AdjointOne.twoClass_eq_of_leftLinear`: cells into the identity.
-/

universe v u

open CategoryTheory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.AdjointOne

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  (h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (f : M ⟶ N),
    S.three f)

include h₃

/-- Cells with a centred equivalence between them have one class. -/
theorem twoClass_eq_of_hom {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D)
    (h : ∃ f : M.1 ⟶ N.1, f.toHom.toBimoduleFunctor.toFunctor.IsEquivalence) :
    Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨e, -⟩ := exists_centeredEquivalence_hom_eq f
  exact Objects.twoClass_eq_of_isEquivalentTwo P ⟨e, h₃ _, h₃ _⟩

/-- Cells whose translations to the other part of the library are equivalent have one class. -/
theorem twoClass_eq_of_areEquivalent {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D)
    (h : (centered M.1).AreEquivalent (centered N.1)) :
    Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨F, hF⟩ := h
  exact twoClass_eq_of_hom P h₃ M N ⟨centeredHomBack F, hF⟩

variable {X Y : S.Obj} (hX : X.1 = BrTensCat.vect k) (hY : Y.1 = BrTensCat.vect k)
  {C D : S.One X Y}

include hX hY

/-- Two 2-morphisms between loops of the vector spaces with equivalent bimodule categories have one
class. -/
theorem twoClass_eq_of_bimodHom (M N : S.Two C D)
    (h : ∃ G : M.1.toBimodCatB ⟶ N.1.toBimodCatB, G.toBimoduleFunctor.toFunctor.IsEquivalence) :
    Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨X, hX'⟩ := X
  obtain ⟨Y, hY'⟩ := Y
  dsimp only at hX hY
  subst hX hY
  obtain ⟨G, hG⟩ := h
  exact twoClass_eq_of_hom P h₃ M N ⟨⟨G, LevelOne.centering_comm_of_vect G⟩, hG⟩

omit hX hY

variable {hV : S.obj (BrTensCat.vect k)} {E : S.One ⟨BrTensCat.vect k, hV⟩ ⟨BrTensCat.vect k, hV⟩}
  {u : S.one (CentralAlg.regular (BrTensCat.vect k))}

/-- Two cells out of the identity of the vector spaces with linearly equivalent right module
categories have one class. -/
theorem twoClass_eq_of_rightLinear
    {M N : S.Two (X := ⟨BrTensCat.vect k, hV⟩) (Y := ⟨BrTensCat.vect k, hV⟩)
      ⟨CentralAlg.regular (BrTensCat.vect k), u⟩ E}
    (Φ : M.1.carrier ⥤ N.1.carrier) [Φ.IsEquivalence] [Φ.RightLinear E.1.carrier]
    (hΦ : IsCocontinuousLinear k Φ) : Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨G, hG⟩ := LevelOne.exists_bimodHom_of_rightLinear (M := M.1.toBimodCatB)
    (N := N.1.toBimodCatB) Φ hΦ
  exact twoClass_eq_of_bimodHom P h₃ rfl rfl M N
    ⟨G, (congrArg Functor.IsEquivalence hG :).mpr ‹Φ.IsEquivalence›⟩

/-- Two cells into the identity of the vector spaces with linearly equivalent left module
categories have one class. -/
theorem twoClass_eq_of_leftLinear
    {M N : S.Two (X := ⟨BrTensCat.vect k, hV⟩) (Y := ⟨BrTensCat.vect k, hV⟩)
      E ⟨CentralAlg.regular (BrTensCat.vect k), u⟩}
    (Φ : M.1.carrier ⥤ N.1.carrier) [Φ.IsEquivalence] [Φ.LeftLinear E.1.carrier]
    (hΦ : IsCocontinuousLinear k Φ) : Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨G, hG⟩ := exists_bimodHom_of_leftLinear (M := M.1.toBimodCatB)
    (N := N.1.toBimodCatB) Φ hΦ
  exact twoClass_eq_of_bimodHom P h₃ rfl rfl M N
    ⟨G, (congrArg Functor.IsEquivalence hG :).mpr ‹Φ.IsEquivalence›⟩

end BraidedDualizability.AdjointOne
