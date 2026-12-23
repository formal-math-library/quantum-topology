import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Composition
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Labels

/-!
# The labels of strict composites match composition

Strict cells with composites, read along a map to a complete 4-fold space in which their labels
reach all cells, compose as in `BrTens`, and identities label identities.

## Main results

* `BraidedDualizability.BrTensModel.StrictCells4.Composites.matchesComposition`
-/

universe u

noncomputable section

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor (SubBrTens)

namespace BraidedDualizability.BrTensModel.StrictCells4

variable {k : Type u} [Field k] {S : SubBrTens k} {X : Canon.GammaSpace.{u + 1} 4}
  {W : NUpleSimplicialSpace.{u + 1} 4} {K : StrictCells4 S X} (φ : X.level 1 ⟶ W)

/-- Labels of strict composites that reach all cells compose as in `BrTens`. -/
theorem Composites.matchesComposition (hK : K.Composites) (hW : IsCompleteNFoldSegal W)
    (hone : ∀ {A B : S.Obj} (x : (W.homSpace (K.labelObj φ A) (K.labelObj φ B)).Obj),
      ∃ C : S.One A B, IsEquivalentObj _ (K.labelOne φ C) x)
    (htwo : ∀ {A B : S.Obj} {C D : S.One A B} (x : ((W.homSpace (K.labelObj φ A)
      (K.labelObj φ B)).homSpace (K.labelOne φ C) (K.labelOne φ D)).Obj),
      ∃ M : S.Two C D, IsEquivalentObj _ (K.labelTwo φ M) x)
    (hthree : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (x : (((W.homSpace
      (K.labelObj φ A) (K.labelObj φ B)).homSpace (K.labelOne φ C) (K.labelOne φ D)).homSpace
        (K.labelTwo φ M) (K.labelTwo φ N)).Obj),
      ∃ F : S.Three M N, IsEquivalentObj _ (K.labelThree φ F) x)
    (hfour : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F G : S.Three M N}
      (x : ((((W.homSpace (K.labelObj φ A) (K.labelObj φ B)).homSpace (K.labelOne φ C)
        (K.labelOne φ D)).homSpace (K.labelTwo φ M) (K.labelTwo φ N)).homSpace
          (K.labelThree φ F) (K.labelThree φ G)).Obj),
      ∃ η : F.1 ⟶ G.1, IsEquivalentObj _ (K.labelFour φ η) x) :
    PrTensor.BrTensPresentation.MatchesComposition S W (K.labelObj φ)
      (one := @labelOne _ _ _ _ _ K φ) (two := @labelTwo _ _ _ _ _ K φ)
      (three := @labelThree _ _ _ _ _ K φ) (four := @labelFour _ _ _ _ _ K φ) :=
  hK.matchesComposition_of_mapsObj hW (K.mapsObj_labelObj φ) (K.mapsObj_labelOne φ)
    (K.mapsObj_labelTwo φ) (K.mapsObj_labelThree φ) (K.mapsObj_labelFour φ) hone htwo hthree hfour

end BraidedDualizability.BrTensModel.StrictCells4

end
