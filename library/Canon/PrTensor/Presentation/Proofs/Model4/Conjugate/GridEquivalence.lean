import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps
import Canon.PrTensor.Presentation.Proofs.Model.UnitEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalUnits
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom

/-!
# Morphisms of grids on one colour whose boxes at it are equivalences

Between grids on one colour with canonical units a morphism is, on every row, isomorphic to the
morphism of canonical level diagrams of its component at the colour, which at the empty colour is
an identity. So it is an equivalence on every box as soon as it is one at the colour.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.isEquivalence_box_of_fullColour`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Between canonical level diagrams on one colour, equivalences at the colour are equivalences
at every subset. -/
theorem isEquivalence_levelHom_of_fullColour {B B' : Collage k P}
    (F : LevelHom (LevelData.ofCollage B) (LevelData.ofCollage B'))
    (hF : ∀ i j h, ((F.hom (fullColour 1)).app i j h).IsEquivalence) (S : Fin 1 → Bool) (i j : P)
    (h : i ≤ j) : ((F.hom S).app i j h).IsEquivalence := by
  let u : F ≅ LevelHom.ofCollageHom (F.hom (fullColour 1)) :=
    (LevelHom.atPoint B B').preimageIso (Iso.refl _)
  have : (((LevelHom.ofCollageHom (F.hom (fullColour 1))).hom S).app i j h).IsEquivalence := by
    change ((UnitVect.colourHom (F.hom (fullColour 1)) (S 0)).app i j h).IsEquivalence
    cases S 0
    · exact inferInstanceAs (𝟭 _).IsEquivalence
    · exact hF i j h
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (LevelString.cellIso u S h).symm this

namespace GridHom

variable {L L' : GridData k 1 P Q}

/-- Between grids on one colour with canonical units, a morphism which is an equivalence on every
box at the colour is one on every box. -/
theorem isEquivalence_box_of_fullColour (hL : L.HasCanonicalUnits) (hL' : L'.HasCanonicalUnits)
    (F : GridHom L L')
    (hF : ∀ p q g i j h, (((F.hom (fullColour 1)).row p q g).app i j h).IsEquivalence)
    (S : Fin 1 → Bool) (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j) :
    (((F.hom S).row p q g).app i j h).IsEquivalence := by
  have key : ∀ (B B' : Collage k P) (X X' : LevelData k 1 P) (G : LevelHom X X'),
      X = LevelData.ofCollage B → X' = LevelData.ofCollage B' →
      (∀ i j h, ((G.hom (fullColour 1)).app i j h).IsEquivalence) →
      ((G.hom S).app i j h).IsEquivalence := by
    rintro B B' X X' G rfl rfl hG
    exact isEquivalence_levelHom_of_fullColour G hG S i j h
  exact key _ _ _ _ (F.row p q g) (hL.level_eq p q g) (hL'.level_eq p q g) (hF p q g)

end GridHom

end BraidedDualizability.BrTensModel

end
