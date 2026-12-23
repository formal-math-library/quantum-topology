/-
The twist of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.CurlTwist
import Canon.Published3.Tangle.RibbonGraphBraiding
import Canon.Published3.Tangle.RibbonGraphDuality

/-!
# The twist of the category of coloured ribbon graphs

The twist of a row of ends is the positive full twist of its strands.  It is an isomorphism, and its
inverse is given by the Drinfeld morphism of the braided category of ribbon graphs.

## Main definitions

* `RibbonGraphCat.twistHom X`: the twist of the row `X`.
* `RibbonGraphCat.twistIso X`: the twist of the row `X` as an isomorphism.
-/

universe u v

namespace Published3.RibbonGraphCat

open CategoryTheory MonoidalCategory

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The twist of a row of ends in the category of coloured ribbon graphs: the positive full twist of
a bundle of parallel strands. The strands of `X` cross a copy of themselves by the braiding, and the
ends of the copy on the right are joined to it by nested cups below and nested caps above, so that
the bundle makes a curl.

See more: habiro-bottom-tangles p.16
See more: bbc-spin-modular-categories p.12 -/
def twistHom (X : RibbonGraphCat bot top) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ X Xᘁ ≫ (α_ X X Xᘁ).inv ≫ (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom ≫
    X ◁ (exactPairingDual X).evaluation' ≫ (ρ_ X).hom

/-- The dual of the dual of a row is the row itself; vertical strands identify the two. -/
def dualDualIso (X : RibbonGraphCat bot top) : dual (dual X) ≅ X :=
  strands (dualEnds_dualEnds X.ends)

/-- The twist, followed by the Drinfeld morphism, identifies a row with its double dual. -/
theorem twistHom_comp_drinfeldMorphism (X : RibbonGraphCat bot top) :
    twistHom X ≫ TensorCat.drinfeldMorphism X = (dualDualIso X).inv := by
  refine (curlMorphism_comp_drinfeldMorphism X (exactPairingDual X)).trans ?_
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : RibbonGraphCat bot top))
    (B' := ((Xᘁ : RibbonGraphCat bot top)ᘁ : RibbonGraphCat bot top))
  rw [PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation]
  exact homMk_eq_of_word rfl

/-- The twist of a row of ends as an isomorphism. Its inverse is the negative full twist, in the
form of the Drinfeld morphism from `X` to its double dual, followed by the identification of the
double dual with `X`.

See more: habiro-bottom-tangles p.16
See more: egno-tensor-categories p.234 -/
def twistIso (X : RibbonGraphCat bot top) : X ≅ X where
  hom := twistHom X
  inv := TensorCat.drinfeldMorphism X ≫ (dualDualIso X).hom
  hom_inv_id := by
    rw [← Category.assoc, twistHom_comp_drinfeldMorphism, Iso.inv_hom_id]
  inv_hom_id := by
    have h : (TensorCat.drinfeldMorphism X ≫ (dualDualIso X).hom) ≫ twistHom X ≫
        TensorCat.drinfeldMorphism X = 𝟙 X ≫ TensorCat.drinfeldMorphism X := by
      rw [twistHom_comp_drinfeldMorphism]
      simp
    rwa [← Category.assoc, cancel_mono] at h

end Published3.RibbonGraphCat
