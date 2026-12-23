/-
The closure laws over cp-rigid braided tensor categories.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Identifications
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Labelled

/-!
# The closure laws over `RigidBrTens`

In a space presented as `BrTens`, read by a comparison that reaches every 1-morphism, valid
pointings and good 2-morphisms over `RigidBrTens` satisfy all the closure laws.

* `BraidedDualizability.RigidField.closed_of_isRigidBrTens`: the laws.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

/-- Valid pointings and good 2-morphisms over `RigidBrTens` satisfy the closure laws. -/
theorem closed_of_isRigidBrTens (hC₀ : ∀ x y, (C₀.hom x y).EssSurj) (hR : R.IsRigidBrTens) :
    Closed P C₀ R :=
  closed_of_labelled hR fun hσ b b' => nonempty_labelledPointing_of_isRigidBrTens hC₀ hR hσ b b'

end BraidedDualizability.RigidField

end
