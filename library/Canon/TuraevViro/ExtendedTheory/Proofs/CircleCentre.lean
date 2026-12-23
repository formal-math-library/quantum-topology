/-
The circle of every Turaev–Viro theory has the Drinfeld centre.
-/
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreExistence
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CircleCategory
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.CentreStateSums

/-!
# The category of the circle of a Turaev–Viro theory

By its definition an extended Turaev–Viro theory of a spherical fusion category has a braided
functor from the Drinfeld centre to the category of the circle.  Here the two categories are shown
to be the same, with tensor product, braiding and twist.

## Main results

* `TuraevViro.IsExtendedTheory.isBalancedCategoryOfImage_center`: the circle has the centre as its
  balanced braided category.
* `TuraevViro.IsExtendedTheory.nonempty_equivalence_center`: the category of the circle is
  equivalent to the centre.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB BordismPresentation
open BordismPresentation.Classification

universe v u

namespace TuraevViro.IsExtendedTheory

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // IsGlobalDimension k C D}}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}

/-- **The circle of every Turaev–Viro theory has the Drinfeld centre**: the balanced braided
category that the theory makes of the circle is the centre with the twist of its induced pivotal
structure. -/
theorem isBalancedCategoryOfImage_center (hZ : IsExtendedTheory Z C r D) (hD : D.1 ≠ 0)
    {P : BalancedPseudomonoid (BordismBicat 1)} (hP : FurtherNotions.IsCirclePseudomonoid P) :
    V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C) (centreTwist C) := by
  have hP' := FurtherNotions.isCirclePseudomonoid_iff.1 hP
  obtain ⟨Z₀, hZ₀⟩ := Comparison.exists_isBalancedCategoryOfImage_center C r V D.2 hD
  obtain ⟨I, hI, -⟩ := exists_eq_circlePseudomonoid hP'
  exact Supplements.TuraevViro.isBalancedCategoryOfImage_center hD hZ
    (ShortProofs.TuraevViroExtended.isExtendedTheory_of_isCircleInput hI Z₀ hD hZ₀) hP (hZ₀ P hP')

/-- The category that a Turaev–Viro theory gives to the circle is equivalent to the Drinfeld
centre. -/
theorem nonempty_equivalence_center (hZ : IsExtendedTheory Z C r D) (hD : D.1 ≠ 0) :
    Nonempty (DrinfeldCenter C ≌ (V.imageObj Z circleObj).carrier) := by
  obtain ⟨P, hP⟩ := hZ.1.1
  obtain ⟨-, E, -⟩ := hZ.isBalancedCategoryOfImage_center hD hP
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid (FurtherNotions.isCirclePseudomonoid_iff.1 hP)
  exact ⟨E⟩

end TuraevViro.IsExtendedTheory
