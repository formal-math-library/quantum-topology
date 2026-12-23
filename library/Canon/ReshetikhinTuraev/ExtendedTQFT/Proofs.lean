/-
The extended Reshetikhin–Turaev theory of a modular category, proved.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.BicategoryExists
import Canon.ReshetikhinTuraev.ExtendedTQFT.Statements
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Assembly
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.CircleTheory

/-!
# The extended Reshetikhin–Turaev theory: proofs

* `ReshetikhinTuraev.exists_extended_theory_proved`: a modular category with a square root of its
  dimension gives a field theory with the category on the circle whose values on closed manifolds
  are the invariants of the manifolds with reversed orientation.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB
open BordismPresentation BordismPresentation.Signature

universe v u

noncomputable section

namespace ReshetikhinTuraev

/-- The extended Reshetikhin–Turaev theory of a modular category and a square root of its
dimension, proved.

Route: the theory comes from the circle as in Bartlett–Douglas–Schommer-Pries–Vicary: the model of
the modular presentation given by a circle generates the bordism bicategory and identifies no more
paragraphs than every model does (`BordismPresentation.SignatureTheory.reaches_circleData`,
`BordismPresentation.SignatureTheory.paragraph_eq_circleData`), so the modular object of the
category with anomaly `p⁺ / D` gives the homomorphism
(`BordismPresentation.SignatureTheory.exists_circleHomomorphism`). Its closed values come from
surgery as in Reshetikhin–Turaev. By the theorem of Lickorish and Wallace
(`Canon.exists_isSurgeryEquivalent_orientedSphereThree`) and Alexander's theorem
(`Canon.BraidGroup.exists_isLabelledClosure`) a connected closed 3-manifold is the result of
surgery on the closure of a framed pure braid (`FurtherProofs.PlanarBook.exists_isSurgery`), so
an open book whose page is a disc with holes, and this is a composite of cells of the circle
(`FurtherProofs.PlanarBook.closed_lift_cell_eq_mk`). The category gives the composite the sum
over the colourings of the braid (`FurtherProofs.PlanarBook.closed_lift_cell`), and its weight
is minus the signature of the linking matrix (`FurtherProofs.PlanarBook.exists_weight_closed`),
so the value at weight zero is the invariant
(`FurtherProofs.PlanarBook.exists_isClosedValue_circle`). Departures: the surgery presentations
are closures of pure braids, so the surgeries are the monodromies of one page; and as the theory
has the value of one presentation of each manifold, Kirby's theorem, from which Reshetikhin and
Turaev conclude that all presentations have the same value, is used for the weights only
(`BordismPresentation.Signature.weightsDetermine`). -/
theorem exists_extended_theory_proved {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (D : ℂ)
    (hC : TensorCat.IsModular ℂ θ) (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) :
    IsInvariant ℂ θ D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) D⁻¹ ∧
      Nonempty Bordism.ComponentwiseSignatureBordismBicategory ∧
      Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} ℂ) ∧
      ∀ (B : Bordism.ComponentwiseSignatureBordismBicategory)
        (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} ℂ),
        (∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) ∧
        ∃ Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat,
          (∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
            V.IsBalancedCategoryOfImage Z P C θ) ∧
          ((∀ (η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
                𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
              (x : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
                (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))),
              Quot.mk _ x = B.hom₂ η → (B.hom₂ η).HasZeroSignature →
              ConnectedSpace x.bordism.carrier →
              ∃ z : ℂ, IsInvariant ℂ θ D x.bordism.carrier x.bordism.orientation z ∧
                FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z) ∨
            ∀ (η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
                𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
              (x : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
                (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))),
              Quot.mk _ x = B.hom₂ η → (B.hom₂ η).HasZeroSignature →
              ConnectedSpace x.bordism.carrier →
              ∃ z : ℂ, IsInvariant ℂ θ D x.bordism.carrier (-x.bordism.orientation) z ∧
                FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z) :=
  ExtendedTheory.exists_extended_theory_of θ D hC hD
    nonempty_componentwiseSignatureBordismBicategory exists_circlePseudomonoid
    fun _ V => FurtherProofs.PlanarBook.exists_isClosedValue_circle hC hD V

end ReshetikhinTuraev

end
