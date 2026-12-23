/-
The extended Reshetikhin–Turaev theory from its circle and its homomorphism.
-/
import Canon.Lemmas.BordismPresentation.DeligneUnit.Structure
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Sphere
import Canon.Bordism.SignatureCircle
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory

/-!
# Assembly of the extended theory

The statement of the extended Reshetikhin–Turaev theory follows from the existence of a bordism
bicategory, of its circle, and of a homomorphism with the right value on the circle whose closed
values are the invariants of the manifolds with reversed orientation.

## Main results

* `ExtendedTheory.exists_extended_theory_of`: the assembly.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

universe v u

namespace ReshetikhinTuraev.ExtendedTheory

/-- The extended theory from the bordism bicategory, its circle and a homomorphism with the value
`C` on the circle and the invariants, for reversed orientations, on closed manifolds. -/
theorem exists_extended_theory_of {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (D : ℂ)
    (hC : TensorCat.IsModular ℂ θ) (hD : D ^ 2 = TensorCat.premodularDim ℂ θ)
    (hB : Nonempty Bordism.ComponentwiseSignatureBordismBicategory)
    (hP : ∀ B : Bordism.ComponentwiseSignatureBordismBicategory,
      ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P)
    (hZ : ∀ (B : Bordism.ComponentwiseSignatureBordismBicategory)
      (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} ℂ),
      ∃ Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat,
        (∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
          V.IsBalancedCategoryOfImage Z P C θ) ∧
        ∀ (η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
              𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
            (x : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
              (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))),
            Quot.mk _ x = B.hom₂ η → (B.hom₂ η).HasZeroSignature →
            ConnectedSpace x.bordism.carrier →
            ∃ z : ℂ, IsInvariant ℂ θ D x.bordism.carrier (-x.bordism.orientation) z ∧
              FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z) :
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
  ⟨BordismPresentation.SignatureTheory.isInvariant_sphere_of_isModular θ D hC hD, hB,
    BordismPresentation.DeligneUnit.nonempty_structure ℂ, fun B V => ⟨hP B,
      (hZ B V).elim fun Z h => ⟨Z, h.1, Or.inr h.2⟩⟩⟩

end ReshetikhinTuraev.ExtendedTheory
