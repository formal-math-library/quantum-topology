/-
The Reshetikhin–Turaev theory of dimensions one, two and three of a modular category, as a
predicate on homomorphisms out of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.SignatureCircle
import Canon.ReshetikhinTuraev.ExtendedTheory
import Canon.ReshetikhinTuraev.PairInvariant

/-!
# The extended Reshetikhin–Turaev theory

The theory of Reshetikhin and Turaev of a modular category has values on closed 1-manifolds,
surfaces and 3-manifolds with corners.  Because of its anomaly it is not defined on bare oriented
manifolds.  Turaev gives the surfaces a Lagrangian subspace and the 3-manifolds an integer weight;
here every manifold bounds one of a dimension more, as in the bordism bicategory of Bartlett,
Douglas, Schommer-Pries and Vicary, and the weight is the signature of the bounding 4-manifold.
The predicate below says which homomorphism is the theory by its values on the circle, on closed
surfaces and on closed 3-manifolds.

## Main definition

* `ReshetikhinTuraev.IsSignatureExtendedTheory`: the homomorphism is the Reshetikhin–Turaev
  theory.
-/

open CategoryTheory Bicategory MonoidalCategory Limits BordismB

universe w v u v' u'

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  {B : Bordism.ComponentwiseSignatureBordismBicategory}

namespace IsSignatureExtendedTheory

/-- The category with twist `θ` is modular and `D` is a square root of its dimension. -/
def RootClause (k : Type w) [Field k] {A : Type u'} [Category.{v'} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
    (θ : 𝟭 A ≅ 𝟭 A) (D : k) : Prop :=
  TensorCat.IsModular k θ ∧ D ^ 2 = TensorCat.premodularDim k θ

/-- The homomorphism makes of the circle the category `A` with the twist `θ`: the circle is a
balanced pseudomonoid of the bordism bicategory, with the pair of pants as product and the disc as
unit, and the image of every such pseudomonoid is `A` as a balanced braided category. -/
def CircleClause (A : Type u') [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] (θ : 𝟭 A ≅ 𝟭 A)
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat) : Prop :=
  (∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) ∧
    ∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
      V.IsBalancedCategoryOfImage Z P A θ

/-- The vectors of a connected closed surface of genus `g`, with any bounding 3-manifold, are
isomorphic to the state space of `A` of genus `g`. -/
def SurfaceClause (A : Type u') [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [RightRigidCategory A]
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat) : Prop :=
  ∃ (_ : HasFiniteBiproducts A) (_ : Finite (TensorCat.SimpleClass A)),
    ∀ (f : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ B.toSymMonBicat.monoidal.tensorUnit.unit)
      (g : ℕ), Surface.IsOfType (B.hom f).bordism.carrier g 0 0 →
        Nonempty ((emptyGenerator Z ⟶ surfaceImage Z f) ≃ₗ[k] stateSpace k A g)

/-- The number of a connected closed 3-manifold `W`, a 2-cell on the empty surface with a bounding
4-manifold `X`, is the invariant that the surgery formula of the category with twist `θ` gives to
`-W`, times the weight `(D / Δ) ^ s`, where `s` is the signature of `-X` and
`Δ = ∑ θ_i⁻¹ (dim V_i)²`. -/
def SurgeryClause {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] (θ : 𝟭 A ≅ 𝟭 A) (D : k)
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat) : Prop :=
  ∀ (_ : Fintype (TensorCat.SimpleClass A))
    (η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
    (W : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))) (s : ℤ),
    CSig.TwoClass.mk W = B.hom₂ η → ConnectedSpace W.bordism.carrier →
      Manifold.IsSignature 1 (-W.bounding.orientation) s →
        ∀ z : k, IsInvariant k θ D W.bordism.carrier (-W.bordism.orientation) z →
          FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η
            (signatureWeight k θ (fun a : TensorCat.SimpleClass A => a.out) D s * z)

end IsSignatureExtendedTheory

/-- The symmetric monoidal homomorphism `Z` is **the extended Reshetikhin–Turaev theory of the
modular category `A`**, with twist `θ` and square root `D` of its dimension, on the oriented
1-manifolds, surfaces and 3-manifolds that come with bounding manifolds of a dimension more.

* `A` with `θ` is modular and `D ^ 2` is its dimension.
* The value of the circle is `A` as a balanced braided category.
* The vectors of a connected closed surface of genus `g`, the morphisms from the generator of the
  category of the empty manifold to its image, form the space `ReshetikhinTuraev.stateSpace k A g`
  of the morphisms `𝟙 ⟶ H^{⊗ g}`.
* The value of a connected closed 3-manifold `W` that bounds `X` is given by surgery: the invariant
  `ReshetikhinTuraev.IsInvariant` of `-W`, times `(D / Δ) ^ s`, where `s` is the signature of `-X`
  and `Δ = ∑ θ_i⁻¹ (dim V_i)²`.  The orientation is forced by that of the circle.

Surfaces and 3-manifolds with boundary get their values from `Z`, not one by one.  For a category
without anomaly see also `ReshetikhinTuraev.IsExtendedTheory`.

See more: schommer-pries-thesis-2d-extended-tqft p.17
See more: schommer-pries-thesis-2d-extended-tqft p.18
See more: bdsv-modular-categories-bordism p.46
See more: juhasz-tqft-via-surgery p.62
Convention: the bounding 3- and 4-manifolds carry Lagrangian and weight (Bord^csig). Names the theory built from `A` (bdsv Z_C^p, p = D) by its values: circle A with pants, disc, braiding, twist, which with D fixes the rest (a theorem); Hom(1,H^⊗g); closed values Turaev's at -W (clockwise half twist). The theorem is not assumed. -/
def IsSignatureExtendedTheory (A : Type u') [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] (θ : 𝟭 A ≅ 𝟭 A) (D : k)
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat) : Prop :=
  IsSignatureExtendedTheory.RootClause k θ D ∧ IsSignatureExtendedTheory.CircleClause A θ Z ∧
    IsSignatureExtendedTheory.SurfaceClause A Z ∧ IsSignatureExtendedTheory.SurgeryClause θ D Z

end ReshetikhinTuraev
