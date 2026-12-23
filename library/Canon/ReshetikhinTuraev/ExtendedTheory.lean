/-
The Reshetikhin–Turaev theory of dimensions one, two and three of a modular category without
anomaly, as a predicate on homomorphisms out of the oriented bordism bicategory.
-/
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.FurtherNotions.CirclePseudomonoid
import Canon.ReshetikhinTuraev.Invariant
import Canon.ReshetikhinTuraev.StateSpace
import Canon.Surface.Basic
import Canon.TensorCat.GaussSum

/-!
# The extended Reshetikhin–Turaev theory without anomaly

The theory of Reshetikhin and Turaev of a modular category has values on closed 1-manifolds,
surfaces and 3-manifolds with corners.  In general the surfaces carry a Lagrangian subspace and
the 3-manifolds an integer weight.  When both Gauss sums of the category are the chosen square root
of its dimension, as for a Drinfeld centre, the theory depends on neither, and it is a symmetric
monoidal homomorphism on the oriented bordism bicategory.  The predicate below says which
homomorphism it is by its values on the circle, on closed surfaces and on closed 3-manifolds.

## Main definition

* `ReshetikhinTuraev.IsExtendedTheory`: the homomorphism is the Reshetikhin–Turaev theory.

The theory of a category with an anomaly is `ReshetikhinTuraev.IsSignatureExtendedTheory`.
-/

open CategoryTheory Bicategory MonoidalCategory Limits BordismB

universe w₁ v₁ u₁ w v u v' u'

namespace ReshetikhinTuraev

variable {k : Type w} [Field k]

/-- The category with twist `θ` is modular, `D` is a square root of its dimension, and both its
Gauss sums `∑ θ_i (dim V_i)²` and `∑ θ_i⁻¹ (dim V_i)²` are `D`: the theory for the root `D` has no
anomaly. -/
def HasTrivialAnomaly (k : Type w) [Field k] {A : Type u'} [Category.{v'} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
    (θ : 𝟭 A ≅ 𝟭 A) (D : k) : Prop :=
  TensorCat.IsModular k θ ∧ D ^ 2 = TensorCat.premodularDim k θ ∧
    ∀ s : ℤˣ, TensorCat.gaussSum k θ s = D

variable {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}

section Vectors

variable {M : SymMonBicat.{w₁, v₁, u₁}} (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
  (f : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorUnit.unit)

/-- The comparison `1 ⟶ Z(∅)` of the homomorphism, as a functor of linear categories.  Here `∅` is
the unit object of the source, the empty 1-manifold of a bordism bicategory. -/
noncomputable abbrev emptyMap :
    V.monoidal.tensorUnit.unit ⟶ V.imageObj Z M.monoidal.tensorUnit.unit :=
  Z.ι.hom

/-- The value of a closed surface, as an endofunctor of the category of the empty 1-manifold. -/
noncomputable abbrev surfaceFunctor :
    V.imageObj Z M.monoidal.tensorUnit.unit ⟶ V.imageObj Z M.monoidal.tensorUnit.unit :=
  Z.map f

/-- The generator of the category which the homomorphism assigns to the empty 1-manifold: the
image of the generator of the unit category under the comparison of the homomorphism. -/
noncomputable abbrev emptyGenerator : (V.imageObj Z M.monoidal.tensorUnit.unit).carrier :=
  (emptyMap Z).functor.obj V.unitObj

/-- The image of the generator under the functor which the homomorphism assigns to a closed
surface.  The morphisms from the generator to it are the vectors of the surface. -/
noncomputable abbrev surfaceImage : (V.imageObj Z M.monoidal.tensorUnit.unit).carrier :=
  (surfaceFunctor Z f).functor.obj (emptyGenerator Z)

end Vectors

/-- The homomorphism makes of the circle the category `A` with the twist `θ`: the circle is a
balanced pseudomonoid of the bordism bicategory, with the pair of pants as product and the disc as
unit, and the image of every such pseudomonoid is `A` as a balanced braided category. -/
def HasCircleCategory (A : Type u') [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] (θ : 𝟭 A ≅ 𝟭 A)
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) : Prop :=
  (∃ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P) ∧
    ∀ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P →
      V.IsBalancedCategoryOfImage Z P A θ

/-- The vectors of a connected closed surface of genus `g` are isomorphic to the state space of `A`
of genus `g`. -/
def HasStateSpaces (A : Type u') [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [RightRigidCategory A]
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) : Prop :=
  ∃ (_ : HasFiniteBiproducts A) (_ : Finite (TensorCat.SimpleClass A)),
    ∀ (f : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) (g : ℕ),
      Surface.IsOfType f.carrier g 0 0 →
        Nonempty ((emptyGenerator Z ⟶ surfaceImage Z f) ≃ₗ[k] stateSpace k A g)

/-- The number of a connected closed 3-manifold `W`, a 2-cell on the empty surface, is the
invariant that the surgery formula of the category with twist `θ` gives to `-W`. -/
def HasSurgeryValues {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] (θ : 𝟭 A ≅ 𝟭 A) (D : k)
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) : Prop :=
  ∀ (η : 𝟙 (BordismBicat 1).monoidal.tensorUnit.unit ⟶
      𝟙 (BordismBicat 1).monoidal.tensorUnit.unit)
    (W : TwoBordism (cylinder (ClosedOrientedManifold.empty 1))
      (cylinder (ClosedOrientedManifold.empty 1))),
    TwoBordism.Class.mk W = η → ConnectedSpace W.carrier →
      ∀ z : k, IsInvariant k θ D W.carrier (-W.orientation) z →
        FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z

/-- The symmetric monoidal homomorphism `Z` is **the extended Reshetikhin–Turaev theory of the
modular category `A`** without anomaly, with twist `θ` and square root `D` of its dimension, on
oriented bordisms: the circle goes to the balanced braided category `A`, a connected closed surface
of genus `g` to the morphisms `𝟙 ⟶ H^{⊗ g}`, and a connected closed 3-manifold `W` to the surgery
invariant of `-W`.  Each modular category without anomaly over an algebraically closed field has
such a theory (`ReshetikhinTuraev.exists_isExtendedTheory`), any two are equivalent
(`ReshetikhinTuraev.IsExtendedTheory.isEquivalentTo`), and the circle determines the other values
(`ReshetikhinTuraev.isExtendedTheory_iff_hasCircleCategory`).

See more: standard textbooks
See more: standard textbooks
See more: bdsv-modular-categories-bordism p.46; juhasz-tqft-via-surgery p.62
Convention: the braiding is the clockwise half twist of the pants (the source names none), so W has Turaev's surgery value of -W; no anomaly, both Gauss sums D: no Lagrangians or weights, plain oriented bordisms; the theory constructed from `A` (bdsv p.41 Z_C^p, p = D) is named by its values: circle A with pants, disc, braiding, twist; Hom(1,H^⊗g). That these fix it up to equivalence is a theorem, not assumed. -/
def IsExtendedTheory (A : Type u') [Category.{v'} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] (θ : 𝟭 A ≅ 𝟭 A) (D : k)
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) : Prop :=
  HasTrivialAnomaly k θ D ∧ HasCircleCategory A θ Z ∧ HasStateSpaces A Z ∧ HasSurgeryValues θ D Z

end ReshetikhinTuraev
