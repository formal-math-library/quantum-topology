/-
The Reshetikhin–Turaev theory of a modular category as a field theory of dimensions one, two
and three: statement.
-/
import Canon.Bordism.SignatureCircle
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Manifold.Orientation.Sphere
import Canon.ReshetikhinTuraev.Invariant

/-!
# The extended Reshetikhin–Turaev theory

* `ReshetikhinTuraev.exists_extended_theory`: a modular category with a square root of its
  dimension gives a symmetric monoidal homomorphism from the componentwise-signature bordism
  bicategory to finite semisimple linear categories, whose value on the circle is the category
  itself and whose values on closed 3-manifolds are the Reshetikhin–Turaev invariants.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

universe v u

namespace ReshetikhinTuraev

/-- **The Reshetikhin–Turaev theory of dimensions one, two and three.**

Let `C` be a modular category over `ℂ` with twist `θ`: a ribbon fusion category, with simple
unit object, whose S-matrix is non-degenerate.  Let `D` be a square root of its dimension, the
sum of the squares of the dimensions of its simple objects.  Then `C` and `D` give a field
theory which has values on 1-manifolds, surfaces and 3-manifolds.

There is a componentwise-signature bordism bicategory: its objects are the closed oriented
1-manifolds, its 1-cells the oriented surfaces between them and its 2-cells the classes of
oriented 3-dimensional bordisms between those, every manifold with a componentwise bounding
manifold of one dimension more.  There is a symmetric monoidal bicategory of finite semisimple
`ℂ`-linear categories, linear functors and natural transformations, with the Deligne product.
For every such bordism bicategory `B` and every such bicategory `V` of linear categories, `B`
has a balanced pseudomonoid which is the circle, made of the circle, the pair of pants, the
disc and the classes of mapping cylinders between surfaces glued from them, and there is a
symmetric monoidal homomorphism `Z` from `B` to `V` such that:

1. The value of `Z` on the circle is `C` as a ribbon category.  For every balanced
   pseudomonoid `P` of `B` which is the circle, the images under `Z` of the pair of pants and
   of the disc are a tensor product and a unit object on the category `Z(S¹)`, and the images
   of the mapping cylinders are associativity and unit isomorphisms, a braiding and a twist
   for them.  There is a `ℂ`-linear equivalence between `C` and `Z(S¹)` which carries the
   tensor product, the unit, the associativity and unit isomorphisms, the braiding and the
   twist `θ` of `C` to these.
2. A closed oriented 3-manifold is a 2-cell of `B` from the identity 1-cell of the unit object,
   the empty surface, to itself, and `Z` assigns to it a number.  If such a 2-cell `η` has
   signature weight zero and is the class of a connected 3-manifold `X`, then `X` has a
   Reshetikhin–Turaev invariant for `C`, `θ` and `D`, and this invariant is the number which
   `Z` assigns to `η`.  The orientations are matched by one choice for all manifolds: either
   every `X` is taken with its own orientation, or every `X` with the opposite one.

The invariant is normalised so that the 3-sphere has the invariant `D⁻¹`.

Catalogue: qt-thm-reshetikhin-turaev-construction-of-a-3-dimensional-tqft-from
Convention: both bicategories are given by descriptions, which determine them up to equivalence: existence is claimed, and the theory for all that fit; the circle is bounded by a disc, with structure 2-cells of weight zero; one orientation choice for all closed 3-manifolds matches bordisms and surgery formula.
First proved or stated (we believe): Reshetikhin, Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups [closed invariants]; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds [field theory of a modular category]; Bartlett, Douglas, Schommer-Pries, Vicary (2015), Modular categories as representations of the 3-dimensional bordism 2-category [bicategorical form]. -/
theorem exists_extended_theory {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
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
  sorry

end ReshetikhinTuraev
