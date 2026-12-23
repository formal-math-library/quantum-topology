/-
The braiding and the twist of the category of a quantum group, given by the R-matrix.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Tilting.QuantumGroupCategory
import Canon.QuantumGroup.RestrictedBraiding
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.Tilting.RankOneBraided
import Canon.Lemmas.Tilting.Ribbon.TwistHom

/-!
# The ribbon structure of the category of a quantum group

Let `C` be a Cartan datum on a finite index type, `D` the determinant of its Cartan matrix and
`s` a unit of a field `k` of characteristic zero, thought of as `q^(1/D)`; the quantum group is
taken at `q = s ^ D`.  The category of the quantum group, `Tilting.quantumGroupCategory C q`, is
a quotient of the category of tilting modules, and the braiding, the dualities and the twist of
the tilting modules, which come from the R-matrix, the dual representations and the ribbon
element, pass to it.

* `Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ`: a braiding of the category of the
  quantum group and an automorphism `θ` of its identity functor are the inherited ones.

The definition is a property of the braiding and of `θ` alone.  That the tilting modules are
closed under tensor products and duals, that a quotient functor carries a duality to a duality,
and that these data satisfy the axioms of a ribbon category are theorems.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- A braiding of the category of the quantum group at `q = s ^ D` and an automorphism `θ` of
its identity functor are *those of the R-matrix* when, for a reduced word `w` of the longest
element of the Weyl group, they are the classes of the braiding morphisms and of the twist
morphisms of the modules:

* the braiding morphism `X ⊗ Y ⟶ Y ⊗ X` of two objects before the quotient is the homomorphism
  `RestrictedUq.braidingIso`, the action of the universal R-matrix written along `w` followed by
  the exchange of the factors; the braiding of the classes of `X` and `Y` is its class;
* the twist morphism `X ⟶ X` is the homomorphism `RestrictedUq.twistHom`, the action of the
  inverse of the ribbon element; the component of `θ` at the class of `X` is its class.

Every object of the category is such a class, so the braiding and `θ` are determined.  The word
is a mere enumeration of the positive roots, and another one gives the same morphisms.

See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.9
See more: sawin-roots-of-unity p.26
Convention: a property of a braiding and a twist; duals, unique up to unique isomorphism, are no argument (they are the images of the modules' duals); `q = s^D`, `D` the Cartan determinant, a multiple of Sawin's `L`; `k` of characteristic 0, any unit `s`; with no longest element (infinite type) none qualifies. -/
def quantumGroupCategory.IsRMatrixRibbon (s : kˣ)
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))) :
    Prop :=
  ∃ (w : List I) (hw : C.IsLongestWord w),
    ∀ X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
      (β_ ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
        ((quantumGroupCategory.functor C (s ^ C.index)).obj Y)).hom =
          (quantumGroupCategory.functor C (s ^ C.index)).map (X := X ⊗ Y) (Y := Y ⊗ X)
            (ObjectProperty.homMk (RestrictedUq.braidingIso C s
              (quantumGroupCategory.isTypeOne_of_tilting C _ X.property)
              (quantumGroupCategory.isTypeOne_of_tilting C _ Y.property) hw).hom) ∧
      θ.hom.app ((quantumGroupCategory.functor C (s ^ C.index)).obj X) =
        (quantumGroupCategory.functor C (s ^ C.index)).map
          (ObjectProperty.homMk (RestrictedUq.twistHom C s
            (quantumGroupCategory.isTypeOne_of_tilting C _ X.property) hw))

end Tilting
