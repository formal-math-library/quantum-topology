/-
The Turaev–Viro theory of a spherical fusion category is the Reshetikhin–Turaev theory of its
Drinfeld centre: statement.
-/
import Canon.FurtherNotions.CirclePseudomonoid
import Canon.ReshetikhinTuraev.ExtendedTheory
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.GlobalDimension
import Canon.TensorCat.PivotalTwist
import Canon.TuraevViro.ExtendedTheory

/-!
# Turaev–Viro and Reshetikhin–Turaev as extended theories

* `TuraevViro.extendedTheory_isEquivalentTo_reshetikhinTuraev`: for a spherical fusion category
  `C` with nonzero dimension, the centre is modular and the two extended theories are equivalent.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat

universe v u

namespace TuraevViro

/-- **The Turaev–Viro theory is the Reshetikhin–Turaev theory of the Drinfeld centre.**

Let `k` be an algebraically closed field and `C` a spherical fusion category over `k` whose
dimension, the sum of the squares of the dimensions of its simple objects, is nonzero; `D` is a
square root of it, which exists as `k` is algebraically closed. The centre `Z(C)` with the twist of
its induced pivotal structure is modular. There is a symmetric monoidal bicategory of finite
semisimple `k`-linear categories with the Deligne product. For any such, the oriented bordism
bicategory of dimensions one, two and three has the circle as a balanced pseudomonoid, both theories
exist as symmetric monoidal homomorphisms, and every Turaev–Viro theory of `C` is equivalent to
every Reshetikhin–Turaev theory of `Z(C)` with the square root `dim C = D²` of `dim Z(C)`.
That the category which a Turaev–Viro theory gives the circle is the centre is part of what is
asserted here: its definition has only a functor from the centre to this category.

An equivalence of homomorphisms consists of linear equivalences of the categories of the
1-manifolds, compatible with disjoint union, and natural isomorphisms of the values of the
surfaces, compatible with gluing and disjoint union, that intertwine the values of the
3-manifolds with corners; on the empty 1-manifold this is the isomorphism of the theories on
closed surfaces and the cobordisms between them.

The orientations of the two theories are chosen to agree; the numbers named here say what is
meant and are not proved in this file.  With tetrahedra read from outside, the Turaev–Viro
number of an oriented `W` for the category of `G`-graded spaces with associator `ω` is the
Dijkgraaf–Witten number of `ω` at `W`.  With positive kinks read as the twist and the half-braiding
as the braiding, Turaev's invariant of the centre of this category is that number at `-W`.  So the
value of the Reshetikhin–Turaev theory, Turaev's invariant at `-W`, is the same number.

Catalogue: qt-thm-newst-090
Convention: both keep `W`'s orientation: for `Vec_G^ω` both give the sum of `ω` over `W` (TV reads tetrahedra from outside; Turaev's invariant of the centre is taken at `-W`); any characteristic; either `D`; TV by its defining values, RT by its circle; roots `r` equal on duals, `1` at the unit.
First proved or stated (we believe): Turaev, Virelizier (2010), On two approaches to 3-dimensional TQFTs [ordinary TQFTs]; Kirillov, Balsam (2010), Turaev-Viro invariants as an extended TQFT; Balsam (2010), Turaev-Viro invariants as an extended TQFT III [extended theories, later, different method]. -/
theorem extendedTheory_isEquivalentTo_reshetikhinTuraev {k : Type} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    (D : k) (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    TensorCat.IsModular k
        (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality) ∧
      Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k) ∧
      ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
        (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
          (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}),
        (∃ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P) ∧
        (∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
          IsExtendedTheory Z C r ⟨D, hD⟩) ∧
        (∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
          ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
            (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
              PivotalCategoryB.pivotalIso_naturality)
            (D ^ 2) Z) ∧
        ∀ Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
          IsExtendedTheory Z C r ⟨D, hD⟩ →
          ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
              (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
                PivotalCategoryB.pivotalIso_naturality)
              (D ^ 2) Z' →
            Z.IsEquivalentTo Z' :=
  sorry

end TuraevViro
