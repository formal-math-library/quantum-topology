/-
Closure properties of the class of solvable fusion categories.
-/
import Canon.TensorCat.Solvable
import Canon.TensorCat.FaithfulExtension
import Canon.TensorCat.Equivariantization.Monoidal
import Canon.TensorCat.Deligne
import Canon.TensorCat.Subcategory
import Canon.TensorCat.Quotient
import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.Invertible
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.RepresentationTheory.FDRep

/-!
# Properties of solvable fusion categories

The statement of the list of properties of solvable fusion categories over an algebraically
closed field of characteristic zero: stability of the class under extensions and
equivariantizations by solvable groups, categorical Morita equivalence, Deligne products,
fusion subcategories and components of quotients; solvability of the category of graded
vector spaces with twisted associator and of the representation category of a finite group;
existence of a non-trivial invertible object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u v₁ u₁

/-- **Properties of solvable fusion categories.** Let `k` be an algebraically closed field of
characteristic zero.

(i) The class of solvable fusion categories over `k` is stable under:
(a) extensions by finite solvable groups, an extension by `G` being a fusion category with a
faithful grading by `G`; (b) equivariantizations by finite solvable groups;
(c) categorical Morita equivalence; (d) Deligne products, the product being a `k`-linear
monoidal category `E` with bilinear tensor product and a monoidal functor from `C × D` that
exhibits it as the Deligne product; (e) fusion subcategories; (f) components of quotients:
for a multifusion quotient `Q` and a simple direct summand `U` of its unit object, the
component of `Q` with unit `U`.

(ii) For a finite group `G` and a 3-cocycle `ω` on `G` with values in `kˣ`, the category
`Vec_G^ω` of finite dimensional `G`-graded vector spaces with associator twisted by `ω` is
solvable exactly when `G` is solvable, and the category of finite dimensional representations
of `G` is solvable exactly when `G` is solvable.

(iii) A solvable fusion category that is not tensor equivalent to the category of finite
dimensional vector spaces has an invertible object not isomorphic to the unit object.

Convention: the grading of an extension by `G` is faithful, as in §9.13 of the source and in its proof of (ii); §9.8 recalls the notion without the word. A grading of a fusion category by `G` that is not faithful is a faithful grading by a subgroup of `G`.

Catalogue: qt-prop-properties-of-solvable-fusion-categories
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2011), Weakly group-theoretical and solvable fusion categories. -/
theorem isSolvable_properties (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (G : Type u) [Group G] [Finite G] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
        [Linear k C] [MonoidalCategory C] [IsFusion k C] (D : Type u₁) [Category.{v₁} D]
        [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] (γ : Grading G C),
        Group.IsSolvable G → IsFaithfulExtension k γ D → IsSolvable k D →
          IsSolvable k C) ∧
    (∀ (G : Type u) [Group G] [Finite G] (D : Type u₁) [Category.{v₁} D] [Preadditive D]
        [Linear k D] [MonoidalCategory D] [IsFusion k D] (T : GroupAction G D)
        [∀ g, (T.F g).Additive] [∀ g, (T.F g).Linear k],
        Group.IsSolvable G → IsSolvable k D →
          IsFusion k (Equivariant T) ∧ IsSolvable k (Equivariant T)) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (D : Type u₁) [Category.{v₁} D] [Preadditive D] [Linear k D]
        [MonoidalCategory D] [IsFusion k D],
        IsMoritaEquivalent k C D → IsSolvable k D → IsSolvable k C) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (D : Type u₁) [Category.{v₁} D] [Preadditive D] [Linear k D]
        [MonoidalCategory D] [IsFusion k D] (E : Type u₁) [Category.{v₁} E] [Preadditive E]
        [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
        (T : C × D ⥤ E) [T.Monoidal],
        IsDeligneProduct k T → IsSolvable k C → IsSolvable k D →
          IsFusion k E ∧ IsSolvable k E) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (P : ObjectProperty C) [IsFusionSubcategory k P],
        IsSolvable k C → IsFusion k P.FullSubcategory ∧ IsSolvable k P.FullSubcategory) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (Q : Type u₁) [Category.{v₁} Q] [Preadditive Q] [Linear k Q]
        [MonoidalCategory Q] [IsMultifusion k Q] (U : Q) (R : Retract U (𝟙_ Q)),
        IsSolvable k C → IsQuotient k C Q → Simple U →
          IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ∧
            IsSolvable k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) ∧
    (∀ (G : Type u) [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ),
        (IsSolvable k (VecG k ω) ↔ Group.IsSolvable G) ∧
          (IsSolvable k (FDRep k G) ↔ Group.IsSolvable G)) ∧
    (∀ (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
        [IsFusion k A],
        IsSolvable k A → ¬ IsTensorEquivalent k A (FGModuleCat k) →
          ∃ X : A, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ A)) :=
  sorry

end TensorCat
