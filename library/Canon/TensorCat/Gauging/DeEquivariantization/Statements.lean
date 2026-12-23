/-
De-equivariantization is braided G-crossed.
-/
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.Gauging.DeEquivariantization

/-!
# De-equivariantization is braided G-crossed

For a braided fusion category `D` containing `Rep(G)` as a Tannakian subcategory, the category of
modules over the functions on `G` is a fusion category with a braided `G`-crossed structure.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj

universe v w u

/-- **De-equivariantization is braided G-crossed.** Let `k` be algebraically closed with
`CharZero k`, `G` a finite group and `D` a braided fusion category with a fully faithful braided
tensor functor `ι` from the finite-dimensional representations of `G`, so that the image of `ι`
is a Tannakian subcategory; that `D` is idempotent complete with a bilinear tensor product is part
of its being fusion. Let `A` be the image of the algebra of functions on `G`, with `G`
acting by left translation.

Then `A` is a commutative algebra whose space of maps from the unit is spanned by its unit, the
right translations are automorphisms of `A` multiplying as in `G`, the `A`-modules with the tensor
product over `A` form a fusion category, and it has a braided `G`-crossed structure with the
action by right translations: the grading and the crossed braiding are induced by the double
braiding and the braiding of `D` (`IsDeEquivariantization`).

Convention: `A`-modules are left modules. As `A` is commutative these are the right modules, a left action giving a right one through the inverse of the braiding `A ⊗ M → M ⊗ A`, and this right action is the one in the tensor product over `A`.

Catalogue: qt-thm-w-de-equivariantisation-is-braided-g-crossed
First proved or stated (we believe): Kirillov (2001), Modular categories and orbifold models II (modular categories); Müger (2004), Galois extensions of braided tensor categories and braided crossed G-categories. -/
theorem deEquivariantization_braidedGCrossed {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [IsFusion k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [IsIdempotentComplete D]
    (ι : Rep.FinDim k G ⥤ D) [ι.Braided] [ι.Full] (hι : IsTensorFunctor k ι) :
    IsCommMonObj (deEquivAlgebra ι).X ∧
      Function.Bijective (fun a : k => a • η[(deEquivAlgebra ι).X]) ∧
      deEquivTranslation ι (1 : G) = 𝟙 _ ∧
      (∀ g h : G, deEquivTranslation ι h ≫ deEquivTranslation ι g = deEquivTranslation ι (g * h)) ∧
      (letI := deEquivTensorCategory ι
       IsFusion k (Mod D (deEquivAlgebra ι).X) ∧
         ∃ S : BraidedGCrossed k G (Mod D (deEquivAlgebra ι).X),
           IsDeEquivariantization ι S) :=
  sorry

end TensorCat

end
