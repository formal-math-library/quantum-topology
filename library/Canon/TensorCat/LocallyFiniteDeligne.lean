/-
The Deligne tensor product of two locally finite abelian categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DeligneTensor

/-!
# The Deligne tensor product of locally finite abelian categories

For two locally finite abelian categories `C` and `D` over a field `k`, a Deligne tensor
product is a `k`-linear abelian category `E` with a functor of two variables `C × D → E`,
linear and right exact in each variable, that is universal among such functors to `k`-linear
abelian categories: composition with it identifies the right exact linear functors out of `E`
with the right exact bilinear functors out of `C × D`, natural transformations included.

`TensorCat.IsLocallyFiniteDeligneProduct k T` says that `T` is such a universal functor. The
universal property for arbitrary linear categories is `TensorCat.IsDeligneTensorProduct`.
-/

namespace TensorCat

open CategoryTheory

universe w v u

/-- A functor of two variables `T : C × D → E`, in curried form, exhibits the `k`-linear
abelian category `E` as a Deligne tensor product `C ⊠ D` of the locally finite abelian
categories `C` and `D` over `k`: the functor `T` is `k`-linear and right exact in each
variable, and for every `k`-linear abelian category `A` composition with `T` is an equivalence
from the category of `k`-linear right exact functors `E ⥤ A` to the category of functors
`C × D → A` that are `k`-linear and right exact in each variable, with natural transformations
as morphisms on both sides.  So every such functor of two variables is isomorphic to `G ∘ T`
for a right exact linear functor `G`, and the natural transformations `G ∘ T ⟶ G' ∘ T`
correspond one to one to the natural transformations `G ⟶ G'`.

Convention: the categories `C`, `D` and `E` lie in the same universes, and the test categories `A` range over the `k`-linear abelian categories in these universes.

See more: egno-tensor-categories p.32 -/
structure IsLocallyFiniteDeligneProduct (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
    {E : Type u} [Category.{v} E] [Abelian E] [Linear k E] (T : C ⥤ D ⥤ E) : Prop where
  /-- The functor is `k`-linear and right exact in each variable. -/
  isRightExactBilinear : IsRightExactBilinear k T
  /-- Composition with `T` is an equivalence from the right exact linear functors out of `E`
  onto the right exact bilinear functors out of `C × D`, for each abelian target `A`. -/
  isEquivalence (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] :
    (postcompBilinear k A T isRightExactBilinear).IsEquivalence

end TensorCat
