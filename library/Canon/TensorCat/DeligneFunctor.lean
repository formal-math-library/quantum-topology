/-
The Deligne tensor product of two right exact linear functors.
-/
import Canon.TensorCat.DeligneTensor

/-!
# The Deligne tensor product of functors

Let `T : C × D → E` and `T' : C' × D' → E'` be Deligne tensor products of `k`-linear
categories, and let `F : C ⥤ C'` and `G : D ⥤ D'` be right exact linear functors. The functor
of two variables `(V, W) ↦ T' (F V, G W)` is right exact and linear in each variable, so it
factors through `T` by a right exact linear functor `E ⥤ E'`, unique up to a unique
isomorphism: the Deligne tensor product `F ⊠ G`.

`CategoryTheory.Abelian.IsDeligneTensorOfFunctors k T T' F G H` says that `H` is such a
functor. No functor is chosen: the predicate determines `H` up to isomorphism.
-/

namespace CategoryTheory.Abelian

open TensorCat

universe w v u

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
variable {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
variable {D' : Type u} [Category.{v} D'] [Preadditive D'] [Linear k D']
variable {E' : Type u} [Category.{v} E'] [Preadditive E'] [Linear k E']

/-- The functor `H : E ⥤ E'` is a Deligne tensor product `F ⊠ G` of the functors `F : C ⥤ C'`
and `G : D ⥤ D'`, where the functors of two variables `T : C × D → E` and `T' : C' × D' → E'`
exhibit `E` as a Deligne tensor product `C ⊠ D` and `E'` as a Deligne tensor product
`C' ⊠ D'` over the field `k`: the functors `F`, `G` and `H` are `k`-linear and right exact,
and the composite of `T` with `H` is isomorphic to the functor `(V, W) ↦ T' (F V, G W)`,
naturally in `V` and `W`.

Convention: the functors of two variables are given in curried form. The source takes `C`,
`C'`, `D` and `D'` locally finite abelian; here they are any `k`-linear categories for which
`T` and `T'` are Deligne tensor products.

See more: egno-tensor-categories p.33 -/
structure IsDeligneTensorOfFunctors (T : C ⥤ D ⥤ E) (T' : C' ⥤ D' ⥤ E') (F : C ⥤ C')
    (G : D ⥤ D') (H : E ⥤ E') : Prop where
  /-- The functor `T` exhibits `E` as a Deligne tensor product of `C` and `D`. -/
  source : IsDeligneTensorProduct k T
  /-- The functor `T'` exhibits `E'` as a Deligne tensor product of `C'` and `D'`. -/
  target : IsDeligneTensorProduct k T'
  /-- The first functor is right exact and `k`-linear. -/
  left : IsRightExactLinear k F
  /-- The second functor is right exact and `k`-linear. -/
  right : IsRightExactLinear k G
  /-- The functor `H` is right exact and `k`-linear. -/
  isRightExactLinear : IsRightExactLinear k H
  /-- The functor `(V, W) ↦ H (T (V, W))` is isomorphic to `(V, W) ↦ T' (F V, G W)`. -/
  nonempty_iso : Nonempty (T ⋙ (Functor.whiskeringRight D E E').obj H ≅
    F ⋙ T' ⋙ (Functor.whiskeringLeft D D' E').obj G)

end CategoryTheory.Abelian
