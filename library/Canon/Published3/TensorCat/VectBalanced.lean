/-
The canonical balancing over the vector spaces of a bilinear functor.
-/
import Canon.Lemmas.Links3.TensorCat.VectBalancing

/-!
# Bilinear functors are balanced over the vector spaces

Let the vector spaces over `k` act on a linear category `M` from the right and on `N` from the left,
linearly and cocontinuously in the vector space. A functor on `M × N` that is linear and
cocontinuous in each variable is balanced over the vector spaces in exactly one way. So the
Deligne–Kelly product of `M` and `N` is their relative tensor product over the vector spaces.

## Main definitions

* `Published3.TensorCat.vectBalanced`: the functor with its balancing.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A functor `F` on `M × N` that is linear and cocontinuous in each variable, as a **balanced
functor over the vector spaces**: with its only coherent family of isomorphisms
`F (m ⊙ V, n) ≅ F (m, V ⊙ n)`. The vector spaces act on `M` from the right and on `N` from the left,
linearly and cocontinuously in the vector space. If `F` is a Deligne–Kelly product of `M` and `N`,
it is in this way their relative tensor product over the vector spaces.

See more: standard textbooks -/
noncomputable def vectBalanced
    (hM : ∀ m : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m))
    (hN : ∀ n : N, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n))
    (F : M ⥤ N ⥤ L) (hF : IsCocontinuousBilinear k F) :
    _root_.TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N L where
  functor := F
  isRightExactBilinear := hF.isRightExactBilinear
  balancing := (exists_vectBalancing hM hN hF).choose
  balancing_naturality := (exists_vectBalancing hM hN hF).choose_spec.1
  pentagon := (exists_vectBalancing hM hN hF).choose_spec.2.1
  triangle := (exists_vectBalancing hM hN hF).choose_spec.2.2

end Published3.TensorCat
