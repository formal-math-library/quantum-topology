import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.InducedAction

/-!
# Coinvariants of a category with a group action, and its recovery from the invariants

Let `G` be a group whose category `QCoh(G)` is dualisable.  A category with an action of `G` is a
module `D` over the monoidal category `QCoh(G)^∨`, and its coinvariants are the tensor product of
`Vect` and `D` over `QCoh(G)^∨`.  In the other direction, a module `C` over `Rep(G)` gives the
tensor product of `Vect` and `C` over `Rep(G)`, on which `G` acts.  Both are tensor products of
presentable stable infinity-categories, and both carry the action that `Vect` has besides the one
over which the tensor product is taken: of `Rep(G)` in the first case, of `G` in the second.

## Main definitions

* `CategoryTheory.MonoidalCategory.RelativeTensor p r l`: a tensor product `M ⊗_A N`.
* `CategoryTheory.MonoidalCategory.Coinvariants p v ε d`: the coinvariants of `d`.
* `CategoryTheory.MonoidalCategory.Recovery p v o c`: the category recovered from `c`.
* `CategoryTheory.MonoidalCategory.RelativeTensor.Enhancement T c`: the action on `M ⊗_A N` induced
  by an action `c` on `M`, with the two cases `CategoryTheory.MonoidalCategory.CoinvariantsEnh` and
  `CategoryTheory.MonoidalCategory.RecoveryEnh`.
-/

universe w u

open CategoryTheory Limits InfinityCat ComplementaryLemmas

variable {A B M N V : SSet.{u}}

namespace CategoryTheory.MonoidalCategory

/-- A tensor product `M ⊗_A N` over a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` that acts on `M`
from the right and on `N` from the left, by `r : M ⟶ A` and `l : N ⟶ A`.  It is a presentable stable
infinity-category with a functor `(m, n) ↦ m ⊠ n` for which `(m ⊗ a) ⊠ n` is `m ⊠ (a ⊗ n)`, with all
coherences, and which is universal among such functors to presentable stable infinity-categories
that preserve small colimits in each variable.  So its objects are built from the `m ⊠ n` by
colimits.

A DG category is taken with its underlying infinity-category.  For a monoidal DG category `A` the
tensor product of the source is one of DG categories; its underlying infinity-category is this one,
and its complexes of scalars act as in `RelativeTensor.Enhancement`.
See more: gaitsgory-sheaves-of-categories, §10.2.6.
Catalogue: rt-con-functors-coinvg-coinvg-enh. -/
structure RelativeTensor (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A) where
  /-- The infinity-category `M ⊗_A N`. -/
  carrier : SSet.{u}
  /-- The functor `(m, n) ↦ m ⊠ n`, on the two-sided bar construction. -/
  pair : pullback r l ⟶ carrier
  /-- It is universal. -/
  isStableRelativeTensor : IsStableRelativeTensor.{w} p r l pair

end CategoryTheory.MonoidalCategory

namespace ComplementaryLemmas

open CategoryTheory.MonoidalCategory

/-- A tensor product `V ⊗_A N` along a monoidal functor `f : A ⟶ V`: the right action of `A` on `V`
is `(v, a) ↦ v ⊗ f a`. -/
structure RelativeTensorAlong (p : A ⟶ NDelta.{u} 1) (v : V ⟶ NDelta.{u} 1) (f : A ⟶ V)
    (l : N ⟶ A) extends RelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra v f) l where
  /-- The functor along which the tensor product is taken is monoidal. -/
  isMonoidalFunctor : IsMonoidalFunctor p v f

end ComplementaryLemmas

namespace CategoryTheory.MonoidalCategory

variable {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- The tensor product `M ⊗_A N` as a module over a monoidal infinity-category `q : B ⟶ N(Δᵒᵖ)`
that acts on `M` by `c`, commuting with `A`: an action of `B` on `M ⊗_A N` that preserves small
colimits in each variable, with `b ⊗ (m ⊠ n)` being `(b ⊗ m) ⊠ n` compatibly with composition and
units.
See more: gaitsgory-sheaves-of-categories, §10.2.6.
Catalogue: rt-con-functors-coinvg-coinvg-enh. -/
structure RelativeTensor.Enhancement (T : RelativeTensor.{w} p r l) {q : B ⟶ NDelta.{u} 1}
    (c : ActionOnModule q p r) where
  /-- The infinity-category of the families `(b₁, …, bᵢ, t)`. -/
  total : SSet.{u}
  /-- The family `(b₁, …, bᵢ)`. -/
  toLeft : total ⟶ B
  /-- `B` acts, and preserves small colimits in each variable. -/
  isPresentablyLeftTensored : IsPresentablyLeftTensored.{w} q toLeft
  /-- The action is the one induced by the action on `M`. -/
  isInducedModuleAction : IsInducedModuleAction c T.pair toLeft

variable {v : V ⟶ NDelta.{u} 1} {f : A ⟶ V}

/-- The coinvariants `coinv_G(D) = Vect ⊗ D`, over `QCoh(G)^∨`, of a category `D` with an action
of a group `G`: here `p` is the monoidal infinity-category `QCoh(G)^∨`, `v` is `Vect` with its
tensor product, `ε : QCoh(G)^∨ ⟶ Vect` is the augmentation and `d` is `D` as a module over
`QCoh(G)^∨`.
See more: gaitsgory-sheaves-of-categories, §10.2.6.
Catalogue: rt-con-functors-coinvg-coinvg-enh. -/
abbrev Coinvariants (p : A ⟶ NDelta.{u} 1) (v : V ⟶ NDelta.{u} 1) (ε : A ⟶ V) (d : N ⟶ A) :=
  RelativeTensorAlong.{w} p v ε d

/-- The coinvariants as a module over `Rep(G)`: here `q` is the monoidal infinity-category `Rep(G)`,
and `c` is its action on `Vect`, which commutes with that of `QCoh(G)^∨`.
See more: gaitsgory-sheaves-of-categories, §10.2.6.
Catalogue: rt-con-functors-coinvg-coinvg-enh. -/
abbrev CoinvariantsEnh (T : Coinvariants.{w} p v f l) {q : B ⟶ NDelta.{u} 1}
    (c : ActionOnModule q p (rightModuleOfFunctor.toAlgebra v f)) :=
  T.toRelativeTensor.Enhancement c

/-- The category `rec_G(C) = Vect ⊗ C`, over `Rep(G)`, recovered from a module `C` over `Rep(G)`:
here `p` is the monoidal infinity-category `Rep(G)`, `v` is `Vect` with its tensor product,
`o : Rep(G) ⟶ Vect` is the forgetful functor and `c` is `C` as a module over `Rep(G)`.
See more: gaitsgory-sheaves-of-categories, §10.2.4.
Catalogue: rt-con-functors-recg-enh-oblvg-recg. -/
abbrev Recovery (p : A ⟶ NDelta.{u} 1) (v : V ⟶ NDelta.{u} 1) (o : A ⟶ V) (c : N ⟶ A) :=
  RelativeTensorAlong.{w} p v o c

/-- The recovered category with its action of `G`: here `q` is the monoidal infinity-category
`QCoh(G)^∨`, and `c` is its action on `Vect`, which commutes with that of `Rep(G)`.
See more: gaitsgory-sheaves-of-categories, §10.2.4.
Catalogue: rt-con-functors-recg-enh-oblvg-recg. -/
abbrev RecoveryEnh (T : Recovery.{w} p v f l) {q : B ⟶ NDelta.{u} 1}
    (c : ActionOnModule q p (rightModuleOfFunctor.toAlgebra v f)) :=
  T.toRelativeTensor.Enhancement c

end CategoryTheory.MonoidalCategory
