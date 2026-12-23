import Canon.Published2.BimoduleTwist
import Mathlib.RepresentationTheory.FDRep

/-!
# Vector spaces as a module category over the representations of a group

The fibre functor of the category `Rep(G)` of representations of a group forgets the action of `G`.
Through this functor `Rep(G)` acts on vector spaces.

## Main definitions

* `Published2.fiberAction k G`: the module category `Vec` over `Rep(G)`.
-/

namespace Published2

open CategoryTheory MonoidalCategory

universe u v

/-- The category `Vec` of finite-dimensional vector spaces as a module category over the category
`Rep(G)` of finite-dimensional representations of `G`, by the fibre functor: a representation `X`
sends a vector space `m` to `X ⊗ m`, where the action of `G` on `X` is forgotten.

Convention: `G` is any group, where the source takes a finite-dimensional Hopf algebra, such as the group algebra of a finite group.

See more: egno-tensor-categories p.176
See more: egno-tensor-categories p.177 -/
@[instance_reducible]
noncomputable def fiberAction (k : Type u) [Field k] (G : Type v) [Group G] :
    MonoidalLeftAction (FDRep k G) (FGModuleCat.{u} k) :=
  BimoduleTwist.restrictLeft (Action.forget (FGModuleCat.{u} k) G) (FGModuleCat.{u} k)

end Published2
