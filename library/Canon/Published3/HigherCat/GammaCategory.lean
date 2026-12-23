import Canon.HigherCat.MultiplicativeZigzag
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# Special Γ-categories

A Γ-category is a functor `P` from the finite pointed sets `⟨m⟩ = {0, …, m}` to categories; its
underlying category is `P⟨1⟩`. It is special when the Segal morphisms make `P⟨m⟩` equivalent to the
`m`-th power of `P⟨1⟩`.

## Main definitions

* `Published3.foldMap m`: the fold map `⟨m⟩ ⟶ ⟨1⟩`.
* `Published3.GammaCategory.segalFunctor P m`: the functor from `P⟨m⟩` to the power `P⟨1⟩^m`.
* `Published3.GammaCategory.IsSpecial P`: all these functors are equivalences.
-/

universe v u

namespace Published3

open CategoryTheory HigherCat

/-- The fold map `⟨m⟩ ⟶ ⟨1⟩` of finite pointed sets, which sends every element but the base point
to `1`.  It is the only active morphism from `⟨m⟩` to `⟨1⟩`.

See more: standard textbooks -/
def foldMap (m : ℕ) : @Quiver.Hom SegalGamma _ m (1 : ℕ) :=
  SegalGamma.foldMorphism m

namespace GammaCategory

variable (P : SegalGamma ⥤ Cat.{v, u})

/-- The Segal functor of a Γ-category `P` at `⟨m⟩`: the functor from `P⟨m⟩` to the `m`-tuples of
objects of `P⟨1⟩` whose components come from the `m` maps `⟨m⟩ ⟶ ⟨1⟩` that keep one element and send
every other one to the base point.

See more: lurie-ha p.167
Convention: the values of the functor `P` stand for the fibres of the source's op-fibration. -/
def segalFunctor (m : ℕ) : gammaLevel P m ⥤ (Fin m → gammaLevel P 1) :=
  gammaSegal P m

/-- A Γ-category is special when all its Segal functors are equivalences.

See more: lurie-ha p.167
Convention: the values of the functor `P` stand for the fibres of the source's op-fibration; the condition is there. -/
def IsSpecial : Prop :=
  SegalDiagram P

end GammaCategory

end Published3
