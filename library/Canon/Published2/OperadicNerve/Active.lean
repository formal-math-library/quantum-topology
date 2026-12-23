import Canon.InfinityCat.FinPointed

/-!
# Active morphisms

A map of pointed finite sets is active when it sends no element but the base point to the base
point. A morphism in the category of operators of a coloured operad, whose objects are the finite
families of colours, is active when the map of pointed finite sets beneath it is: it discards no
member of its source.

## Main definition

* `Published2.OperadicNerve.IsActive f`: the map `f` of pointed finite sets is active.
-/

universe u

open CategoryTheory InfinityCat

namespace Published2.OperadicNerve

/-- The map `f` of pointed finite sets, from `{*, 1, …, m}` to `{*, 1, …, n}`, is **active**: only
the base point of its source is sent to the base point of its target.

See more: lurie-ha p.178
Convention: the base point of the target is `none`. -/
def IsActive {m n : FinPtd.{u}} (f : m ⟶ n) : Prop :=
  ∀ i, f i ≠ none

end Published2.OperadicNerve
