/-
The double dual of a 2-morphism between biadjoint 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Biadjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The double dual of a 2-morphism

A 2-morphism `α : f ⟶ f'` between 1-morphisms with right adjoints has a dual `α* : g' ⟶ g`, its
mate. If the adjoints are two-sided, `α*` has a dual `α** : f ⟶ f'` in turn: in terms of string
diagrams the 2-morphism has made a full turn. The cyclic 2-morphisms are those with `α** = α`.

## Main definitions

* `Published2.Biadjunction.doubleDual`: the bijection `α ↦ α**` of the 2-morphisms from `f` to `f'`.
-/

namespace Published2.Biadjunction

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- The *double dual* `α**` of a 2-morphism `α : f ⟶ f'`, where `f` is biadjoint to `g` and `f'` to
`g'`. The dual `α* : g' ⟶ g` is the mate of `α` for the adjunctions `f' ⊣ g'` and `f ⊣ g`, and `α**`
is the mate of `α*` for the adjunctions `g ⊣ f` and `g' ⊣ f'`. It depends on the four adjunctions,
and `α` is cyclic for them when `α** = α`.

See more: lauda-categorification-quantum-sl2 p.23
See more: standard textbooks -/
def doubleDual (D : Biadjunction f g) (D' : Biadjunction f' g') : (f ⟶ f') ≃ (f ⟶ f') :=
  (conjugateEquiv D'.rightAdj D.rightAdj).trans (conjugateEquiv D.leftAdj D'.leftAdj)

end Published2.Biadjunction
