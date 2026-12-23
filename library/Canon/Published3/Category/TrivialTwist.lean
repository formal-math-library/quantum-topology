import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

/-!
# The trivial twist of a symmetric monoidal category

## Main definitions

* `Published3.TrivialTwist.balanced C`: a symmetric monoidal category as a balanced one.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.TrivialTwist

/-- A symmetric monoidal category made a balanced one by the trivial twist: the twist of every
object is its identity, which is a twist because the double braiding is the identity.

A symmetric monoidal category can carry other twists.

See more: barenz-barrett-dichromatic-state-sum p.13 -/
abbrev balanced (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    BalancedCategory C where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp

end Published3.TrivialTwist
