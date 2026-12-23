import Canon.CobordismLurie.AnyUniverse

/-!
# Maps of small `Γ`-objects in the universe of the target

Bordisms and their completions are small, while the target of a field theory may lie in any
universe `w`. `CobordismLurie.liftGamma` lifts the small objects; this file lifts the maps between
them, so that theories on the lifted objects can be restricted along them.

## Main definitions

* `StandardForms.AnySize.liftGammaMap k`: the map of lifted `Γ`-objects given by a small map `k`.
-/

universe w

open CategoryTheory HigherCat CobordismLurie

namespace StandardForms.AnySize

/-- The map of `Γ`-objects in the universe `w` given by a map `k : A ⟶ B` of small `Γ`-objects in
`n`-uple simplicial spaces: at every level of every value it sends the lift of a simplex `x` to
the lift of `k x`.

See more: standard textbooks
Convention: small objects and the maps between them enter a larger universe through Mathlib's lifting functor, applied level by level. -/
def liftGammaMap {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (k : A ⟶ B) :
    liftGamma.{w} A ⟶ liftGamma.{w} B :=
  Functor.whiskerRight k ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})

end StandardForms.AnySize
