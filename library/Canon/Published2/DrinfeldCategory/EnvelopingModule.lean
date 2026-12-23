/-
Topologically free modules of a Lie algebra as modules over the series over `U(g)`.
-/
import Canon.Lemmas.Links2.DrinfeldCategory.EnvelopingAction

/-!
# Topologically free modules of a Lie algebra as modules over `U(g)[[ℏ]]`

The algebra `U(g)[[ℏ]]` of series over the enveloping algebra of a Lie algebra `g` acts on every
topologically free module of `g`.

## Main definitions

* `Published2.DrinfeldCategory.envelopingModule`: the functor from the modules of `g` to the modules
  over `U(g)[[ℏ]]`.
-/

universe u

open CategoryTheory PowerSeries TopologicallyFreeLieModule

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The functor from the topologically free modules of a Lie algebra `g` to the topologically free
modules over the algebra `U(g)[[ℏ]]`.  It changes neither the module `V[[ℏ]]` nor the maps, and a
series `∑ uₙ ℏⁿ` acts as the sum of the `uₙ` times `ℏⁿ`, where the `uₙ` in the enveloping algebra
act through the action of `g`.

See more: egno-tensor-categories p.286 -/
noncomputable def envelopingModule : TopologicallyFreeLieModule k g ⥤
    Hadic.TopologicallyFreeModule k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) where
  obj X := { V := X.V, ρ := extendSeries X.act }
  map {X Y} f :=
    ⟨f.1, FormalHom.comp_ofSeries_extend (FormalHom.comp_ofSeries_lift X.ρ Y.ρ f.1 f.2)⟩

end Published2.DrinfeldCategory
