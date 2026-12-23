import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.CobordismProgram.InvertibleTheories

/-!
# Small targets in a larger universe

A small symmetric monoidal `(∞, n)`-category is a target in every universe, by lifting its levels.
This is a fully faithful functor on the categories of targets.

## Main definitions

* `StandardForms.AnySize.liftGammaFunctor n`: the lift of `Γ`-objects, as a functor.
* `StandardForms.AnySize.liftTarget n`: the lift of targets, as a functor.
* `StandardForms.AnySize.liftTargetFullyFaithful n`: it is fully faithful.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismLurie.AnyUniverse CobordismProgram

noncomputable section

namespace StandardForms.AnySize

/-- The lift of small `Γ`-objects in n-uple simplicial spaces to a larger universe, as a functor:
on objects it is `CobordismLurie.liftGamma`. -/
def liftGammaFunctor (n : ℕ) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} n) ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})

/-- The lift of `Γ`-objects is fully faithful. -/
def liftGammaFullyFaithful (n : ℕ) : (liftGammaFunctor.{w} n).FullyFaithful :=
  (uliftFunctorFullyFaithful.{w}.whiskeringRight _).whiskeringRight _

/-- The **lift of small targets** to a larger universe, as a functor. -/
def liftTarget (n : ℕ) : Target.{0} n ⥤ Target.{w} n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ liftGammaFunctor.{w} n)
    fun C => isSymmetricMonoidalComplete_liftGamma_iff.2 C.property

/-- The lift of targets is fully faithful. -/
def liftTargetFullyFaithful (n : ℕ) : (liftTarget.{w} n).FullyFaithful where
  preimage G := ObjectProperty.homMk ((liftGammaFullyFaithful n).preimage G.hom)

end StandardForms.AnySize
