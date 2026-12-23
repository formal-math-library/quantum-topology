/-
The balancing of a balanced functor as a natural isomorphism.
-/
import Canon.TensorCat.Balanced
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# The balancing as a natural isomorphism

A balanced functor `F` on the product of a right module category `M` and a left module category `N`
over `C` comes with isomorphisms `F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)`.  They are natural in all three
variables, so that they are one isomorphism between functors of three variables.

## Main definitions

* `Published2.BalancedFunctor.balancingNatIso F`: the balancing of `F` as a natural isomorphism.
-/

namespace Published2.BalancedFunctor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balancing of a `C`-balanced functor `F` from `M × N` to `L` as a *natural isomorphism* from
the functor `(m, c, n) ↦ F (m ⊙ᵣ c, n)` to the functor `(m, c, n) ↦ F (m, c ⊙ₗ n)` of three
variables.

See more: dsps-dualizable-tensor-categories p.41
Convention: functors of several variables are given in curried form. -/
@[simps!]
def balancingNatIso (F : TensorCat.BalancedFunctor k C M N L) :
    bifunctorComp₁₂ (MonoidalRightAction.curriedAction C M).flip F.functor ≅
      bifunctorComp₂₃ F.functor (MonoidalLeftAction.curriedAction C N) :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun c => NatIso.ofComponents (F.balancing m c) fun h =>
        show (F.functor.obj (m ⊙ᵣ c)).map h ≫ _ = _ ≫ (F.functor.obj m).map (c ⊴ₗ h) by
          simpa using F.balancing_naturality (𝟙 m) (𝟙 c) h)
      fun g => by
        ext n
        change (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m _ n).hom =
          (F.balancing m _ n).hom ≫ (F.functor.obj m).map (g ⊵ₗ n)
        simpa using F.balancing_naturality (𝟙 m) g (𝟙 n))
    fun f => by
      ext c n
      change (F.functor.map (f ⊵ᵣ c)).app n ≫ (F.balancing _ c n).hom =
        (F.balancing _ c n).hom ≫ (F.functor.map f).app (c ⊙ₗ n)
      simpa using F.balancing_naturality f (𝟙 c) (𝟙 n)

end Published2.BalancedFunctor
