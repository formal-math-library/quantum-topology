/-
Tests for `Canon.Published2.BalancedFunctor`.
-/
import Canon.Published2.BalancedFunctor
import Canon.TensorCat.BalancedCategory

/-!
# Tests for the balancing as a natural isomorphism

* A transformation between balanced functors is balanced exactly when the square with the two
  natural isomorphisms commutes.
* For the action of `C` on a left module category, as a balanced functor, the natural isomorphism
  is the associator of the action.
-/

namespace Published2.BalancedFunctorSanity

open CategoryTheory MonoidalCategory Published2.BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The component at `m`, `c`, `n` is the balancing there. -/
theorem hom_app_app_app (F : TensorCat.BalancedFunctor k C M N L) (m : M) (c : C) (n : N) :
    (((balancingNatIso F).hom.app m).app c).app n = (F.balancing m c n).hom :=
  rfl

/-- A natural transformation is balanced exactly when it commutes with the two balancings, as
transformations of functors of three variables. -/
theorem exists_natTrans_eq_iff {F G : TensorCat.BalancedFunctor k C M N L}
    (η : F.functor ⟶ G.functor) :
    (∃ θ : TensorCat.BalancedFunctor.Hom F G, θ.natTrans = η) ↔
      (balancingNatIso F).hom ≫
          (bifunctorComp₂₃Functor.map η).app (MonoidalLeftAction.curriedAction C N) =
        (bifunctorComp₁₂Functor.obj (MonoidalRightAction.curriedAction C M).flip).map η ≫
          (balancingNatIso G).hom := by
  constructor
  · rintro ⟨θ, rfl⟩
    ext m c n
    exact θ.comm m c n
  · intro h
    exact ⟨⟨η, fun m c n => congrArg (fun t => ((t.app m).app c).app n) h⟩, rfl⟩

/-- For the action of `C` on a left module category the natural isomorphism is the associator. -/
theorem hom_ofLeftAction [Preadditive C] [Linear k C]
    (h : TensorCat.IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    (balancingNatIso (TensorCat.BalancedFunctor.ofLeftAction k C N h)).hom =
      (MonoidalLeftAction.actionAssocNatIso C N).hom :=
  rfl

end Published2.BalancedFunctorSanity
