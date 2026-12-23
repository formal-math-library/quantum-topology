/-
Composites of decorated cobordisms that carry the Lagrangian subspaces.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Square

/-!
# Composites of cobordisms that carry the Lagrangian subspaces

Carrying through a gluing is carrying through the pieces one after the other, so a composite of
two cobordisms that carry the Lagrangian subspaces carries them, and its weight is the sum.

## Main results

* `BordismPresentation.ModularFunctor.CarriesLagrangians.isGluing`.
-/

open BordismB DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C] {R S U : DecoratedSurface C}

/-- **A composite of cobordisms that carry the Lagrangian subspaces carries them.** -/
theorem CarriesLagrangians.isGluing {M : DecoratedCobordism R S} {N : DecoratedCobordism S U}
    {X : DecoratedCobordism R U} (hM : CarriesLagrangians M) (hN : CarriesLagrangians N)
    (hX : M.IsGluing N X) : CarriesLagrangians X := by
  obtain ⟨_, _, hg, -⟩ := hX
  exact ⟨(hg.pushLagrangian_eq _).trans (by rw [hM.1, hN.1]),
    (hg.pullLagrangian_eq _).trans (by rw [hN.2, hM.2])⟩

end BordismPresentation.ModularFunctor

end
