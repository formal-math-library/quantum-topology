import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding

/-!
# Turns of a function along cycle classes of loops

A nowhere vanishing complex function gives a homomorphism on first homology whose value on the
class of a loop is the increase of any logarithm along the loop. So a loop along which some
function turns is not homologically trivial, and homologous loops have equal increases.

## Main results

* `Canon.exists_increaseHom`;
* `Canon.loopCycleClass_ne_zero_of_increase`.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The increase of a logarithm of a function along loops is a homomorphism on first homology. -/
theorem exists_increaseHom (f : C(X, {z : ℂ // z ≠ 0})) :
    ∃ φ : singularHomology 1 X →+ ℂ, ∀ {x : X} (p : Path x x) (L : C(I, ℂ)),
      (∀ t, Complex.exp (L t) = f (p t)) → φ (loopCycleClass p) = L 1 - L 0 := by
  refine ⟨RelativeCohomologyOne.toHomologyHom
    (CircleWinding.logClass f subsingleton_empty (AddMonoidHom.id ℂ)), fun {x} p L hL => ?_⟩
  refine ((RelativeCohomologyOne.toHomologyHom_cycleClass _ _).trans
    (evalChain_toChain _ _)).trans ?_
  show logIncrement f (Hurewicz.pathSimplex p) 0 1 = _
  rw [logIncrement_eq f _ (L.comp (stdSimplexHomeomorphUnitInterval :
    C(stdSimplex ℝ (Fin 2), I))) fun q => hL _]
  simp [simplexVertex]

/-- A loop along which the logarithm of some function increases has a non-zero class. -/
theorem loopCycleClass_ne_zero_of_increase (f : C(X, {z : ℂ // z ≠ 0})) {x : X} (p : Path x x)
    (L : C(I, ℂ)) (hL : ∀ t, Complex.exp (L t) = f (p t)) (h : L 1 ≠ L 0) :
    loopCycleClass p ≠ 0 := fun h0 => by
  obtain ⟨φ, hφ⟩ := exists_increaseHom f
  have := hφ p L hL
  rw [h0, map_zero] at this
  exact h (sub_eq_zero.1 this.symm)

end Canon

end
