/-
Anyonic teleportation by adaptive measurements.
-/
import Canon.Anyon.MeasurementOnly.Teleportation

/-!
# Anyonic teleportation

Three anyons `A`, `B`, `C` have the charges `a`, `a*`, `a`.  Two neighbouring ones are in the
vacuum, and the third one carries a state, which may be entangled with other anyons.  Measurements
of the charges of the pairs `A B` and `B C` can move this state to the other end of the row.

* `Published.Anyon.Teleports p P i`: the protocol `P` teleports the state away from the anyon that
  does not belong to the pair `i`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Anyon

namespace Published.Anyon

/-- An adaptive protocol `P` of charge measurements of the pairs `A B` and `B C` of three anyons of
charges `a`, `a*`, `a` *teleports* the state of an anyon, starting with the pair `i` in the vacuum:
whatever the state `ψ` of the remaining anyon and of the other anyons `y`, the protocol ends after
finitely many measurements on average, and then the other pair is in the vacuum and the anyon that
is left carries the state `ψ`, up to a phase that depends only on the outcomes of the measurements.

Convention: the pair `A B` is `true` and the pair `B C` is `false`, as in `Anyon.teleportState`; the expected number of measurements is finite, so that the protocol ends with probability one.

See more: bfn-measurement-only-topological p.4
See more: bfn-measurement-only-topological p.5 -/
def Teleports {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)
    (P : AdaptiveProtocol Bool (SimpleClass C)) (i : Bool) : Prop :=
  ∃ θ : List (SimpleClass C) → ℝ, ∀ (y t : C) [Simple t] (ψ : t ⟶ y ⊗ a), IsUnitState ψ →
    P.expectedSteps stateInner (teleportPairProj p) (teleportState p i ψ) < ⊤ ∧
    ∀ h, P.HaltsWith stateInner (teleportPairProj p) h (teleportState p i ψ) →
      P.finalState stateInner (teleportPairProj p) h (teleportState p i ψ) =
        Complex.exp (θ h * Complex.I) • teleportState p (!i) ψ

end Published.Anyon
