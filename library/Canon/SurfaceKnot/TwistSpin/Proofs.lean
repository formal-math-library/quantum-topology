/-
Proof that the 2-twist-spun trefoil is not invertible.
-/
import Canon.SurfaceKnot.TwistSpin.Statements
import Canon.SurfaceKnot.TwistSpin.Proofs.Model
import Canon.SurfaceKnot.Basic.Proofs.Equivalent
import Canon.SurfaceKnot.StateSum.Proofs
import Canon.Lemmas.SurfaceKnot.TwistSpun.StateSum

/-!
# The 2-twist-spun trefoil is not invertible: proof

A twist spin of a trefoil is equivalent to an explicit model, whose diagram has eight triple
points; its state sum and that of the reversed model differ.
-/

open scoped Manifold ContDiff
open Quandle Multiplicative

namespace SurfaceKnot

-- The numerals of the statement are those of the ring `ZMod 3`, not of the field.
attribute [local instance 10] DivisionRing.toRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring

local instance : Fintype (Dihedral 3) := inferInstanceAs (Fintype (ZMod 3))

local instance : DecidableEq (Dihedral 3) := inferInstanceAs (DecidableEq (ZMod 3))

/-- The function `θ` is a `3`-cocycle of `R₃`. -/
theorem isThreeCocycle_dihedralThreeCocycle : IsThreeCocycle dihedralThreeCocycle :=
  ⟨by decide, by decide +kernel⟩

/-- The state sum is the same for surface-knots with generic projections that are equivalent. -/
theorem Equivalent.stateSum_eq {X : Type} [Quandle X] [Finite X] {G : Type} [CommGroup G]
    {θ : X → X → X → G} (hθ : IsThreeCocycle θ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {K K' : SurfaceKnot M}
    (h : K.Equivalent K') (hK : K.HasGenericProjection) (hK' : K'.HasGenericProjection) :
    K.stateSum θ = K'.stateSum θ :=
  (stateSum_invariant_proved θ hθ K K').2.2 h.ambientIsotopic hK hK'

/-- **The quandle `3`-cocycle invariant shows that the 2-twist-spun trefoil is not invertible.**

Route: the published proof counts colours and signs in a drawn diagram of the twist spin and quotes
that `θ` is a cocycle, that the state sum is invariant under moves, and Roseman's theorem that the
moves suffice. Here `SurfaceKnot.TwistSpun.exists_model` replaces the drawn diagram by an explicit
equivalent model, `SurfaceKnot.TwistSpun.IsModel.hasGenericProjection` and
`SurfaceKnot.TwistSpun.IsModel.stateSum_eq` compute its state sum and that of its reverse. The
cocycle is `SurfaceKnot.isThreeCocycle_dihedralThreeCocycle`, and
`SurfaceKnot.stateSum_invariant_proved` with `SurfaceKnot.Equivalent.ambientIsotopic` gives the
invariance. Departure: Roseman's theorem is not used, an isotopy in general position takes the place
of the moves. -/
theorem twistSpunTrefoil_not_isInvertible_proved (c : TwistSpinArc)
    (hc : c.knot.IsotopicB Knot.leftTrefoil ∨ c.knot.IsotopicB Knot.rightTrefoil) :
    IsThreeCocycle dihedralThreeCocycle ∧
      ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsTwistSpin 2 c K ∧
          (∃ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            K.Equivalent L ∧ L.HasGenericProjection) ∧
          (∀ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            L.HasGenericProjection →
              (K.Equivalent L → L.stateSum dihedralThreeCocycle =
                MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6) ∧
              (K.reverse.Equivalent L → L.stateSum dihedralThreeCocycle =
                MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3)) 6)) ∧
          ¬ K.IsInvertible := by
  have hθ := isThreeCocycle_dihedralThreeCocycle
  obtain ⟨K, L, htwist, hL, hL', hKL, hKL'⟩ := TwistSpun.exists_model c hc
  have hplus := hL.stateSum_eq (pos := true) (by simp)
  have hminus := hL'.stateSum_eq (pos := false) (by simp)
  simp only [if_true, Bool.false_eq_true, if_false] at hplus hminus
  have hg := hL.hasGenericProjection
  have hg' := hL'.hasGenericProjection
  refine ⟨hθ, K, htwist, ⟨L, hKL, hg⟩, fun L₁ h₁ => ⟨fun e => ?_, fun e => ?_⟩, fun hinv => ?_⟩
  · rw [(e.symm.trans hKL).stateSum_eq hθ h₁ hg, hplus]
  · rw [(e.symm.trans hKL').stateSum_eq hθ h₁ hg', hminus]
  · have heq := (hKL.symm.trans (Equivalent.trans hinv hKL')).stateSum_eq hθ hg hg'
    rw [hplus, hminus] at heq
    have h1 := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 3)) =>
      f.coeff (ofAdd (1 : ZMod 3))) heq
    simp [show ofAdd (1 : ZMod 3) ^ 2 ≠ ofAdd (1 : ZMod 3) by decide] at h1

end SurfaceKnot
