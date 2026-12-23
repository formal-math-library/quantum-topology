import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Classical shadows and puncture invariants of skein algebra representations

The two invariants of Bonahon and Wong of a representation of a Kauffman bracket skein algebra:
the character that the Chebyshev polynomial of the knots determines, and the scalars by which the
loops around the punctures act.
-/

noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace

namespace Canon

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The character `r` is a classical shadow of the representation `ρ`: every simple closed curve,
as a knot with the vertical framing, is sent by `ρ` to an endomorphism `x` with
`T_N(x) = -tr r(γ) • 1`, where `N` is the order of `A²` and `T_N` is the Chebyshev polynomial
with `T_0 = 2`.


-/
def IsClassicalShadow {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    [PathConnectedSpace F] {o : ManifoldOrientation I F} {x₀ : F}
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterVariety (FundamentalGroup F x₀)) : Prop :=
  ∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup F x₀), LoopRepresents γ g →
    Polynomial.aeval (ρ (mk o ℂ A γ.flatLift))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
      -CharacterVariety.traceFunction _ g r • 1

/-- The number `p` is the puncture invariant of the representation `ρ` at the puncture `v`, for
`ρ` a representation of the skein algebra of an open subset `U` of a surface: loops around `v`
exist, and `ρ` sends each of them, with the vertical framing, to `p • 1`.


-/
def IsPunctureInvariant {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {U : Opens S} {o : ManifoldOrientation I U}
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (v : S) (p : ℂ) : Prop :=
  (∃ γ : SimpleClosedCurve I U, γ.IsPeripheralAt v) ∧
    ∀ γ : SimpleClosedCurve I U, γ.IsPeripheralAt v → ρ (mk o ℂ A γ.flatLift) = p • 1

end SkeinAlgebra

end Canon

end
