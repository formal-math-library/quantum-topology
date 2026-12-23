import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Other.Proofs.Skein.SpinStructure

/-!
# Trace homomorphisms from skein algebras at `±1` to character rings

At `A = -1` the skein algebra of a surface maps to the functions on the character variety by
sending a loop to minus its trace; at `A = 1` a spin structure gives the signs.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace SkeinAlgebra

/-- An algebra map from the skein algebra of a connected surface at `ε = 1` to the coordinate ring
of the character variety is the trace homomorphism of a spin structure `σ` when it sends each
simple loop to its trace function times the sign of its velocities in `σ`.


-/
def IsSpinTraceHom {o : ManifoldOrientation I F} {ε : ℂˣ} (x : F) {v₀ : NonzeroTangent I F}
    (σ : SpinStructure v₀)
    (e : SkeinAlgebra o ℂ ε →ₐ[ℂ] CharacterVariety.coordinateRing (FundamentalGroup F x)) : Prop :=
  ε = 1 ∧ Module.finrank ℝ E = 2 ∧ ∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup F x)
    (g' : FundamentalGroup (NonzeroTangent I F) v₀),
    LoopRepresents γ g → LoopRepresents γ.velocityLift g' →
      (e (γ.skein o ℂ ε)).1 = ((σ.sign g' : ℤ) : ℂ) • CharacterVariety.traceFunction _ g

/-- An algebra map from the skein algebra of a connected surface at `ε = ±1` to the coordinate
ring of the character variety of the fundamental group is a trace homomorphism when it sends each
simple loop to minus its trace function at `ε = -1`, and at `ε = 1` when it is the trace
homomorphism of some spin structure.


-/
def IsTraceHom {o : ManifoldOrientation I F} {ε : ℂˣ} (x : F)
    (e : SkeinAlgebra o ℂ ε →ₐ[ℂ] CharacterVariety.coordinateRing (FundamentalGroup F x)) : Prop :=
  Module.finrank ℝ E = 2 ∧ PathConnectedSpace F ∧
    (ε = -1 ∧ (∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup F x), LoopRepresents γ g →
      (e (γ.skein o ℂ ε)).1 = -CharacterVariety.traceFunction _ g) ∨
    ∃ (v₀ : NonzeroTangent I F) (σ : SpinStructure v₀), IsSpinTraceHom x σ e)

end SkeinAlgebra

end Canon
