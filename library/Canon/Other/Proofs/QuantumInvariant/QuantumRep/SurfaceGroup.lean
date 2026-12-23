import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.Surface.PointPush

/-!
# Quantum representations of surface groups

Pushing one coloured point around the loops of a surface turns the quantum representation with
one coloured point into a projective representation of the fundamental group.

## Main definitions

* `Canon.QuantumRep.IsSurfaceGroupImage`: the image of a loop class for all colours of a level.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tuple `ρ`, one projective operator for each SU(2) colour `n ≤ r - 2` of the point `x₀`, is
the image of the loop class `γ` under the quantum representation of the surface group at the
parameter `A`, where `r ≥ 2` is the order of `A ^ 4`: the surface is closed and oriented, and each
entry is the action of one mapping class pushing `x₀` along `γ`.


-/
def IsSurfaceGroupImage (o : ManifoldOrientation I M) (x₀ : M) (A : ℂˣ)
    (γ : FundamentalGroup M x₀)
    (ρ : (n : suTwoColours (orderOf (A ^ 4))) →
      (ColouredOperatorAlgebra o ℂ A (P := {x₀}) (fun _ => n) ≃ₐ[ℂ]
        ColouredOperatorAlgebra o ℂ A (P := {x₀}) (fun _ => n))) : Prop :=
  (∃ g, IsSurfaceOfType g 0 M) ∧ 2 ≤ orderOf (A ^ 4) ∧
    ∃ (φ : M ≃ₘ⟮I, I⟯ M) (f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)),
      IsPointPush x₀ γ φ ∧ (∀ x, (f : M ≃ₜ M) x = φ x) ∧
        ∀ n : suTwoColours (orderOf (A ^ 4)), ∃ h : MappingClassGroup.mk o _ f ∈
            colourPreservingSubgroup o (P := {x₀}) (fun _ => (n : ℕ)),
          ρ n = colouredQuantumRepresentation o ℂ A (P := {x₀}) (fun _ => n) ⟨_, h⟩

end Canon.QuantumRep

end
