import Canon.Published2.LorentzModel.Representation
import Canon.Published2.StraightSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The volume of a group chain

A representation of a group by isometries of hyperbolic 3-space and a point of this space, or a
point at infinity, turn the simplices of the group into straight simplices, whose volumes give the
volume of a chain of the group.

## Main definitions

* `Published2.ChainVolume.chainVolume ρ x`: the volume of the three-dimensional chains of a group.
-/

noncomputable section

open Published2.LorentzModel Published2.StraightSimplex

namespace Published2.ChainVolume

/-- The **volume of the chains** of a group `Γ` that acts on hyperbolic 3-space by the isometries
`ρ g`. Fix a point `x` of hyperbolic space or at infinity. A simplex `(g₀, g₁, g₂, g₃)` of the group
has the signed volume of the straight simplex with the vertices `ρ(g₀) x, …, ρ(g₃) x`, which is
positive if this simplex agrees with the orientation of hyperbolic space, and a chain has the
corresponding sum, with its coefficients.

See more: neumann-yang-bloch-invariants-hyperbolic p.9
Convention: chains are homogeneous, with coefficients in any ring over which the real numbers are a module, as the integers; the point is given by a vector on its ray in Minkowski space, as the vertices of `StraightSimplex.signedVolume`. -/
def chainVolume {R Γ : Type*} [Semiring R] [Module R ℝ] [Group Γ]
    (ρ : Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) (x : Fin 4 → ℝ) :
    ((Fin 4 → Γ) →₀ R) →ₗ[R] ℝ :=
  Finsupp.linearCombination R fun g =>
    signedVolume fun i => (lorentzRepresentation (ρ (g i))).1 x

end Published2.ChainVolume

end
