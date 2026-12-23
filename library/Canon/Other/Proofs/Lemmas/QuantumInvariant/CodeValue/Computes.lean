import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The number of a manifold read from a code

A code of a three-manifold is the crossing code of two transverse families of disjoint circles on
an oriented surface in it, each containing a maximal cut system that cuts its side into balls.
The families may be larger than the systems: each further circle multiplies the value by the
factor of an empty circle.

## Main definitions

* `Canon.CodeDiagram`: a diagram of a manifold with a given code;
* `Canon.CodeValue.normalised`: the value of a code divided by the factors;
* `Canon.CodeValue.Computes`: a number is read from some diagram of the manifold.
-/

noncomputable section

namespace Canon

open Set Function Topology Floer.Heegaard
open scoped Manifold ContDiff

/-- A diagram of `M` with code `c`, of genus `g`: the lower circles contain a system bounding discs
in the side `low`, the upper ones a system bounding discs in the side `high`, and a positive frame
of the surface followed by a normal from `low` to `high` is positive. -/
structure CodeDiagram (M : ClosedOrientedManifold 3) {g₁ g' n : ℕ} (c : CrossingCode g₁ g' n)
    (g : ℕ) where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  connectedSpace : ConnectedSpace surface.carrier
  /-- The lower circles. -/
  lowerCurve : Fin g' → SimpleClosedCurve (𝓡 2) surface.carrier
  /-- The upper circles. -/
  upperCurve : Fin g₁ → SimpleClosedCurve (𝓡 2) surface.carrier
  pairwise_disjoint_lower : Pairwise fun i j => Disjoint (lowerCurve i).range (lowerCurve j).range
  pairwise_disjoint_upper : Pairwise fun i j => Disjoint (upperCurve i).range (upperCurve j).range
  isTransverse : ∀ i j, (lowerCurve j).IsTransverse (upperCurve i)
  /-- The times of the crossings on the lower circles. -/
  lowerTime : Fin n → ℝ
  /-- The times of the crossings on the upper circles. -/
  upperTime : Fin n → ℝ
  isCrossingCode : Kuperberg.IsCrossingCode surface.orientation lowerCurve upperCurve c.upper
    c.lower c.isPositive lowerTime upperTime
  /-- The system among the lower circles. -/
  lowerSystem : CutVertex g surface.carrier
  /-- The system among the upper circles. -/
  upperSystem : CutVertex g surface.carrier
  /-- The places of the lower system. -/
  lowerIndex : Fin g → Fin g'
  /-- The places of the upper system. -/
  upperIndex : Fin g → Fin g₁
  lowerCurve_lowerIndex : ∀ i, lowerCurve (lowerIndex i) = lowerSystem.curve i
  upperCurve_upperIndex : ∀ i, upperCurve (upperIndex i) = upperSystem.curve i
  /-- The embedding of the surface. -/
  incl : surface.carrier → M.carrier
  /-- The side of the lower circles. -/
  low : Set M.carrier
  /-- The side of the upper circles. -/
  high : Set M.carrier
  isEmbedding_incl : IsEmbedding incl
  isClosed_low : IsClosed low
  isClosed_high : IsClosed high
  union_eq_univ : low ∪ high = univ
  range_incl : range incl = low ∩ high
  cuttingMap_low :
    Nonempty (CuttingMap low (low ∩ high) fun i => incl '' (lowerSystem.curve i).range)
  cuttingMap_high :
    Nonempty (CuttingMap high (low ∩ high) fun i => incl '' (upperSystem.curve i).range)
  boundsDiscSystem_low :
    BoundsDiscSystem low (low ∩ high) fun i => incl '' (lowerSystem.curve i).range
  boundsDiscSystem_high :
    BoundsDiscSystem high (low ∩ high) fun i => incl '' (upperSystem.curve i).range
  areOrientedHomeomorphic : ∀ (M' : ClosedOrientedManifold 3) (N : SplittingNode M')
    (φ : surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier)
    (Ψ : M'.carrier ≃ₜ M.carrier),
    IsOrientationPreserving surface.orientation N.middle.surface.orientation φ →
    (∀ p, Ψ (N.middle.collar (φ p, 0)) = incl p) → Ψ '' closure N.middle.lowSide = low →
    Ψ '' N.middle.lowSideᶜ = high → AreOrientedHomeomorphic M'.orientation M.orientation

namespace CodeValue

variable {k : Type*} [Field k] (E : CodeValue k)

/-- The value of a code divided by the factors of genus `g` and of the circles beyond the genus. -/
def normalised {g₁ g' n : ℕ} (c : CrossingCode g₁ g' n) (g : ℕ) : k :=
  E.value c / (E.lowerFactor ^ (g' - g) * E.upperFactor ^ (g₁ - g) * E.handleFactor ^ g)

/-- The number `x` is read from some diagram of `M`. -/
def Computes (M : ClosedOrientedManifold 3) (x : k) : Prop :=
  ∃ (g₁ g' n : ℕ) (c : CrossingCode g₁ g' n) (g : ℕ),
    Nonempty (CodeDiagram M c g) ∧ x = E.normalised c g

variable {E}

/-- A diagram gives a number. -/
theorem computes_normalised {M : ClosedOrientedManifold 3} {g₁ g' n : ℕ}
    {c : CrossingCode g₁ g' n} {g : ℕ} (D : CodeDiagram M c g) :
    E.Computes M (E.normalised c g) :=
  ⟨g₁, g', n, c, g, ⟨D⟩, rfl⟩

end CodeValue

end Canon

end
