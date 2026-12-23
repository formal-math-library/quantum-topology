import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Oriented connected sums of smooth manifolds

The connected sum is an open gluing: from each summand the centre of an embedded copy of `ℝⁿ` is
removed, one copy preserving and the other reversing orientation, and the two punctured unit balls
are identified by reversing the radius. The summands and the sum may have boundary: they are
modelled on any models with corners on `ℝⁿ`, and embedded copies of `ℝⁿ` lie in the interior.

## Main definitions

* `Canon.IsOrientedDisc o i`: `i` is an embedded copy of `ℝⁿ` preserving orientation;
* `Canon.IsOrientedConnectedSumBy`: discs and maps exhibiting a connected sum;
* `Canon.IsOrientedConnectedSum o₁ o₂ o`: the relation of being a connected sum.
-/

noncomputable section

open Set Metric Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {H₁ H₂ H : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M₁ M₂ M : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An embedded copy of `ℝⁿ` in an oriented manifold, preserving orientation: a smooth open
embedding with invertible differential that sends the standard frame to positive frames.

-/
structure IsOrientedDisc (o : ManifoldOrientation I M)
    (i : EuclideanSpace ℝ (Fin n) → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding i
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) I ∞ i
  orientation : ∀ v, IsPositiveFrame (o.orient (i v)) fun j =>
    differential (𝓡 n) I i v (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin j) 1)

/-- The manifold with the point `x` removed, as an open subset. -/
def puncturedAt {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    TopologicalSpace.Opens M :=
  ⟨{x}ᶜ,
    have := I.isClosedEmbedding.isEmbedding.t1Space
    have := ChartedSpace.t1Space H M
    isOpen_compl_singleton⟩

/-- The maps `i₁`, `i₂`, `ψ₁`, `ψ₂` exhibit the oriented manifold `M` as the connected sum of `M₁`
and `M₂`: `M` is covered by the images of the two summands punctured at the centres of the discs,
embedded diffeomorphically onto open subsets and preserving orientation, and the only
identifications between them are `i₁ (t u)` with `i₂ ((1 - t) u)` for unit vectors `u` and
`0 < t < 1`.

-/
structure IsOrientedConnectedSumBy (o₁ : ManifoldOrientation I₁ M₁)
    (o₂ : ManifoldOrientation I₂ M₂) (o : ManifoldOrientation I M)
    (i₁ : EuclideanSpace ℝ (Fin n) → M₁) (i₂ : EuclideanSpace ℝ (Fin n) → M₂)
    (ψ₁ : puncturedAt I₁ (i₁ 0) → M) (ψ₂ : puncturedAt I₂ (i₂ 0) → M) : Prop where
  disc₁ : IsOrientedDisc o₁ i₁
  disc₂ : IsOrientedDisc (-o₂) i₂
  isLocalDiffeomorph₁ : IsLocalDiffeomorph I₁ I ∞ ψ₁
  isLocalDiffeomorph₂ : IsLocalDiffeomorph I₂ I ∞ ψ₂
  injective₁ : Function.Injective ψ₁
  injective₂ : Function.Injective ψ₂
  orientation₁ : IsOrientationPreserving (o₁.restrict (puncturedAt I₁ (i₁ 0))) o ψ₁
  orientation₂ : IsOrientationPreserving (o₂.restrict (puncturedAt I₂ (i₂ 0))) o ψ₂
  cover : range ψ₁ ∪ range ψ₂ = univ
  eq_iff : ∀ p q, ψ₁ p = ψ₂ q ↔
    ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      (p : M₁) = i₁ (t • u) ∧ (q : M₂) = i₂ ((1 - t) • u)

/-- The oriented manifold `M` is an oriented connected sum `M₁ # M₂` of connected oriented
manifolds: some discs and maps exhibit it as one.

-/
def IsOrientedConnectedSum (o₁ : ManifoldOrientation I₁ M₁)
    (o₂ : ManifoldOrientation I₂ M₂) (o : ManifoldOrientation I M) : Prop :=
  ConnectedSpace M₁ ∧ ConnectedSpace M₂ ∧
    ∃ i₁ i₂ ψ₁ ψ₂, IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂

end Canon
