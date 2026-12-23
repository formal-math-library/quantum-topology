import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.PositiveDimensionSurface
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SmallManifold
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Manifold.ThreeManifold.Small
import Mathlib.Analysis.Complex.Basic

/-!
# Proof: skein modules of small 3-manifolds at `A = -1`

A small manifold has no component of positive dimension in its character varieties, so that its
character rings, and with them the skein module at `A = -1`, are of finite dimension.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- Bullock's theorem: a small compact oriented 3-manifold has a skein module at `A = -1` of
finite dimension.

Route: the splitting of Culler–Shalen 2.2.1 for a component of positive dimension is
`CharacterVariety.not_hasOnlyBoundaryParallel_of_positiveDimensional`, and finiteness from the
absence of such components is `SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt`. Departures:
Theorem 10 and the argument with a power of the radical are replaced there by the isomorphism of
the skein algebra at `A = -1` with the ring of invariants, nilpotents included
(`Skein.exists_characterRingEquiv_atMinusOne`), which is finite as soon as the character variety
is (`CharacterVariety.finite_characterRing_of_forall_subvarietyDim_lt`); a disconnected manifold
is cut into its components (`SkeinModule.finite_of_finite_pieces`). -/
theorem HasOnlyBoundaryParallelIncompressibleSurfaces.skeinModule_neg_one_finite_proved (M : Type)
    [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : ManifoldOrientation (𝓡∂ 3) M) (h : HasOnlyBoundaryParallelIncompressibleSurfaces M) :
    Module.Finite ℂ (SkeinModule o ℂ (-1 : ℂˣ)) := by
  have := (𝓡∂ 3).isClosedEmbedding.isInducing.secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  refine SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt (by simp) o fun x₀ P hP hd => ?_
  have : Group.FG (FundamentalGroup M x₀) := fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  exact CharacterVariety.not_hasOnlyBoundaryParallel_of_positiveDimensional x₀ ⟨P, hP, hd⟩ h

end Canon

end
