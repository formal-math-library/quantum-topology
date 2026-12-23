/-
The proof that degree zero of the framed cohomology of a homology sphere counts characters.
-/
import Canon.TopologicalTheories.SkeinFloer.Statements
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountRigid
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Proofs.MarkedSplitting
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Regularity

/-!
# Degree zero of the framed cohomology counts characters

For a homology sphere with finite reduced character scheme the fundamental group is perfect, so
the representation scheme is regular and the rank of `HP_#^0` is the number of characters.

## Main results

* `FarTopology.SkeinFloer.framedFloerRank_zero_eq_characterCount_proved`
-/

open scoped Manifold ContDiff
open CharacterVariety

noncomputable section

namespace FarTopology.SkeinFloer

universe u

/-- **Degree zero counts characters** (Detcherry–Kalfagianni–Sikora, Proposition 10.1).

Route: regularity of the representation scheme (Abouzaid–Manolescu, Lemma 2.4, and the trivial
component) is `FarTopology.SkeinFloer.regular_of_isPerfect`; that the sheaf is a local system on a
regular scheme (their Theorem 1.4) is
`FarTopology.SkeinFloer.SplittingMarking.nonempty_stalkGenerators`, and its triviality (their
Lemma 8.3) is `FarTopology.SkeinFloer.exists_isOrientingForm_framedPair`; the sum over the orbits
is `FarTopology.SkeinFloer.hasFramedFloerRank_zero_of_rigid`.  Departure: a marked splitting
comes from `FarTopology.SkeinFloer.exists_splittingMarking`, and the count holds for every one. -/
theorem framedFloerRank_zero_eq_characterCount_proved (k : Type) [Field k] [CharZero k]
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M)
    (x : M) (hfin : Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ))
    (hred : IsReduced (CharRing ℂ (FundamentalGroup M x))) :
    HasFramedFloerRank k M 0 (Nat.card (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)) := by
  obtain ⟨hpc, hperf⟩ := isPerfect_fundamentalGroup_of_hasHomologyOfSphere (by norm_num) hM
  have := hperf x
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := Canon.fundamentalGroup_fg (x₀ := x) (M := M) (𝓡 3)
  refine hasFramedFloerRank_zero_of_rigid k _ (exists_splittingMarking oM) fun y => ?_
  obtain ⟨hd, hrig, hf, hN⟩ := regular_comp_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x)
    (regular_of_isPerfect (H := FundamentalGroup M x)).1
    (regular_of_isPerfect (H := FundamentalGroup M x)).2
  exact ⟨hd, hrig, hf, hN.trans natCard_charRing_points.symm⟩

end FarTopology.SkeinFloer

end
