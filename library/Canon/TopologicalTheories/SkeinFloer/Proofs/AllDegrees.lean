/-
The framed cohomology in every degree, for the known cases of the conjecture.
-/
import Canon.TopologicalTheories.SkeinFloer.Proofs.Cases
import Canon.Lemmas.FurtherTheory.SkeinFloer.RigidDegrees

/-!
# The conjecture of Gunningham, Jordan and Safronov in the known cases

The conjecture asserts, besides the equality of dimensions, that every graded part of `HP_#` is
finite dimensional.  For a rigid space the rank in degree `i` is the number of characters that
contribute to degree `i`, so both assertions hold in the cases of Detcherry, Kalfagianni and Sikora.

## Main results

* `FurtherTheory.SkeinFloer.conjecture_homologySphere`
* `FurtherTheory.SkeinFloer.conjecture_figureEight`
* `FurtherTheory.SkeinFloer.conjecture_torusKnot`
-/

open CharacterVariety FarTopology.SkeinFloer Manifold3 Matrix TrivSqZeroExt
open scoped ContDiff LaurentPolynomial Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.SkeinFloer

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (oM : Manifold.Orientation (𝓡 3) M)

/-- The whole conjecture holds for a homology sphere with finite reduced character scheme and tame
skein module. -/
theorem conjecture_homologySphere [CompactSpace M]
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M) (x : M)
    (hfin : Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ))
    (hred : IsReduced (CharRing ℂ (FundamentalGroup M x)))
    (hS : Skein.IsTame (Skein.SkeinModule oM ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    (∀ i : ℤ, ∃ N : ℕ, HasFramedFloerRank ℂ M i N) ∧ SatisfiesGJSConjecture oM := by
  refine ⟨fun i => ?_, (satisfiesGJS_homologySphere oM hM x hfin hred hS).1⟩
  obtain ⟨hpc, hperf⟩ := isPerfect_fundamentalGroup_of_hasHomologyOfSphere (by norm_num) hM
  have := hperf x
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := Canon.fundamentalGroup_fg (x₀ := x) (M := M) (𝓡 3)
  refine ⟨_, hasFramedFloerRank_of_rigid ℂ (exists_splittingMarking oM) (fun y => ?_) x i⟩
  obtain ⟨hd, hrig, hf, -⟩ := regular_comp_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x)
    (regular_of_isPerfect (H := FundamentalGroup M x)).1
    (regular_of_isPerfect (H := FundamentalGroup M x)).2
  exact ⟨hd, hrig, hf⟩

/-- The whole conjecture holds for a filling of the figure-eight knot at a slope with `p ≠ 0` and
`|p| ≠ 4 |q|`. -/
theorem conjecture_figureEight {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) (T : Knot.Tube Knot.figureEight.toSphere) (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    (∀ i : ℤ, ∃ N : ℕ, HasFramedFloerRank ℂ M i N) ∧ SatisfiesGJSConjecture oM := by
  refine ⟨fun i => ?_, satisfiesGJS_figureEight oM hpq hp h4 T hT hM⟩
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  have := hM.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine ⟨_, hasFramedFloerRank_of_rigid ℂ (exists_splittingMarking oM) (fun y => ?_) x i⟩
  obtain ⟨-, hfin, hd, -, hrig⟩ := FigureEight.regular_surgery hpq hp h4 T hT oM hM y
  exact ⟨hd, hrig, hfin⟩

/-- The whole conjecture holds for a filling of `T(2, 2n + 1)` at a slope other than `0` and
`4n + 2` such that four does not divide `p` or `p` is prime to `2n + 1`. -/
theorem conjecture_torusKnot (n : ℤ) {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (hslope : p ≠ (4 * n + 2) * q) (h4 : ¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1)
    (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h))
    (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    (∀ i : ℤ, ∃ N : ℕ, HasFramedFloerRank ℂ M i N) ∧ SatisfiesGJSConjecture oM := by
  refine ⟨fun i => ?_, satisfiesGJS_torusKnot oM n hpq hp hslope h4 h T hT hM⟩
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  have := hM.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine ⟨_, hasFramedFloerRank_of_rigid ℂ (exists_splittingMarking oM) (fun y => ?_) x i⟩
  obtain ⟨-, hfin, hd, -, hrig⟩ := Torus.regular_surgery n hpq hp hslope h4 h T hT hM y
  exact ⟨hd, hrig, hfin⟩

end FurtherTheory.SkeinFloer

end
