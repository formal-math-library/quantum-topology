/-
The proof of the cases of Detcherry, Kalfagianni and Sikora of the conjecture.
-/
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology
import Canon.TopologicalTheories.SkeinFloer.Proofs.CountChain
import Canon.TopologicalTheories.SkeinFloer.Proofs.DegreeZero
import Canon.TopologicalTheories.SkeinFloer.Statements
import Canon.Skein.TameReduced.Proofs

/-!
# The cases of Detcherry, Kalfagianni and Sikora

The homology spheres with finite reduced character scheme and tame skein module and the fillings
of `4₁` and `T(2, 2n + 1)` satisfy the conjecture.

## Main results

* `FarTopology.SkeinFloer.satisfiesGJS_homologySphere`
* `FarTopology.SkeinFloer.satisfiesGJS_figureEight`
* `FarTopology.SkeinFloer.satisfiesGJS_torusKnot`
* `FarTopology.SkeinFloer.satisfiesGJSConjecture_of_detcherryKalfagianniSikora_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial
open CharacterVariety

universe u

noncomputable section

namespace FarTopology.SkeinFloer

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (oM : Manifold.Orientation (𝓡 3) M)

/-- A homology sphere with finite reduced character scheme and tame skein module satisfies the
conjecture, both dimensions being the number of characters. -/
theorem satisfiesGJS_homologySphere [CompactSpace M]
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M) (x : M)
    (hfin : Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ))
    (hred : IsReduced (CharRing ℂ (FundamentalGroup M x)))
    (hS : Skein.IsTame (Skein.SkeinModule oM ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    SatisfiesGJSConjecture oM ∧
      HasFramedFloerRank ℂ M 0 (Nat.card (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)) ∧
      Module.rank (RatFunc ℚ)
          (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (Nat.card (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) : Cardinal) := by
  have := (isPerfect_fundamentalGroup_of_hasHomologyOfSphere (by norm_num) hM).1
  have hN := framedFloerRank_zero_eq_characterCount_proved ℂ oM hM x hfin hred
  have hS' := (Skein.finite_points_and_rank_eq_of_isTame_of_isReduced_proved
    finrank_euclideanSpace_fin oM x hS hred).2
  exact ⟨⟨_, hN, hS'⟩, hN, hS'⟩

/-- A filling of the figure-eight knot at a slope with `p ≠ 0` and `|p| ≠ 4 |q|` satisfies the
conjecture. -/
theorem satisfiesGJS_figureEight {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) (T : Knot.Tube Knot.figureEight.toSphere) (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    SatisfiesGJSConjecture oM := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  have := hM.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨-, hfd, hrank⟩ := FigureEight.finrank_skeinModule_surgery hpq hp h4 T hT oM hM x
  refine ⟨_, hasFramedFloerRank_zero_of_rigid ℂ _ (exists_splittingMarking oM) fun y => ?_,
    (Module.finrank_eq_rank _ _).symm⟩
  obtain ⟨-, hfin, hd, -, hrig⟩ := FigureEight.regular_surgery hpq hp h4 T hT oM hM y
  exact ⟨hd, hrig, hfin,
    (FigureEight.finrank_skeinModule_surgery hpq hp h4 T hT oM hM y).2.2.symm⟩

/-- A filling of `T(2, 2n + 1)` at a slope other than `0` and `4n + 2` such that four does not
divide `p` or `p` is prime to `2n + 1` satisfies the conjecture. -/
theorem satisfiesGJS_torusKnot (n : ℤ) {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (hslope : p ≠ (4 * n + 2) * q) (h4 : ¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1)
    (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h))
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    SatisfiesGJSConjecture oM := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  have := hM.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨-, hfd, hrank, -⟩ :=
    Skein.Filling.finrank_skeinModule_torusKnot_surgery_int n hpq hp hslope h4 h T hT hM x
  refine ⟨_, hasFramedFloerRank_zero_of_rigid ℂ _ (exists_splittingMarking oM) fun y => ?_,
    (Module.finrank_eq_rank _ _).symm⟩
  obtain ⟨-, hfin, hd, -, hrig⟩ := Torus.regular_surgery n hpq hp hslope h4 h T hT hM y
  exact ⟨hd, hrig, hfin,
    (Skein.Filling.finrank_skeinModule_torusKnot_surgery_int n hpq hp hslope h4 h T hT hM
      y).2.2.1.symm⟩

/-- **The conjecture in the cases of Detcherry, Kalfagianni and Sikora** (§10.1).

Route: the skein dimensions (Theorems 1.1 and 1.5 of the paper, the latter proved there as Theorems
6.3 and 8.5) are `Skein.finite_points_and_rank_eq_of_isTame_of_isReduced_proved`,
`FarTopology.SkeinFloer.FigureEight.finrank_skeinModule_surgery` and
`Skein.Filling.finrank_skeinModule_torusKnot_surgery_int`; that the character schemes of the
fillings are finite and reduced (Theorem 1.3) is part of
`FarTopology.SkeinFloer.FigureEight.regular_surgery` and
`FarTopology.SkeinFloer.Torus.regular_surgery`; Proposition 10.1 is
`FarTopology.SkeinFloer.framedFloerRank_zero_eq_characterCount_proved`, and Neithalath's Theorem 2
is `FarTopology.SkeinFloer.hasFramedFloerRank_zero_of_rigid`. Departure: the hypothesis on the roots
of the Alexander polynomial is replaced by the regularity of the representations that the lemmas on
surgeries prove. -/
theorem satisfiesGJSConjecture_of_detcherryKalfagianniSikora_proved :
    (∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (oM : Manifold.Orientation (𝓡 3) M),
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M → ∀ x : M,
      Finite (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) →
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) →
      Skein.IsTame (Skein.SkeinModule oM ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) →
      HasFramedFloerRank ℂ M 0
          (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)) ∧
        Module.rank (RatFunc ℚ)
            (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
          (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) : Cardinal)) ∧
    (∃ F : Set (ℤ × ℤ), F.Finite ∧ (∀ q : ℤ, (1, q) ∉ F ∧ (-1, q) ∉ F) ∧
      ∀ p q : ℤ, IsCoprime p q → (p, q) ∉ F → (-p, -q) ∉ F →
        ∀ (T : Knot.Tube Knot.figureEight.toSphere), T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
            ∃ N : ℕ, HasFramedFloerRank ℂ M 0 N ∧
              Module.rank (RatFunc ℚ)
                  (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (N : Cardinal)) ∧
    (∀ n p q : ℤ, IsCoprime p q → p ≠ 0 → p ≠ (4 * n + 2) * q →
      (¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1) →
        ∀ (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)),
          T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
            ∃ N : ℕ, HasFramedFloerRank ℂ M 0 N ∧
              Module.rank (RatFunc ℚ)
                  (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (N : Cardinal)) := by
  refine ⟨fun M _ _ _ _ _ oM hM x hfin hred hS => ?_, ⟨{(0, 1), (0, -1), (4, 1), (4, -1), (-4, 1),
    (-4, -1)}, Set.toFinite _, fun q => by simp, fun p q hpq hF _ T hT M _ _ _ _ oM hM => ?_⟩,
    fun n p q hpq hp hs h4 h T hT M _ _ _ _ oM hM => ?_⟩
  · exact (satisfiesGJS_homologySphere oM hM x hfin hred hS).2
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hF
    have hp : p ≠ 0 := fun h => by
      rcases Int.isUnit_iff.1 ((isCoprime_zero_left).1 (h ▸ hpq)) with rfl | rfl <;> simp [h] at hF
    have h4 : |p| ≠ 4 * |q| := fun h => by
      have hdvd : q ∣ p := by
        rw [← abs_dvd_abs, h]
        exact Dvd.intro_left 4 rfl
      have hu := Int.isUnit_iff.1 (hpq.isUnit_of_dvd' hdvd dvd_rfl)
      rcases hu with rfl | rfl <;> rcases abs_cases p with ⟨hp1, -⟩ | ⟨hp1, -⟩ <;>
        rw [hp1] at h <;> simp at h <;> omega
    exact satisfiesGJS_figureEight oM hpq hp h4 T hT hM
  · exact satisfiesGJS_torusKnot oM n hpq hp hs h4 h T hT hM

end FarTopology.SkeinFloer

end
