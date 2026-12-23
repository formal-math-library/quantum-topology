/-
The representation spaces of the fillings of 4₁ and T(2,2n+1) as orbits counted by skein modules.
-/
import Canon.Bridge.Proofs.Skein.FigureEightFillingFinite
import Canon.TopologicalTheories.SkeinFloer.Proofs.TorusSurgery
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountChain
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FigureEightSurgery
import Canon.Lemmas.Skein.DehnFillingCount.FigureEightCharacters
import Canon.Skein.DehnFillingCount.Proofs.CountAway

/-!
# As many orbits as the dimension of the skein module

For the fillings of the figure-eight knot off `p = 0` and `|p| = 4 |q|`, and of the torus knots
`T(2, 2n + 1)` at the slopes of the theorem of Detcherry, Kalfagianni and Sikora, the space of
representations is a disjoint union of as many rigid open orbits as the dimension of the skein
module over `ℚ(A)`, each with the cohomology of a single degree `0`, `2` or `3`.

## Main results

* `FarTopology.SkeinFloer.FigureEight.finrank_skeinModule_surgery`: the skein dimension.
* `FarTopology.SkeinFloer.FigureEight.exists_orbit_decomposition_surgery`
* `FarTopology.SkeinFloer.Torus.exists_orbit_decomposition_surgery`
-/

open scoped Manifold ContDiff MatrixGroups
open CharacterVariety Matrix TrivSqZeroExt Topology AlgebraicTopology

universe u w

noncomputable section

namespace FarTopology.SkeinFloer

namespace FigureEight

/-- The skein dimension of a filling of the figure-eight knot is the number of characters at every
slope with `p ≠ 0` and `|p| ≠ 4 |q|`. -/
theorem finrank_skeinModule_surgery {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) (T : Knot.Tube Knot.figureEight.toSphere) (hT : T.IsZeroFramed)
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    (characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (characterSet (FundamentalGroup M x)).ncard := by
  obtain ⟨-, -, hfd, hle⟩ :=
    Skein.figureEightFilling_characters_of_abs_ne hpq hp h4 T hT oM hM x
  obtain ⟨d, hd, hmod⟩ := Skein.exists_finite_skeinModule_figureEight_surgery hp h4 hT hM
  exact Skein.Filling.finrank_eq_ncard_of_finite_away x hM d hd hmod hle

/-- **The orbits of a figure-eight filling**, as many as the skein dimension.

Route: `FarTopology.SkeinFloer.FigureEight.regular_surgery` gives the hypotheses of
`FarTopology.SkeinFloer.exists_orbit_decomposition`, the count comes from the skein dimension of
`FarTopology.SkeinFloer.FigureEight.finrank_skeinModule_surgery`. -/
theorem exists_orbit_decomposition_surgery {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) (T : Knot.Tube Knot.figureEight.toSphere) (hT : T.IsZeroFramed)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M)
    (R : Type w) [CommRing R] (h2 : IsUnit (2 : R)) :
    letI := repTopology (FundamentalGroup M x)
    ∃ (ι : Type) (_ : Finite ι) (ρ : ι → FundamentalGroup M x →* SL(2, ℂ)),
      Nat.card ι = Module.finrank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      (∀ i, IsOpenEmbedding
        (Subtype.val : conjOrbit (ρ i) → FundamentalGroup M x →* SL(2, ℂ))) ∧
      (Pairwise fun i j => Disjoint (conjOrbit (ρ i)) (conjOrbit (ρ j))) ∧
      (∀ τ, ∃ i, τ ∈ conjOrbit (ρ i)) ∧
      ∀ i, (∀ σ : FundamentalGroup M x →* SL(2, DualNumber ℂ),
          (∀ g, (σ g).1.map fst = (ρ i g).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
            A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ i g).1 - (ρ i g).1 * A) ∧
        ∃ k ∈ ({0, 2, 3} : Set ℕ), k = Module.finrank ℂ (LinearMap.range (commutatorMap (ρ i))) ∧
          Nonempty (singularCohomologyB R (conjOrbit (ρ i)) R k ≃ₗ[R] R) ∧
          ∀ n, n ≠ 0 → n ≠ k → Subsingleton (singularCohomologyB R (conjOrbit (ρ i)) R n) := by
  obtain ⟨-, hfin, hd, -, hrig⟩ := regular_surgery hpq hp h4 T hT oM hM x
  rw [(finrank_skeinModule_surgery hpq hp h4 T hT oM hM x).2.2]
  exact exists_orbit_decomposition hd hrig R h2

end FigureEight

namespace Torus

/-- **The orbits of a filling of `T(2, 2n + 1)`**, as many as the skein dimension.

Route: `FarTopology.SkeinFloer.Torus.regular_surgery` gives the hypotheses of
`FarTopology.SkeinFloer.exists_orbit_decomposition`, the count comes from
`Skein.Filling.finrank_skeinModule_torusKnot_surgery_int`. -/
theorem exists_orbit_decomposition_surgery (n : ℤ) {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (hslope : p ≠ (4 * n + 2) * q) (h4 : ¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1)
    (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h))
    (hT : T.IsZeroFramed)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M)
    (R : Type w) [CommRing R] (h2 : IsUnit (2 : R)) :
    letI := repTopology (FundamentalGroup M x)
    ∃ (ι : Type) (_ : Finite ι) (ρ : ι → FundamentalGroup M x →* SL(2, ℂ)),
      Nat.card ι = Module.finrank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      (∀ i, IsOpenEmbedding
        (Subtype.val : conjOrbit (ρ i) → FundamentalGroup M x →* SL(2, ℂ))) ∧
      (Pairwise fun i j => Disjoint (conjOrbit (ρ i)) (conjOrbit (ρ j))) ∧
      (∀ τ, ∃ i, τ ∈ conjOrbit (ρ i)) ∧
      ∀ i, (∀ σ : FundamentalGroup M x →* SL(2, DualNumber ℂ),
          (∀ g, (σ g).1.map fst = (ρ i g).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
            A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ i g).1 - (ρ i g).1 * A) ∧
        ∃ k ∈ ({0, 2, 3} : Set ℕ), k = Module.finrank ℂ (LinearMap.range (commutatorMap (ρ i))) ∧
          Nonempty (singularCohomologyB R (conjOrbit (ρ i)) R k ≃ₗ[R] R) ∧
          ∀ n, n ≠ 0 → n ≠ k → Subsingleton (singularCohomologyB R (conjOrbit (ρ i)) R n) := by
  obtain ⟨-, hfin, hd, -, hrig⟩ := regular_surgery n hpq hp hslope h4 h T hT hM x
  rw [(Skein.Filling.finrank_skeinModule_torusKnot_surgery_int n hpq hp hslope h4 h T hT hM
    x).2.2.1]
  exact exists_orbit_decomposition hd hrig R h2

end Torus

end FarTopology.SkeinFloer

end
