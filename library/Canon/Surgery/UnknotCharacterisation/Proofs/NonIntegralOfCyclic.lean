/-
Non-integral surgeries tell the unknot apart, from the integrality of cyclic surgeries.
-/
import Canon.Surgery.UnknotCharacterisation.Proofs.Cyclic
import Canon.Surgery.UnknotCharacterisation.Proofs.Gamma
import Canon.Surgery.UnknotCharacterisation.Proofs.TorusGamma
import Canon.Surgery.UnknotCharacterisation.Proofs.TorusKnot

/-!
# Non-integral surgeries and the unknot, from cyclic surgeries

If the surgery of slope `p / q`, `q ≥ 2`, on `K` is that on the unknot, its fundamental group is
cyclic, so `K` is a torus knot when cyclic surgeries on other knots are integral.  The surgery
formula of Casson and Walker gives `Γ = 0` for the Alexander polynomial of `K`, and among torus
knots only the unknot has this.

Route: the theorem of Culler, Gordon, Luecke and Shalen and `Γ`, in place of Heegaard Floer
homology.

## Main results

* `Knot.isotopicB_unknot_of_nonIntegralSurgery_of_cyclic`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

universe u v

/-- If cyclic surgeries on knots other than torus knots are integral, a knot whose surgery of
slope `p / q`, `q ≥ 2`, is homeomorphic, preserving orientations, to that on the unknot is
isotopic to the unknot. -/
theorem isotopicB_unknot_of_nonIntegralSurgery_of_cyclic
    (hCGLS : ∀ (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTube K ν → ¬ IsTorusKnot K → ∀ p q : ℤ, q ≠ 0 →
      ∀ (W : Type u) [TopologicalSpace W], Manifold3.IsDehnSurgeryAlong ν p q W →
      ∀ x : W, IsCyclic (FundamentalGroup W x) → q = 1 ∨ q = -1)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed)
    (p q : ℤ) (hpq : IsCoprime p q) (hq : 2 ≤ q)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere := by
  have hp : p ≠ 0 := by
    rintro rfl
    obtain h | h := Int.isUnit_iff.1 (isCoprime_zero_left.1 hpq) <;> omega
  exact (isTorusKnot_of_nonIntegralSurgery_homeomorph hCGLS hU hpq hq hM hN
    f).isotopicB_unknot_of_gamma_eq_zero
    (fun a b h ha hb =>
      let ⟨Δ, hΔ, _⟩ :=
        Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement (torusKnot a b h)
      ⟨Δ, hΔ.1, gamma_torusKnot_ne_zero h ha hb hΔ.1⟩)
    fun _ hΔ => gamma_eq_zero_of_surgery_homeomorphPreserves_unknot hT hU hp (by omega) hM hN hf hΔ

end Knot
