/-
Proof of the theorem on the skein modules of the Dehn fillings of the torus knots `T(2,2n+1)`.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.TorusKnotFilling
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Skein.TorusKnotFilling
import Canon.Skein.TorusKnotFilling.Statements
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Skein modules of Dehn fillings of the torus knots `T(2,2n+1)`: the proof

The filling is carried to a manifold in `Type` over `ℝ³`, where the skein module agrees with the
vector-framed one, and the count of characters and the dimension are transported back.

## Main results

* `Skein.finrank_skeinModule_torusKnot_surgery_proved`
-/

open scoped Manifold ContDiff

namespace Skein

/-- **Skein modules of Dehn fillings of `T(2,2n+1)`** (Detcherry–Kalfagianni–Sikora,
Theorem 8.5): the skein module over `ℚ(A)` of the filling of slope `p/q` has as dimension the
finite number of `SL₂(ℂ)`-characters, which is `τ_{n,p,q} · n + 1 + ⌊|p|/2⌋`.

Route: `Canon.torusKnot_surgery_skeinModule_finrank_proved`, for links with vector fields on
models in `Type`, moved along the comparison of surgeries, fundamental groups and skein modules
(`Skein.OtherBridge.skeinModuleEquiv`); that proof reaches the dimension as the source does.
Theorem 8.4 is `Canon.TwoStrandTorusKnot.isReduced_characterRing_filling`, Theorem 4.3 is
`Canon.TwoStrandTorusKnot.moduleFinite_skeinModule_filling` with `Canon.Skein.IsTame.of_finite`,
Theorem 3.1 is `Canon.Skein.dimension_bounds_of_shadowSupport`, and Lemmas 8.2, 8.3 and 8.6 with
the count of characters are `Canon.TwoStrandTorusKnot.characterVariety_filling`. Departure: finite
generation comes from the three solid tori and the circle times a pair of pants that make up the
Seifert fibred filling, not from the theorem on exteriors of two-bridge knots. -/
theorem finrank_skeinModule_torusKnot_surgery_proved (n : ℕ) (hn : 1 ≤ n) (p q : ℤ)
    (hpq : IsCoprime p q) (h4 : (4 : ℤ) ∣ p → Int.gcd p (2 * n + 1) = 1)
    (hp : p ≠ 0) (hslope : p ≠ (4 * n + 2) * q)
    (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h))
    (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (x : M) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
      ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
        torusKnotFillingTau n p q * n + 1 + ⌊(|p| : ℚ) / 2⌋ :=
  OtherBridge.finrank_skeinModule_torusKnot_surgery_of_equiv
    (fun N _ _ _ _ _ o =>
      have : SecondCountableTopology N :=
        ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
      ⟨(OtherBridge.skeinModuleEquiv o finrank_euclideanSpace_fin _ _).symm⟩)
    n hn p q hpq h4 hp hslope h T hT oM hM x

end Skein
