/-
The skein modules of the Dehn fillings of the torus knots `T(2,2n+1)`.
-/
import Canon.Skein.TorusKnotFilling
import Canon.Skein.Module
import Canon.Knot.Torus
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.CharacterVariety.Character
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Skein modules of Dehn fillings of the torus knots `T(2,2n+1)`

The theorem of Detcherry, Kalfagianni and Sikora computing the dimension over `ℚ(A)` of the
Kauffman bracket skein module of the closed 3-manifolds obtained by Dehn filling the exterior of
the torus knot `T(2,2n+1)`: it equals the number of `SL₂(ℂ)`-characters of the fundamental group,
which is given by an explicit formula in `n` and the slope.
-/

open scoped Manifold ContDiff

namespace Skein

/-- **Skein modules of Dehn fillings of `T(2,2n+1)`** (Detcherry–Kalfagianni–Sikora,
Theorem 8.5).  Let `n ≥ 1`, and let `p`, `q` be coprime integers such that `gcd(p, 2n+1) = 1`
whenever `4` divides `p`.  Suppose that the slope `p/q` is neither `0` nor `4n+2`, that is,
`p ≠ 0` and `p ≠ (4n+2)q`; the slope `1/0` is allowed.

Let `(M, oM)` be the closed oriented 3-manifold obtained from the 3-sphere, with its standard
orientation, by Dehn surgery of slope `p/q` on the torus knot `T(2,2n+1)`; equivalently, by
Dehn filling of slope `p/q` on the exterior of that knot.  The slope is measured as usual: the
surgery is taken along a tubular neighbourhood `T` of the knot which preserves orientation and
is zero-framed, so that its meridian and its parallel are the meridian and the longitude of the
knot, and the meridian of the new solid torus is glued onto a curve running `p` times along the
meridian and `q` times along the longitude.

Then the set `X(M)` of `SL₂(ℂ)`-characters of the fundamental group of `M` is finite, the
skein module of `M` with coefficients in `ℚ(A)`, at the variable `A`, is a finite-dimensional
vector space over `ℚ(A)`, and its dimension is the number of points of `X(M)`, which is
`τ_{n,p,q} · n + 1 + ⌊|p|/2⌋`.

The hypothesis `h` holds for every `n`; it is only there to form the knot.

Catalogue: qt-thm-dimension-of-the-skein-module-of-torus-knot-dehn-fillings
First proved or stated (we believe): Detcherry, Kalfagianni, Sikora (2023), Kauffman bracket skein modules of small 3-manifolds. -/
theorem finrank_skeinModule_torusKnot_surgery (n : ℕ) (hn : 1 ≤ n) (p q : ℤ)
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
  sorry

end Skein
