/-
Surgery slopes that tell the unknot apart from every other knot: statements.
-/
import Canon.Knot.Framing
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.OrientedSurgery

/-!
# Dehn surgery characterises the unknot

For a knot `K` of the standardly oriented 3-sphere, the oriented manifold obtained by `p / q`
surgery is a relation `Manifold3.IsOrientedDehnSurgery` along a zero-framed tube `T` of `K`.  That
relation asks that the tube preserves orientation, so the meridian of `T` links `K` once
positively and its parallel is the Seifert longitude; the new meridian is glued to a curve of
class `± (p μ + q λ)`.

* `Knot.isotopicB_unknot_of_surgery_homeomorphPreserves`: the theorem of Kronheimer, Mrowka,
  Ozsváth and Szabó for every rational slope.
* `Knot.isotopicB_unknot_of_zeroSurgery_homeomorphPreserves`: the slope `0`, Property R.
* `Knot.isotopicB_unknot_of_integralSurgery`: the integral slopes other than `0`, with the slopes
  `± 1` singled out.
* `Knot.isotopicB_unknot_of_nonIntegralSurgery`: the slopes that are not integers.

In dimension three an orientation-preserving homeomorphism exists exactly when an
orientation-preserving diffeomorphism does; the statements assume the homeomorphism, the weaker
of the two on its face.
-/

open Metric
open scoped Manifold ContDiff

namespace Knot

/-- **Dehn surgery characterises the unknot (Kronheimer–Mrowka–Ozsváth–Szabó).**  Let `K` be a
knot in the standardly oriented 3-sphere, let `r = p / q` be a rational number in lowest terms,
`q > 0`, and let the oriented manifolds `(M, oM)` and `(N, oN)` be obtained by `r` surgery on `K`
and on the unknot, the slope being read from zero-framed tubes `T` and `U`.  If some homeomorphism
from `M` onto `N` preserves orientation, then `K` is isotopic to the unknot.  A diffeomorphism
preserving orientation is in particular such a homeomorphism.

Catalogue: qt-thm-w-dehn-surgery-characterises-the-unknot-all-ration
First proved or stated (we believe): Kronheimer, Mrowka, Ozsváth, Szabó (2003), Monopoles and lens space surgeries. -/
theorem isotopicB_unknot_of_surgery_homeomorphPreserves
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed) (r : ℚ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      ![r.num] ![(r.den : ℤ)] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U
      ![r.num] ![(r.den : ℤ)] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere :=
  sorry

/-- **Property R: zero surgery detects the unknot.**  Let `K` be a knot in the standardly oriented
3-sphere and let `(M, oM)` be its zero surgery: the exterior of a zero-framed tube `T` with a
solid torus glued back so that its meridian goes to the Seifert longitude, oriented as the
exterior.  Let `S¹ × S²` carry an orientation `oS`, which may be the one it has as the zero
surgery on the unknot.  If some homeomorphism from `M` onto `S¹ × S²` preserves orientation, then
`K` is isotopic to the unknot.

Catalogue: qt-thm-w-property-r-zero-surgery-detects-the-unknot
Convention: the orientation of `S¹ × S²` is arbitrary, which is no restriction as that manifold has a homeomorphism reversing it.
First proved or stated (we believe): Gabai (1987), Foliations and the topology of 3-manifolds III. -/
theorem isotopicB_unknot_of_zeroSurgery_homeomorphPreserves
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![0] ![1] oM)
    (oS : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (f : M ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hf : oM.HomeomorphPreserves oS f) :
    K.IsotopicB unknot.toSphere :=
  sorry

/-- **Integral surgery characterisation of the unknot (Ozsváth–Szabó).**  Let `K` be a knot in
the standardly oriented 3-sphere, let `n` be a non-zero integer, let `(M, oM)` be the `n` surgery
on `K` and let `U` be a zero-framed tube of the unknot.

* If some orientation-preserving homeomorphism carries `(M, oM)` onto an `n` surgery on the
  unknot, then `K` is isotopic to the unknot.
* If `n` is `1` or `-1`, every `n` surgery on the unknot is the 3-sphere itself, as an oriented
  manifold, and `K` is isotopic to the unknot as soon as some orientation-preserving
  homeomorphism carries `(M, oM)` onto the 3-sphere.

Catalogue: qt-thm-w-integral-surgery-characterisation-of-the-unknot
First proved or stated (we believe): Kronheimer, Mrowka, Ozsváth, Szabó (2003), Monopoles and lens space surgeries. -/
theorem isotopicB_unknot_of_integralSurgery
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed) (n : ℤ) (hn : n ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![n] ![1] oN) :
    (∀ f : M ≃ₜ N, oM.HomeomorphPreserves oN f → K.IsotopicB unknot.toSphere) ∧
      ((n = 1 ∨ n = -1) →
        (∃ g : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          oN.HomeomorphPreserves (Manifold.sphereOrientation 3) g) ∧
        ∀ f : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          oM.HomeomorphPreserves (Manifold.sphereOrientation 3) f →
            K.IsotopicB unknot.toSphere) :=
  sorry

/-- **Non-integral surgery detects the unknot.**  Let `K` be a knot in the standardly oriented
3-sphere and let `p` and `q` be coprime integers with `q ≥ 2`, so that `p / q` is not an integer.
Let `(M, oM)` and `(N, oN)` be the `p / q` surgeries on `K` and on the unknot, along zero-framed
tubes `T` and `U`.  If some homeomorphism from `M` onto `N` preserves orientation, then `K` is
isotopic to the unknot, so that it bounds a smoothly embedded disc.

Catalogue: qt-thm-w-unknot-detection-by-non-integral-dehn-surgery-le
First proved or stated (we believe): Culler, Gordon, Luecke, Shalen (1987), Dehn surgery on knots. -/
theorem isotopicB_unknot_of_nonIntegralSurgery
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed)
    (p q : ℤ) (hpq : IsCoprime p q) (hq : 2 ≤ q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere :=
  sorry

end Knot
