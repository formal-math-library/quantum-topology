/-
Peripheral systems of oriented knots in Euclidean 3-space: statement.
-/
import Canon.Knot.OrientedAmbient
import Canon.Knot.Peripheral
import Canon.Knot.SolidTorusOrientation
import Canon.Knot.Stereographic

/-!
# The peripheral system of a knot in Euclidean space

The knot group with a meridian and longitude, taken up to one conjugation, classifies oriented
knots of `ℝ³` up to ambient isotopy.
-/

namespace Canon.Port

/-- Let `ν` and `ν'` be tubes of the tame knots `K` and `K'` of `ℝ³`, orienting the knots through
their circle factors and compatible with the orientation of `ℝ³` as the complement of a point in
the 3-sphere.  At base points on the boundary tori let `(μ, ℓ)` and `(μ', ℓ')` be the meridians
and longitudes in the knot groups.  The oriented knots are ambient isotopic in `ℝ³` if and only
if an isomorphism `φ` of the groups and one element `g` satisfy `φ μ = g μ' g⁻¹` and
`φ ℓ = g ℓ' g⁻¹`.  In particular an isomorphism with `φ μ = μ'` and `φ ℓ = ℓ'` gives an isotopy.

The classification is asserted outright: the rigidity of knot exteriors relative to their
peripheral subgroups, from which it follows, is a theorem and is not assumed.

Catalogue: qt-thm-w-port-areambientisotopicoriented-iff-of-rigid -/
theorem orientedAmbientIsotopic_iff_peripheralSystem
    (K K' : Set (EuclideanSpace ℝ (Fin 3)))
    (ν ν' : Circle × Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3))
    (hν : Knot.IsTube K ν) (hν' : Knot.IsTube K' ν')
    (hor : Knot.PreservesOrientation (Knot.stereoInv ∘ ν))
    (hor' : Knot.PreservesOrientation (Knot.stereoInv ∘ ν')) (p p' : Circle × Circle) :
    (Knot.OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) ↔
      ∃ (φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'))
        (g : FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p')),
        φ (hν.meridian p) = g * hν'.meridian p' * g⁻¹ ∧
          φ (hν.longitude p) = g * hν'.longitude p' * g⁻¹) ∧
      ∀ φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'),
        φ (hν.meridian p) = hν'.meridian p' → φ (hν.longitude p) = hν'.longitude p' →
          Knot.OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) :=
  sorry

end Canon.Port
