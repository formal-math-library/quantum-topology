/-
The exterior of the unknot in the 3-sphere: its solid torus, longitude and spanning disc.
-/
import Canon.Lemmas.Surgery.UnknotSolidTorus

/-!
# The exterior of the unknot

The unknot is the great circle `x₂ = x₃ = 0` of the 3-sphere, the unit sphere of `ℝ⁴`, and
`Knot.SphereTube.tube 0` is its standard tube, the solid torus `x₂² + x₃² ≤ 1/2`. The exterior of
the unknot is what remains when the interior of this solid torus is removed.

## Main definitions

* `Published3.UnknotExterior.homeomorphSolidTorus`: the exterior of the unknot is a solid torus.
* `Published3.UnknotExterior.longitude`: the longitude of the unknot.
* `Published3.UnknotExterior.spanningDisc`: the spanning disc of the unknot in the exterior.
-/

open Metric

namespace Published3.UnknotExterior

/-- The homeomorphism of the exterior of the unknot with the solid torus `D² × S¹`: written with two
complex coordinates `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`, the point `(z₁, z₂)` goes to
`(√2 z₁, z₂ / |z₂|)`.

See more: kegel-legendrian-knot-complement p.5
Convention: `D²` is the closed unit disc of the complex plane and `S¹` its boundary; the unknot is the great circle `z₂ = 0`. -/
noncomputable def homeomorphSolidTorus :
    (Knot.SphereTube.tube 0).exterior ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  Surgery.Unknot.exteriorHomeo.symm

/-- The longitude of the unknot: the closed curve `u ↦ (Re u, Im u, 1, 0) / √2`, where `u` runs
through the unit circle. It lies on the boundary torus of the exterior, runs along the unknot at
constant distance and does not turn around it.

See more: hass-lagarias-pippenger-complexity p.9
See more: kegel-legendrian-knot-complement p.5
Convention: the unknot is directed as `u ↦ (Re u, Im u, 0, 0)` and the longitude has the same direction; among the isotopic curves on the torus the one with `x₃ = 0`, `x₂ > 0` is taken. -/
noncomputable def longitude : C(Circle, (Knot.SphereTube.tube 0).exterior) where
  toFun u := ⟨Surgery.Unknot.tubeFun u 1, by
    rw [← Surgery.Unknot.range_cliffordInner_eq_exterior]
    exact ⟨_, Surgery.Unknot.cliffordInner_circle u 1⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i
    exacts [(Complex.continuous_re.comp continuous_subtype_val).div_const _,
      (Complex.continuous_im.comp continuous_subtype_val).div_const _,
      continuous_const, continuous_const]

/-- The spanning disc of the unknot in its exterior: the unknot bounds the closed hemisphere
`x₃ = 0`, `x₂ ≥ 0`, which is a disc, and this is the part of the disc that lies in the exterior. It
is a disc too, properly embedded in the exterior, and its boundary is the longitude.

See more: hass-lagarias-pippenger-complexity p.8
See more: hass-lagarias-pippenger-complexity p.9
Convention: the unknot is the great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴`. -/
def spanningDisc : Set (Knot.SphereTube.tube 0).exterior :=
  {x | x.1.1 3 = 0 ∧ 0 ≤ x.1.1 2}

end Published3.UnknotExterior
