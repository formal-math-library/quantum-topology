/-
Surgeries on the unknot of the 3-sphere which give the 3-sphere.
-/
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Surgery.UnknotTwist
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryExterior

/-!
# The surgeries `μ + q λ` on the unknot

The exterior of the standard tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`. In the complex coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃` the map
`(z, w) ↦ (z (w/|w|)ᵠ, w)` is a homeomorphism of this solid torus, the `q`-fold twist. It fixes
the boundary torus as a set and carries the meridian `u ↦ (1, u)/√2` of the tube to the curve
`u ↦ (uᵠ, u)/√2` of slope `1/q`.

* `Surgery.Unknot.tubeTwist`: the `q`-fold twist `Surgery.Unknot.twistHomeo`, read on the
  exterior of the standard tube.
* `Surgery.Unknot.isDehnSurgery_tube_one_int`: for every integer `q` the Dehn surgery on the
  unknot with coefficient `1/q` gives the 3-sphere.
-/

open scoped Manifold
open Set Metric

noncomputable section

namespace Surgery.Unknot

/-- The surgery curve of slope `p/q` on the standard tube of the great circle is the curve
`u ↦ (uᵠ, uᵖ)/√2`. -/
lemma tubeCurve_tube_zero_eq (i : Fin 1) (p q : ℤ) (u : Circle) :
    Manifold3.tubeCurve (Knot.SphereTube.tube 0) i p q u =
      tubeFun (u ^ q) ((u ^ p : Circle) : ℂ) := by
  show Knot.SphereTube.tubeMap 0 ((q : ℝ) * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) = _
  rw [tubeMap_zero_eq, Circle.exp_intCast_mul, Circle.exp_arg]

/-- The `q`-fold twist, as a homeomorphism of the exterior of the standard tube of the great
circle. -/
def tubeTwist (q : ℤ) :
    (Knot.SphereTube.tube 0).exterior ≃ₜ (Knot.SphereTube.tube 0).exterior :=
  (Homeomorph.setCongr exterior_tube_zero).trans
    ((twistHomeo q).trans (Homeomorph.setCongr exterior_tube_zero).symm)

/-- On the boundary torus the twist of the exterior of the standard tube is
`(z, u)/√2 ↦ (z uᵠ, u)/√2`. -/
lemma tubeTwist_tubeFun (q : ℤ) (z u : Circle)
    (h : tubeFun z (u : ℂ) ∈ (Knot.SphereTube.tube 0).exterior) :
    (tubeTwist q ⟨tubeFun z (u : ℂ), h⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tubeFun (z * u ^ q) (u : ℂ) :=
  congrArg Subtype.val (twist_mk_tubeFun q z u)

/-- **Surgeries on the unknot which give back the 3-sphere.** For every integer `q`, the Dehn
surgery on the 3-sphere along the standard tube of the great circle `x₂ = x₃ = 0` with
coefficient `1/q`, that is along the slope `μ + q λ` where `μ` is the meridian and `λ` is the
parallel of the tube, gives the 3-sphere again. -/
theorem isDehnSurgery_tube_one_int (q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => 1) (fun _ => q)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h0 := Manifold3.isDehnSurgery_one_zero (Knot.SphereTube.tube 0)
  refine h0.of_exterior_homeomorph (tubeTwist q) (fun i x => ?_) (fun i u => ?_)
  · rw [boundaryTorus_tube_zero]
    exact Iff.rfl
  · have key : ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hy : y ∈ (Knot.SphereTube.tube 0).exterior) (z v : Circle), y = tubeFun z (v : ℂ) →
        (tubeTwist q ⟨y, hy⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          tubeFun (z * v ^ q) (v : ℂ) := by
      rintro y hy z v rfl
      exact tubeTwist_tubeFun q z v hy
    rw [key _ _ _ _ (tubeCurve_tube_zero_eq i 1 0 u), tubeCurve_tube_zero_eq]
    simp

end Surgery.Unknot
