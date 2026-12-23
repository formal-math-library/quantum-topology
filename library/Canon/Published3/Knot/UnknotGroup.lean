/-
The group of the unknot is infinite cyclic.
-/
import Canon.Knot.SphereUnknot
import Canon.Topology.FibersOverCircle
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Canon.Lemmas.Topology.CircleClass

/-!
# The group of the unknot

The group of a knot in the 3-sphere is the fundamental group of its complement.  The unknot is the
great circle `x₂ = x₃ = 0`, and the group of the unknot is infinite cyclic: a loop in the complement
is determined up to homotopy by the number of times that it winds around the unknot.

## Main definition

* `Published3.unknotGroupEquiv x`: the isomorphism from the group of the unknot, at the base point
  `x`, onto the group of integers.
-/

open Metric

noncomputable section

namespace Published3

/-- The last two coordinates of a point of the 3-sphere, as the complex number `x₂ + i x₃`. -/
def axisCoordinate (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩

theorem axisCoordinate_ne_zero (x : ↥(Knot.sphereUnknotᶜ)) : axisCoordinate x ≠ 0 := fun h =>
  x.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩

/-- The angle of a point of the 3-sphere off the unknot: the complex number `x₂ + i x₃`, divided by
its absolute value. -/
def unknotAngle : C(↥(Knot.sphereUnknotᶜ), Circle) where
  toFun x := ⟨axisCoordinate x / ‖axisCoordinate x‖, by
    simp [Submonoid.unitSphere, axisCoordinate_ne_zero]⟩
  continuous_toFun := by
    have h : Continuous fun x : ↥(Knot.sphereUnknotᶜ) => axisCoordinate x :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (f := fun x : ↥(Knot.sphereUnknotᶜ) => x.1.1 2)
          (g := fun x : ↥(Knot.sphereUnknotᶜ) => x.1.1 3) (by fun_prop) (by fun_prop))
    refine Continuous.subtype_mk (h.div (Complex.continuous_ofReal.comp h.norm) fun x => ?_) _
    simp [axisCoordinate_ne_zero]

theorem unknotAngle_eq_toCircle : unknotAngle = Sphere3.toCircle := by
  ext x
  have h : ‖axisCoordinate x‖ = Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) := by
    rw [Complex.norm_def, axisCoordinate, Complex.normSq_mk, ← sq, ← sq]
  change axisCoordinate x / ‖axisCoordinate x‖ =
    ((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (axisCoordinate x)
  rw [h, div_eq_inv_mul, Complex.ofReal_inv]

theorem windingNumber_unknotAngle (x : ↥(Knot.sphereUnknotᶜ))
    (γ : FundamentalGroup ↥(Knot.sphereUnknotᶜ) x) :
    Circle.windingNumber (unknotAngle x) (FundamentalGroup.map unknotAngle x γ) =
      Sphere3.fundamentalGroupGreatCircleCompl x γ := by
  rw [unknotAngle_eq_toCircle]
  exact Circle.ofAdd_round_monodromy_exp _ _

theorem bijective_windingNumber_unknotAngle (x : ↥(Knot.sphereUnknotᶜ)) :
    Function.Bijective ((Circle.windingNumber (unknotAngle x)).comp
      (FundamentalGroup.map unknotAngle x)) := by
  have h : ⇑((Circle.windingNumber (unknotAngle x)).comp (FundamentalGroup.map unknotAngle x)) =
      Sphere3.fundamentalGroupGreatCircleCompl x := funext (windingNumber_unknotAngle x)
  exact h ▸ (Sphere3.fundamentalGroupGreatCircleCompl x).bijective

/-- The **isomorphism of the group of the unknot with the integers**, at the base point `x`.  The
group of the unknot is the fundamental group of its complement in the 3-sphere.  The isomorphism
sends the class of a loop to the number of times that the loop winds around the unknot, the circle
`x₂ = x₃ = 0`: this is the number of turns that `x₂ + i x₃` makes about `0` along the loop, and it
is the linking number of the loop with the unknot.

See more: clay-rolfsen-ordered-groups p.43
Convention: the group of integers is written multiplicatively, as `Multiplicative ℤ`; for the linking number the unknot is directed as `t ↦ (cos t, sin t, 0, 0)`. -/
def unknotGroupEquiv (x : ↥(Knot.sphereUnknotᶜ)) :
    FundamentalGroup ↥(Knot.sphereUnknotᶜ) x ≃* Multiplicative ℤ :=
  .ofBijective ((Circle.windingNumber (unknotAngle x)).comp (FundamentalGroup.map unknotAngle x))
    (bijective_windingNumber_unknotAngle x)

end Published3
