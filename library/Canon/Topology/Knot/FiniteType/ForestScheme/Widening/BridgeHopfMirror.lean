import Canon.Topology.Knot.FiniteType.ForestScheme
import Canon.Topology.Knot.Khovanov.Mirror

namespace HopfMirrorBridge

open ParametrizedLink

/-- `hopf'` and the mirror image of `hopf` in the plane `x₂ = 0` are the same map: the plane
circle lies in the mirror, and the partner `(1 + cos t, 0, sin t)` goes to
`(1 + cos t, 0, -sin t)`. -/
theorem hopf'_toFun_eq_mirror : hopf'.toFun = hopf.mirror.toFun := by
  funext p
  obtain ⟨i, z⟩ := p
  fin_cases i
  · have hp : ParametrizedKnot.standardCircle z = !₂[(z : ℂ).re, (z : ℂ).im, 0] := rfl
    show ParametrizedKnot.standardCircle z =
      ParametrizedKnot.mirrorMap (ParametrizedKnot.standardCircle z)
    rw [hp]
    ext k
    fin_cases k <;> simp [ParametrizedKnot.mirrorMap]
  · have hp : ParametrizedKnot.hopfPartner z = !₂[1 + (z : ℂ).re, 0, (z : ℂ).im] := rfl
    have hp' : ParametrizedKnot.hopfPartner' z = !₂[1 + (z : ℂ).re, 0, -(z : ℂ).im] := rfl
    show ParametrizedKnot.hopfPartner' z =
      ParametrizedKnot.mirrorMap (ParametrizedKnot.hopfPartner z)
    rw [hp, hp']
    ext k
    fin_cases k <;> simp [ParametrizedKnot.mirrorMap]
    ring

end HopfMirrorBridge
