import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Topology.ExtendFrom

/-!
# Riemann maps

A region of the plane is mapped conformally onto the open unit disc by its Riemann map, which is
unique once it is normalised at a point. The usual proof of the Riemann mapping theorem finds it in
a family of injective holomorphic functions. For a Jordan domain the map extends to a homeomorphism
of the closures, by the theorem of Carathéodory.

## Main definitions

* `Published2.RiemannMap.extremalFamily U a`: the injective holomorphic maps of `U` into the disc
  that send `a` to the centre.
* `Published2.RiemannMap.IsRiemannMap U a f`: `f` is the Riemann map of `U` normalised at `a`.
* `Published2.RiemannMap.boundaryExtension U f`: the extension of `f` to the boundary of `U`.
* `Published2.RiemannMap.IsClosedDiscMap K p q F`: `F` is a conformal map of the closed disc onto
  the closed Jordan domain `K`, normalised by the images of the centre and of `1`.
-/

open Metric Set
open scoped ComplexOrder

namespace Published2.RiemannMap

/-- The **extremal family** in the proof of the Riemann mapping theorem, for a region `U` of the
plane and a point `a` of `U`: the injective holomorphic functions on `U`, their derivatives
vanishing nowhere, that take values in the open unit disc and send `a` to `0`.

See more: standard textbooks
Convention: functions are defined on the whole plane, and only their values on `U` matter; the family is empty if `a` is not in `U`, or if `U` is not open. -/
def extremalFamily (U : Set ℂ) (a : ℂ) : Set (ℂ → ℂ) :=
  {f | a ∈ U ∧ IsConformalTransformation U f ∧ MapsTo f U (ball 0 1) ∧ f a = 0}

/-- The function `f` is the **Riemann map** of the region `U`, normalised at the point `a` of `U`:
it maps `U` conformally onto the open unit disc, with `f a = 0` and a positive derivative at `a`.

See more: standard textbooks
Convention: only the values of `f` on `U` matter; positive means real and greater than zero. -/
structure IsRiemannMap (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  /-- The point lies in the region. -/
  mem : a ∈ U
  /-- The function is conformal. -/
  conformal : IsConformalTransformation U f
  /-- It maps the region onto the disc. -/
  image_eq : f '' U = ball 0 1
  /-- The point goes to the centre. -/
  map_eq_zero : f a = 0
  /-- The derivative at the point is positive. -/
  deriv_pos : 0 < deriv f a

/-- The **extension to the boundary** of the Riemann map `f` of a Jordan domain `U`, the map of the
closure of `U` given by the theorem of Carathéodory: its value at `z` is the limit of `f` at `z`
along `U`.

See more: standard textbooks
Convention: defined for every `U` and `f`; at a point without such a limit, which a Jordan domain does not have, the value is arbitrary. -/
noncomputable def boundaryExtension (U : Set ℂ) (f : ℂ → ℂ) (z : closure U) : ℂ :=
  extendFrom U f z

/-- The function `F` is the **conformal map of the closed unit disc** onto the closed Jordan domain
`K`, normalised by `F 0 = p` and `F 1 = q`: a continuous bijection of the closed disc onto `K` that
is conformal in the open disc.

See more: standard textbooks
Convention: only the values of `F` on the closed disc matter. -/
structure IsClosedDiscMap (K : Set ℂ) (p q : ℂ) (F : ℂ → ℂ) : Prop where
  /-- The function is continuous up to the boundary. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- It maps the closed disc bijectively onto the closed domain. -/
  bijOn : BijOn F (closedBall 0 1) K
  /-- It is conformal inside. -/
  conformal : IsConformalTransformation (ball 0 1) F
  /-- The image of the centre. -/
  map_zero : F 0 = p
  /-- The image of the boundary point `1`. -/
  map_one : F 1 = q

end Published2.RiemannMap
