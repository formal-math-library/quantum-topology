/-
The curves on the boundary torus of a tube of a knot, as loops and as elements of the knot group.
-/
import Canon.Knot.Peripheral

/-!
# Peripheral curves of a knot

A tube `ν` of a knot `K` identifies a neighbourhood of `K` with the solid torus `S¹ × D²`.  Its
boundary torus carries the meridian `{1} × S¹` and the longitude `S¹ × {1}`, which is also called
the parallel.  A closed curve that winds `a` times round the torus in the direction of the meridian
and `b` times in the direction of the longitude gives a loop in the complement of the knot, and an
element of the knot group that lies in the peripheral subgroup.

## Main definitions

* `Published3.peripheralLoop h p a b`: the curve as a loop in the complement of `K`, based at the
  point `ν p` of the boundary torus.  For `(a, b) = (0, 1)` it is the longitude of the tube.
* `Published3.peripheralElement h p a b`: its class in the knot group.
-/

noncomputable section

namespace Published3

open Knot

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

/-- The loop `t ↦ ν (z * exp (2πbt), w * exp (2πat))`, `0 ≤ t ≤ 1`, on the boundary torus of a tube
`ν` of `K`, as a loop in the complement of `K` based at the point `ν (z, w)`, where `p = (z, w)`.
It winds `a` times round the knot, in the direction of the meridian `ν ({z} × S¹)`, and `b` times
along the knot, in the direction of the longitude `ν (S¹ × {w})`.

For `(a, b) = (0, 1)` it is the longitude of the tube, the curve that corresponds to `S¹ × {1}`
when `w = 1`, and for `(a, b) = (1, 0)` it is the meridian.  When `a` and `b` are coprime it is a
simple closed curve.

See more: clay-rolfsen-ordered-groups p.61
Convention: the longitude is the one given by the parametrisation of the tube, also called the parallel; it is the preferred longitude when the tube is chosen so that this curve is homologically trivial in the complement of `K`. -/
def peripheralLoop (h : IsTube K ν) (p : Circle × Circle) (a b : ℤ) :
    Path (h.boundaryTorus p) (h.boundaryTorus p) where
  toFun t := h.boundaryTorus
    (p.1 * Circle.exp (2 * Real.pi * (b * t)), p.2 * Circle.exp (2 * Real.pi * (a * t)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have e : ∀ n : ℤ, Circle.exp (2 * Real.pi * n) = 1 := fun n =>
      Circle.exp_eq_one.2 ⟨n, by ring⟩
    simp [e]

/-- The element of the knot group, based at the point `ν (z, w)` of the boundary torus of a tube
`ν` of `K`, that is represented by the curve on this torus which winds `a` times round the knot, in
the direction of the meridian `μ`, and `b` times along the knot, in the direction of the longitude
`λ` of the tube.  It is the product `μ ^ a * λ ^ b`.

See more: clay-rolfsen-ordered-groups p.62
Convention: `λ` is the longitude given by the parametrisation of the tube; the source takes a tube for which it is the preferred one. -/
def peripheralElement (h : IsTube K ν) (p : Circle × Circle) (a b : ℤ) :
    FundamentalGroup ↥Kᶜ (h.boundaryTorus p) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (peripheralLoop h p a b))

end Published3

end
