/-
The doubly warped metrics on three-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Doubly warped metrics

A Riemannian metric on an open subset of `ℝ³` is, in coordinates, a function with values in the
bilinear forms on `ℝ³`.

* `Published3.Riemannian.warpedMetric f h`: the metric `dr² + f(r)² dμ² + h(r)² dλ²` in the
  coordinates `(r, μ, λ)`.
-/

namespace Published3.Riemannian

/-- The **doubly warped metric** `dr² + f(r)² dμ² + h(r)² dλ²` on `ℝ³` with the coordinates
`(r, μ, λ) = (y 0, y 1, y 2)`, as a function of the point `y` with values in the bilinear forms.

On a solid torus it is used with the cylindrical coordinates in which `r ≤ 0` and `-r` is the
distance to the boundary torus, while `μ` and `λ`, going from `0` to `1`, run once around a meridian
and once along the torus.  Then the circles at the distance `-r` from the boundary have length `f r`
around the meridian and `h r` along the torus, where `f` and `h` are positive.

See more: purcell-hyperbolic-knot-theory p.280
Convention: f and h are any real functions, and the coordinates range over all of ℝ³; the form is a Riemannian metric where f and h are smooth without zeros. -/
noncomputable def warpedMetric (f h : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  let square (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i)
  square 0 + f (y 0) ^ 2 • square 1 + h (y 0) ^ 2 • square 2

end Published3.Riemannian
