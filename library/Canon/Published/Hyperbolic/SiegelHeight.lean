/-
The height function of the Siegel domain.
-/
import Mathlib.Analysis.Complex.Norm

/-!
# The height function of the Siegel domain

Let `V` be a complex inner product space. The Siegel domain in `V × ℂ`, which consists of the points
`(z, w)` with `‖z‖² / 2 < im w`, is a model of complex hyperbolic space.

* `Published.Hyperbolic.siegelHeight` is the function that is positive on this domain and zero on
  its boundary, and whose level sets are the horospheres at the point at infinity.
-/

namespace Published.Hyperbolic

/-- The *height function* of the Siegel domain model of complex hyperbolic space. For a complex
inner product space `V`, the model is the domain of the points `(z, w)` of `V × ℂ` with
`‖z‖² / 2 < im w`, and the height of `(z, w)` is `im w - ‖z‖² / 2`.

Original citation: Goldman, Complex Hyperbolic Geometry.
See more: standard notion (Lu, Yang, Sharp Hardy-Sobolev-Maz'ya, Adams and Hardy-Adams inequalities,
arXiv:2106.02103, §2.1, (2.1))
Convention: the last coordinate of a point of the domain has positive imaginary part, and the norm enters with the factor `1 / 2`. -/
noncomputable def siegelHeight {V : Type*} [NormedAddCommGroup V] (p : V × ℂ) : ℝ :=
  p.2.im - ‖p.1‖ ^ 2 / 2

end Published.Hyperbolic
