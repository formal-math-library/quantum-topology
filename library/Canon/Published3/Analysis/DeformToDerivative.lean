/-
The deformation of a map of Euclidean space to its derivative at the origin.
-/
import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# The deformation of a map to its derivative

An embedding `f` of Euclidean space is deformed to an affine one by looking at ever smaller balls
about the origin and blowing them up to unit size.  For an arc this is the family of its initial
pieces, each scaled up to the length of the whole parameter interval.

## Main definitions

* `Published3.deformToDerivative f t`: the map `f` conjugated by the scaling with factor `t`, which
  for `t = 0` is the first order approximation of `f` at the origin.
-/

namespace Published3

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **deformation of `f` to its derivative** at the origin, at the time `t`: the map
`x ↦ (f (t x) - f 0) / t + f 0` for `t ≠ 0`, and `x ↦ D₀f x + f 0` for `t = 0`.

See more: ayala-francis-factorization-homology p.9 ; ayala-francis-primer p.4
Convention: the source deforms embeddings of `ℝⁿ` in itself over the times `0 ≤ t ≤ 1`; here `f` is any map of real normed spaces and `t` any real number; if `f` has no derivative at the origin, `D₀f` reads as zero. -/
noncomputable def deformToDerivative (f : E → F) (t : ℝ) (x : E) : F :=
  (if t = 0 then fderiv ℝ f 0 x else t⁻¹ • (f (t • x) - f 0)) + f 0

end Published3
