import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Collars of embedded tori

## Main definitions

* `Published3.IsTorusCollar I P r f`: the map `f` of space is a collar, of width `r` on each side,
  of an embedded torus with the periods `P 0` and `P 1`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `f` of `ℝ³` to the three-manifold `M` is a **collar of an embedded torus**, of width `r`
on each side, in periodic coordinates: for two linearly independent horizontal vectors `P 0` and
`P 1`, it is a local diffeomorphism on the slab `|x 2| < r`, and two points of the slab have the
same image if and only if they differ by an integral combination of `P 0` and `P 1`.  So `f` induces
an embedding of the product of the torus `ℝ² / (ℤ P 0 + ℤ P 1)` and the interval `(-r, r)`; the
torus in `M` is the image of the plane `x 2 = 0`.

See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §1.1.12)
Convention: a tubular neighbourhood of a two-sided torus with a product structure, given by the map on the universal covering; nothing is asked of `f` outside the slab. -/
def IsTorusCollar (I : ModelWithCorners ℝ E H) (P : Fin 2 → Fin 3 → ℝ) (r : ℝ)
    (f : (Fin 3 → ℝ) → M) : Prop :=
  0 < r ∧ (LinearIndependent ℝ P ∧ ∀ i, P i 2 = 0) ∧
    IsLocalDiffeomorphOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ f {x | |x 2| < r} ∧
    ∀ x y, |x 2| < r → |y 2| < r → (f x = f y ↔ ∃ m : Fin 2 → ℤ, y = x + ∑ i, m i • P i)

end Published3
