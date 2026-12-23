/-
The framed fibres of the product of a surface with the circle.
-/
import Canon.Skein.FramedLink
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Framed fibres of a surface times a circle

In the product `F × S¹` of a surface with the circle the fibre `{x} × S¹` over a point `x` of `F`
becomes a framed knot once a direction in the surface is chosen at `x`: the band of the framing is
the product of a short arc in this direction with the circle.  These framed knots are the generator
of the skein module of the solid torus `D² × S¹`.

## Main definitions

* `Published3.IsFramedFibre p L`: the framed link `L` is the fibre over the base point of the
  tangent vector `p`, framed by `p`.
-/

open Set
open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The framed link `L` of the product `F × S¹` of a surface `F` with the circle is the **framed
fibre** of the tangent vector `p` of `F`: the fibre `{x} × S¹` over the base point `x` of `p`,
framed by `p`.  Its band is the product of the circle with a smooth embedded arc of `F` that passes
through `x` with the velocity `p`.  There is none if `p` is zero.

See more: gilmer-masbaum-skein-surface-times-circle p.6
Convention: the source takes a point of the square `I × I` and frames its fibre by one of the factors `I`; here the direction is that of a tangent vector, and the width of the band is free; defined for manifolds `F` of any dimension. -/
def IsFramedFibre (p : Bundle.TotalSpace E (TangentSpace I : F → Type _))
    (L : Skein.FramedLink (I.prod (𝓡 1)) (F × Circle)) : Prop :=
  ∃ c : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ ⟨c 0, mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)⟩ = p ∧
    InjOn c (Icc (-1) 1) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0) ∧
      (L : Set (F × Circle)) = (c '' Icc (-1) 1) ×ˢ univ

end Published3
