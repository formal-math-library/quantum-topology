import Canon.AlgebraicTopology.SingularCohomology
import Canon.Manifold.FrameBundle

/-!
# Spin structures as cohomology classes of the frame bundle

In the form of Milnor, a spin structure on an oriented manifold is a class in the first cohomology
of its oriented frame bundle with coefficients `ℤ/2` whose restriction to every fibre is not zero.

## Main definition

* `Published3.IsSpinCohomologyClass w`: the class `w` is a spin structure.
-/

open scoped Manifold
open AlgebraicTopology Manifold

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The inclusion of the fibre over `x` into the oriented frame bundle. -/
def frameFibreInclusion (o : Manifold.Orientation I M) (x : M) :
    C({p : OrientedFrameBundle o // OrientedFrameBundle.proj p = x}, OrientedFrameBundle o) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The class `w` in the first cohomology of the oriented frame bundle of a manifold, with
coefficients `ℤ/2`, is a **spin structure in the form of Milnor**: its restriction to each fibre is
not zero. In dimension at least two the first cohomology of a fibre has two elements, so the
restriction is its generator.

Original citation: Lawson, Michelsohn, Spin geometry.
See more: standard notion (Milnor, Spin structures on manifolds; Redden, String structures and canonical
3-forms, arXiv:0912.2086, Proposition 2.11; Cimasoni and Reshetikhin, Dimers on surface graphs and
spin structures. I, arXiv:math-ph/0608070)
Convention: the frames are all the positively oriented bases of the tangent spaces, not only the orthonormal ones, so that no metric is chosen; in dimension at most one no class is a spin structure. -/
def IsSpinCohomologyClass {o : Manifold.Orientation I M}
    (w : singularCohomologyB (ZMod 2) (OrientedFrameBundle o) (ZMod 2) 1) : Prop :=
  ∀ x : M, singularCohomologyB.map (ZMod 2) (ZMod 2) 1 (frameFibreInclusion o x) w ≠ 0

end Published3
