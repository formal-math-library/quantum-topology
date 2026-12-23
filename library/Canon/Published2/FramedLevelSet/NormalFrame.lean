import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The normal framing of a regular level set

At a point of a regular level set of a map `f` the derivative of `f` identifies the normal space of
the level set with the target of `f`. So the normal bundle of the level set is framed, as Pontryagin
observed.

## Main definition

* `Published2.FramedLevelSet.normalFrame f x h`: the normal vectors at `x` that `f` singles out.
-/

namespace Published2.FramedLevelSet

/-- The **normal framing of a regular level set** in a Euclidean space `V`, for a map `f` from `V`
to a vector space `W`, at a point `x` at which the derivative of `f` is onto: the isomorphism from
`W` to the normal space of the level set, the orthogonal complement of the kernel of the derivative,
that is inverse to the derivative. It sends a basis of `W` to a basis of the normal space.

See more: freed-cobordism-hypothesis p.4
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.211.
See more: Freed, Bordism: Old and New, Lecture 2, after Definition 2.31
Original citation: Milnor, Topology from the Differentiable Viewpoint.
See more: standard notion (Freed, Bordism: Old and New, Definition 2.31 and the paragraph after it: the framing
that a regular value pulls back to the orthogonal complement of the tangent space of its level set)
Convention: the orthogonal complement of the kernel of the derivative stands for the quotient by it, the normal space of the sources, and a Euclidean space for the manifold. -/
noncomputable def normalFrame {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (x : V)
    (h : Function.Surjective (fderiv ℝ f x)) : W ≃ₗ[ℝ] (fderiv ℝ f x).kerᗮ :=
  ((fderiv ℝ f x : V →ₗ[ℝ] W).quotKerEquivOfSurjective h).symm.trans
    (Submodule.quotientEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal _))

end Published2.FramedLevelSet
