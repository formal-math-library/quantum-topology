/-
Regular levels of a function on a surface with boundary.
-/
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Defs

/-!
# Regular levels of a surface with boundary

A spanning surface of a link is cut by a plane along curves that end on the link, if the plane is
transverse to the surface and to the link.  The plane is then a regular level of a coordinate.

## Main definition

* `Published3.IsRegularLevel f F C c`: the level `f = c` is regular for the surface `F` with
  boundary `C`.
-/

namespace Published3

/-- The level `f = c` is a **regular level** of the surface `F` with boundary `C`: the number `c` is
a regular value of the restrictions of `f` to `F` and to `C`.

At every point of `F` on the level the derivative of `f` is not zero on some tangent vector of `F`,
and at every point of `C` on the level it is not zero on some tangent vector of `C`.  If `f` is a
coordinate of space, the plane `f = c` is transverse to the surface and to its boundary.

Original citation: Guillemin, Pollack, Differential Topology.
See more: standard notion (Robbin–Salamon, Introduction to Differential Topology (14 August 2018), Lemma 1.3.7;
Friedl, Algebraic topology I-VI; Cohen, Bundles, Homotopy, and Manifolds, Definition 3.12)
Convention: surface and boundary are subsets of a normed space, of any dimension, and their tangent vectors are those of `tangentConeAt ℝ`; `f` is meant to be differentiable: where it is not, its derivative is `0` and the level is not regular; a level that misses the surface is regular. -/
def IsRegularLevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (F C : Set E)
    (c : ℝ) : Prop :=
  (∀ x ∈ F, f x = c → ∃ v ∈ tangentConeAt ℝ F x, fderiv ℝ f x v ≠ 0) ∧
    ∀ x ∈ C, f x = c → ∃ v ∈ tangentConeAt ℝ C x, fderiv ℝ f x v ≠ 0

end Published3
