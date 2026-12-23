/-
Pullbacks of two-forms given by their values on pairs of vectors.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The pullback of a two-form

A two-form on a normed space is given here by its values `ω y v w` at a point `y` on two vectors,
as are the Weil–Petersson and exchange forms in lambda lengths.  Its pullback along a map `Φ`
takes the values of `ω` at the image point on the images of the vectors under the derivative.

## Main definitions

* `Teichmuller.pullbackTwoForm Φ ω`: the pullback `Φ^* ω`.
-/

noncomputable section

namespace Teichmuller

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The pullback `Φ^* ω`** of a two-form `ω` on `W` along a map `Φ : V → W`: at `y` it sends
`v, w` to the value of `ω` at `Φ y` on `dΦ v` and `dΦ w`.

See more: standard textbooks
Convention: a form is given by its values on two vectors, bilinearity and antisymmetry not asked; where `Φ` is not differentiable the derivative is `0`. -/
def pullbackTwoForm (Φ : V → W) (ω : W → W → W → ℝ) (y v w : V) : ℝ :=
  ω (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w)

end Teichmuller
