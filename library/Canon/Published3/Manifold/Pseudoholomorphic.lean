/-
Holomorphic maps between almost complex manifolds.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Holomorphic maps between almost complex manifolds

An almost complex structure on a smooth manifold is an endomorphism of every tangent space with
square `-1`.  A smooth map between two such manifolds is holomorphic if its derivative commutes with
these endomorphisms.

## Main definition

* `Published3.IsPseudoholomorphic J J' u`: the map `u` is `(J, J')`-holomorphic.
-/

namespace Published3

open scoped Manifold ContDiff

/-- The map `u` from the smooth manifold `X` with the almost complex structure `J` to the smooth
manifold `X'` with the almost complex structure `J'` is **`(J, J')`-holomorphic**: it is smooth, and
its derivative satisfies `du ∘ J = J' ∘ du`.  If `u` is a diffeomorphism, this says that `u` carries
`J` to `J'`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Diederich–Sukhov, Plurisubharmonic exhaustion functions and almost complex Stein structures,
arXiv:math/0603417, Section 2; Viaclovsky, Topics in Differential Geometry, Definition 2.6; Wendl,
Lectures on Symplectic Field Theory, arXiv:1612.01009
Convention: for any endomorphisms `J` and `J'` of the tangent spaces; their squares are not asked to be `-1`. -/
def IsPseudoholomorphic {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X']
    (J : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    (J' : ∀ x : X', TangentSpace I' x →L[ℝ] TangentSpace I' x) (u : X → X') : Prop :=
  ContMDiff I I' ∞ u ∧ ∀ (x : X) (v : TangentSpace I x),
    mfderiv I I' u x (J x v) = J' (u x) (mfderiv I I' u x v)

end Published3
