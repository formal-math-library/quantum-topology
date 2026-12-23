/-
The Berry connection of a family of vectors.
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# The Berry connection

A map `v` from a manifold into a complex inner product space that does not vanish spans a complex
line at every point.  The orthogonal projection of the derivative to this line is a connection on
the line bundle, and in the frame `v / ‖v‖` of length one it is `-i A` with a real one-form `A`.

## Main definitions

* `Published3.berryConnection I v`: this one-form `A`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The **Berry connection** of a smooth map `v` without zeros from a smooth manifold to a complex
inner product space: the real one-form `A = -Im ⟨v, dv⟩ / ‖v‖²`, which is `i ⟨v, dv⟩` for vectors of
length one.  Berry's phase of a loop is the integral of `A`.  The line spanned by `v` has the
connection form `-i A` in the frame `v / ‖v‖`, when it carries the metric and the connection that it
inherits from the inner product space.

Original citation: Berry, Quantal phase factors accompanying adiabatic changes.
See more: standard notion (Xiao–Chang–Niu, Berry phase effects on electronic properties, arXiv:0907.2021,
Section I.C.1, equation (1.6) (after Berry, 1984))
Convention: the inner product is linear in the second variable; where `v` vanishes or has no derivative the form is `0`. -/
def berryConnection [IsManifold I ∞ M] (v : M → V) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) <|
    -(‖v x‖ ^ 2)⁻¹ •
      (Complex.imCLM ∘L (innerSL ℂ (v x)).restrictScalars ℝ ∘L mfderiv I 𝓘(ℝ, V) v x)

end Published3
