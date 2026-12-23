/-
The connection on the trivial bundle over a normed space given by a one-form.
-/
import Canon.Gauge.Connection

/-!
# Connections on a normed space given by one-forms

A connection on the trivial principal `G`-bundle over a manifold is a smooth one-form with values in
the Lie algebra of `G`. On a normed space `E` such a form is a smooth map from `E` to the linear
maps from `E` to the algebra of `G`.

## Main definitions

* `Published2.GaugeTheory.ofOneForm A hA hG`: the connection with the connection form `A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.GaugeTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The **connection of a one-form**: a smooth one-form `A` on a normed space `E` whose values lie
in the Lie algebra of the matrix group `G` is the connection form of a connection on the trivial
principal `G`-bundle over `E`.

See more: freed-remarks-chern-simons p.5
Convention: the form is given as a function that sends a point to a linear map on `E`; `G` may be any multiplicative submonoid of a real normed algebra, as for the connections of the library. -/
def ofOneForm (A : E → E →L[ℝ] 𝔸) (hA : ContDiff ℝ ∞ A)
    (hG : ∀ x v, A x v ∈ Gauge.lieAlgebra G) : Gauge.Connection 𝓘(ℝ, E) E G where
  toFun x := ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (A x)
  smooth' := (Manifold.isSmoothForm_self_iff _).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
      (0 : Fin 1)).contDiff.comp hA)
  mem_lieAlgebra' x w := hG x (w 0)

end Published2.GaugeTheory

end
