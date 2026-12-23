/-
The infinitesimal action of the gauge group on Seiberg-Witten configurations.
-/
import Canon.SeibergWitten.NondegenerateSign

/-!
# The infinitesimal gauge action

The gauge group of a three-manifold acts on the configurations of Seiberg-Witten theory by
`γ · (ψ, A) = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`.  An infinitesimal gauge transformation is an imaginary valued
function `i f`, and the derivative of the action along it is the variation `(-(i f) ψ, 2 d(i f))` of
the configuration.  The manifold carries a frame `e` and a nowhere vanishing vector field `u`, as in
`Canon.SeibergWitten.Dirac`.

## Main definitions

* `Published3.SeibergWitten.infinitesimalGauge he u ψ f`: the variation of a configuration with
  spinor `ψ` by the infinitesimal gauge transformation `i f`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

noncomputable section

namespace Published3.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The operator `G_(ψ,A)`, the derivative at the identity of the gauge orbit map `γ ↦ γ · (ψ, A)`:
the infinitesimal gauge transformation `i f`, with `f` a real function on `M`, goes to the variation
`(-(i f) ψ, 2 d(i f))` of the configuration `(ψ, A)`.  The value at `x` is the pair of the spinor
`-(i f x) ψ x`, where `i` acts through the direction of `u`, and of the components `2 (e i f)(x)` of
the one-form `2 df` in the frame `e` (`SeibergWitten.gaugeBlock`).  It does not depend on the gauge
field `A`.

See more: bohn-intro-sw-3-manifolds p.22
Convention: frame model, `e` orthonormal, spin-c structure of the nowhere zero field `u`; imaginary functions and one-forms are divided by `i`; the source's `f` is smooth, here `df` is `0` where `f` is not differentiable. -/
def infinitesimalGauge (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) (f : M → ℝ) (x : M) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  _root_.SeibergWitten.gaugeBlock he u x (ψ x) (f x, fun i => frameDeriv e i f x)

end Published3.SeibergWitten
