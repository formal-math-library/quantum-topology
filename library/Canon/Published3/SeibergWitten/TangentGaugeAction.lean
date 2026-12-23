/-
The action of the gauge group on the tangent vectors of the Seiberg-Witten configurations.
-/
import Canon.SeibergWitten.Dirac
import Mathlib.Analysis.Complex.Circle

/-!
# The gauge action on tangent vectors

The gauge group of Seiberg-Witten theory acts on the tangent vectors of the space of configurations,
the pairs of a spinor field and a one-form, by the derivative of its action on configurations.  The
manifold carries a frame `e` and a nowhere vanishing vector field `u`, as in
`Canon.SeibergWitten.Dirac`.

## Main definitions

* `Published3.SeibergWitten.tangentGaugeAction he u γ v`: the tangent vector `γ · v`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

noncomputable section

namespace Published3.SeibergWitten

open _root_.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The **gauge action on tangent vectors** `γ · (φ, a) = (γ⁻¹ φ, a)` of a map `γ` from the manifold
to the unit circle.  A tangent vector of the space of configurations is the pair of a spinor field
`φ` and an imaginary valued one-form `a = i b`, given by the values `v x = (φ x, b x)`.  This is the
derivative at `t = 0` of the gauge action on the configurations `(ψ + t φ, A + t a)`, whichever
configuration `(ψ, A)` is taken.

See more: bohn-intro-sw-3-manifolds p.17
Convention: frame model, `e` orthonormal, spin-c structure of the nowhere zero field `u` (direction `0` where `u` vanishes); `a = i b` with `b` real, by its components in `e`; `γ` and `v` need not be smooth. -/
def tangentGaugeAction (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (γ : M → Circle) (v : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (spinorSMul (direction he u x) (γ x)⁻¹ (v x).1, (v x).2)

end Published3.SeibergWitten

end
