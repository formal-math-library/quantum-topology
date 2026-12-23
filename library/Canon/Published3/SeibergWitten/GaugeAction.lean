/-
The action of the gauge group on Seiberg-Witten configurations.
-/
import Canon.SeibergWitten.Dirac

/-!
# The gauge action

A gauge transformation of a three-manifold is a map `γ` to the unit circle.  It acts on the spinors
of Seiberg-Witten theory by multiplication with `γ⁻¹` and on the connections of the determinant line
bundle by adding `2 γ⁻¹ dγ`.  The manifold carries a frame `e` and a nowhere vanishing vector field
`u`, as in `Canon.SeibergWitten.Dirac`.

## Main definitions

* `Published3.SeibergWitten.gaugeAction he u γ c`: the configuration `γ · c`.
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

/-- The **gauge action** `γ · (ψ, A) = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` of a map `γ` from the manifold to the
unit circle on a configuration, the pair of a spinor `ψ` and a connection `A = A₀ + i a`.  The
configuration is given by the values `c x = (ψ x, a x)`, and so is its image, where the component of
the one-form along `e i` is `a (e i) + 2 Im (γ⁻¹ (e i γ))`.

See more: bohn-intro-sw-3-manifolds p.17
Convention: frame model, `e` orthonormal, spin-c structure of the nowhere zero field `u`; `γ` is a complex function, meant to be smooth of modulus one, so that `γ⁻¹ dγ` is imaginary. -/
def gaugeAction (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (γ : M → ℂ)
    (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (spinorSMul (direction he u x) (γ x)⁻¹ (c x).1,
    fun i => (c x).2 i + 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im)

end Published3.SeibergWitten
