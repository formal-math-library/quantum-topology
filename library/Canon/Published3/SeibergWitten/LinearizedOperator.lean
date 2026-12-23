/-
The principal symbol of the linearised Seiberg–Witten operator.
-/
import Canon.SeibergWitten.Linearization

/-!
# The principal symbol of the linearised Seiberg–Witten operator

The linearised Seiberg–Witten operator with gauge fixing `T_(ψ,A)` of a configuration on a
three-manifold `M` is a first-order operator on the triples `(φ, i b, i f)` of a spinor, an
imaginary valued one-form and an imaginary valued function.  In an orthonormal frame the fibre of
these triples at a point is `ℍ[ℝ] × (Fin 3 → ℝ) × ℝ`.

## Main definitions

* `Published3.monopolePrincipalSymbol he u x ψ a ξ`: the principal symbol of `T_(ψ,A)`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold SeibergWitten

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The **principal symbol** at the covector `ξ` of the linearised Seiberg–Witten operator
`T_(ψ,A)`: the endomorphism of the fibre at the point `x` that the operator becomes when every term
without a derivative is left out and the derivative along the `i`-th vector of the orthonormal frame
`e` is replaced by the multiplication with `ξ i`.  It does not depend on the configuration with the
spinor value `ψ` and the gauge field `A₀ + i a`, and sends `(φ, b, f)` to `(c(ξ) φ, -ξ × b + 2 f ξ,
-2 ⟨ξ, b⟩)`.

See more: bohn-intro-sw-3-manifolds p.23
Convention: frame model, with the imaginary valued one-form `i b` and function `i f` given by `b` and `f`; a derivative is replaced by `ξ i`, not by `√-1 ξ i`. -/
def monopolePrincipalSymbol (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (a ξ : Fin 3 → ℝ) : Module.End ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  linearizationAt he u x ψ a ∘ₗ LinearMap.prod 0 (LinearMap.pi fun i => ξ i • LinearMap.id)

end Published3

end
