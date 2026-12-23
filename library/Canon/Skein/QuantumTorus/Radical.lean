import Canon.Skein.QuantumTorus.Based

namespace LinearMap.BilinForm

variable {E R : Type*} [AddCommGroup E] [CommRing R]

/-- A map `ζ : E → Rˣ` is a twisted homomorphism, twisted by the integer bilinear form `B`, if
`ζ(α + β) = (-1)^{B(α, β)} ζ(α) ζ(β)` for all `α, β ∈ E`; that is, `ζ` is a homomorphism up to
the sign `(-1)^{B(α, β)}`. For `E = W(τ_λ; ℤ)`, `B` the Thurston intersection form `Ω` and
`R = ℂ` it is Bonahon–Wong's twisted homomorphism `ζ : W(τ_λ; ℤ) → ℂ*`, twisted by `Ω` (more
precisely by the symmetric map `(α, β) ↦ (-1)^{Ω(α, β)}`). The constant map `1` is one exactly
when every `B(α, β)` is even, and for `B = 0` the twisted homomorphisms are the homomorphisms.
See more: bonahon-wong-representations-II, p. 9, prose.
Catalogue: qt-def-twisted-homomorphism-twisted-by-a-bilinear-form. -/
def IsTwistedHom (B : LinearMap.BilinForm ℤ E) (ζ : E → Rˣ) : Prop :=
  ∀ α β, ζ (α + β) = (-1) ^ B α β * ζ α * ζ β

end LinearMap.BilinForm
