/-
The basis of the real span of the Cartan elements of a simple Lie algebra dual to the Cartan
elements.
-/
import Canon.RootSystem.NormalizedForm

/-!
# The dual basis `H̆_β / d_β` of the real Cartan subalgebra

Let `C` be the Cartan datum of a simple Lie algebra, with simple roots `α` and Cartan elements
`H_α`.  The real span `h_ℝ` of the `H_α` is realised as `I → ℝ`: a vector holds the
coefficients on the `H_α`.  Its inner product is given by `(H_α, H_β) = (α, β)`, the normalized
invariant form of the simple roots.  The fundamental weight `ᾰ_β` is the combination of the
simple roots with `(α, ᾰ_β) = δ_αβ d_α`, where `d_α = (α, α) / 2`, and `H̆_β` is the same
combination of the `H_α`.  The elements `H̆_β / d_β` form the basis of `h_ℝ` dual to the `H_α`.

## Main definitions

* `QuantumGroup.CartanDatum.dualCartanElement.fundamental`: the element `H̆_β` of `h_ℝ`.
* `QuantumGroup.CartanDatum.dualCartanElement`: the element `H̆_β / d_β` of the dual basis.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

open Classical in
/-- The element `H̆_β = H_{ᾰ_β}` of the real span `h_ℝ` of the Cartan elements `H_α`: the image
of the fundamental weight `ᾰ_β` under the linear map `λ ↦ H_λ` that sends each simple root `α`
to `H_α`.  It is the element with `(H_α, H̆_β) = δ_αβ d_α`, where `d_α = (α, α) / 2`; the value
is `0` when no element, or more than one, has these products with the `H_α`. -/
noncomputable def dualCartanElement.fundamental (β : I) : I → ℝ :=
  if h : ∃! x : I → ℝ, ∀ α : I, C.normalizedForm (Pi.single α 1) x =
      if α = β then C.normalizedForm (Pi.single α 1) (Pi.single α 1) / 2 else 0
  then h.choose else 0

/-- The element `H̆_β / d_β` of the real span `h_ℝ` of the Cartan elements `H_α` of a simple Lie
algebra with Cartan datum `C`, for the inner product `(H_α, H_β) = (α, β)` of `h_ℝ`: the member
at `β` of the basis of `h_ℝ` dual to the `H_α`.  Here `H̆_β = H_{ᾰ_β}` is the image of the
fundamental weight `ᾰ_β`, the combination of the simple roots with `(α, ᾰ_β) = δ_αβ d_α`, under
the linear map `λ ↦ H_λ` that sends each simple root `α` to `H_α`, and `d_β = (β, β) / 2`.

See more: habiro-le-unified-simple-lie p.43
See more: habiro-le-unified-simple-lie p.36
Convention: an element of `h_ℝ` is the vector of its real coefficients on the `H_α`, so that the inner product of `h_ℝ` is `CartanDatum.normalizedForm` and `λ ↦ H_λ` keeps the coefficients; the value is `0` exactly when the Cartan matrix is singular, never for a simple Lie algebra. -/
noncomputable def dualCartanElement (β : I) : I → ℝ :=
  (C.normalizedForm (Pi.single β 1) (Pi.single β 1) / 2)⁻¹ • dualCartanElement.fundamental C β

end CartanDatum

end QuantumGroup
