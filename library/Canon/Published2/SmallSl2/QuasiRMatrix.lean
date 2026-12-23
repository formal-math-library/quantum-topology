/-
The two factors of the universal R-matrix of the small quantum group of sl₂.
-/
import Canon.QuantumGroup.SmallSlTwo

/-!
# The quasi-R-matrix of the small quantum group of `sl₂`

Let `ζ` be a primitive root of unity of odd order `ℓ`. The universal R-matrix of the small quantum
group `u_ζ(sl₂)` is the product `R_ζ = Θ_ζ D_ζ` of the quasi-R-matrix `Θ_ζ`, a polynomial in
`F ⊗ E`, and of the diagonal part `D_ζ`, a combination of the elements `K^i ⊗ K^j`.

## Main definitions

* `Published2.SmallSl2.quasiRMatrix`: the quasi-R-matrix `Θ_ζ`.
* `Published2.SmallSl2.diagonalPart`: the diagonal part `D_ζ`.
-/

namespace Published2.SmallSl2

open TensorProduct QuantumGroup QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- The **quasi-R-matrix** of the small quantum group `u_ζ(sl₂)`:
`Θ_ζ = ∑_{m < ℓ} (ζ⁻¹ - ζ)^m / (ζ^{m(m-1)/2} [m]!) F^m ⊗ E^m`, with the quantum factorials
`[m]! = [1] [2] ⋯ [m]` of `[j] = (ζ^j - ζ^{-j}) / (ζ - ζ⁻¹)`.

See more: cks-relation-between-wrt p.2
Convention: meant for a primitive root of unity `ζ` of odd order `ℓ`, as in the source; then `[m]!` is not zero for `m < ℓ`. -/
noncomputable def quasiRMatrix : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ :=
  ∑ m ∈ Finset.range ℓ, (((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) *
    QuantumGroup.qFactorial ζ m)) •
    ((F ζ ℓ ^ m) ⊗ₜ[k] (E ζ ℓ ^ m))

/-- The **diagonal part** of the universal R-matrix of the small quantum group `u_ζ(sl₂)`:
`D_ζ = (1/ℓ) ∑_{i, j < ℓ} ζ^{2ij} K^i ⊗ K^j`.

See more: cks-relation-between-wrt p.2
Convention: meant for a primitive root of unity `ζ` of odd order `ℓ`, as in the source; then `ℓ` is not zero in the field. -/
noncomputable def diagonalPart : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ :=
  (ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
    (ζ : k) ^ (2 * i * j) • ((K ζ ℓ ^ i) ⊗ₜ[k] (K ζ ℓ ^ j))

end Published2.SmallSl2
