/-
The Gaussian elements in the Cartan part of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhCartan
import Canon.QuantumGroup.UhRMatrix

/-!
# Gaussian elements of `U_h(𝔤)`

The ribbon element of the `h`-adic quantum group, its Drinfeld element and the values of the
universal R-matrix under the multiplication all have a factor in the completed Cartan part of the
form `K_γ exp (s h Q)`, where `Q` is the element of degree two in the Cartan generators that belongs
to the invariant form.  On a vector of weight `λ` it acts as the scalar
`exp (t h (γ, λ) + s h (λ, λ))`.

## Main definition

* `Published3.QuantumGroup.gaussianElement k C t hC γ s`: the element `K_γ exp (s h Q)`.
-/

namespace Published3.QuantumGroup

open PowerSeries _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The **Gaussian element** `K_γ exp (s h • ∑_{i,j} d_i c_ij d_j • H_i H_j)` of the `h`-adic
quantum group `U_h(𝔤)` of a Cartan datum `C` of finite type, for an element `γ` of the root lattice
and a scalar `s`, where `(c_ij)` is the inverse of the matrix `(d_i a_ij)` of the inner products of
the simple roots.  For `γ = -2ρ` and `s = -t` it is the Cartan part `r₀ = K_{-2ρ} μ(D⁻¹)` of the
ribbon element, `D` being the Cartan part of the universal R-matrix and `μ` the multiplication.

See more: habiro-le-unified-simple-lie p.44
Convention: wider than the source, whose `r₀` is the case `t = 1/2`, `γ = -2ρ`, `s = -1/2`; the generators `H i` of `UhB` are normalised as coroots, so that its `H_α` is `d_i • H_i` and its `H̆_α / d_α` is `∑_j c_ij d_j • H_j`. -/
noncomputable def gaussianElement (_hC : C.IsFiniteType) (γ : I →₀ ℤ) (s : k⟦X⟧) : UhB k C t :=
  (UhB.rootK k C t γ : UhB k C t) * Hadic.exp k ((X * s : k⟦X⟧) • ∑ i, ∑ j,
    (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
      (UhB.H k C t i * UhB.H k C t j))

end Published3.QuantumGroup
