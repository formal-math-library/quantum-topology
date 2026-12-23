import Canon.Lemmas.Hopf.LarsonRadford.RegularElement

/-!
# The cotrace of a Hopf algebra and averaging over an integral

* `Published3.cotrace k H`: the cotrace of a finite-dimensional Hopf algebra `H`, an element of `H`.
* `Published3.integralAverage ρ σ Λ f`: the average over an element `Λ` of `H` of a linear map `f`
  between two representations `ρ` and `σ`.

When the antipode of `H` is an involution and the dimension of `H` is not zero in the field, the
cotrace divided by the dimension is an integral with counit `1`. Averaging over it then projects the
linear maps between two representations onto the intertwiners.
-/

namespace Published3

open Coalgebra HopfAlgebra

variable (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The **cotrace** of a finite-dimensional Hopf algebra `H`: the element `C` of `H` made of the
coproduct by closing up one of its factors with the argument, so that `φ C` is the trace of the
linear map `a ↦ ∑ φ(a₁) a₂` for every linear form `φ` on `H`.  In the double dual of `H` it is the
character of the regular representation of the dual algebra.

Convention: the second factor is closed up; for an involutory Hopf algebra, as in the source, the first one gives the same element. `H` is finite free over a commutative ring.

See more: ccc-4-manifold-invariants p.9 -/
noncomputable def cotrace [Module.Free k H] [Module.Finite k H] : H :=
  Hopf.regularElement k H

variable {k H} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The **average** `∑ σ(Λ₁) ∘ f ∘ ρ(S Λ₂)` of a linear map `f : V → W` between two representations
`ρ` and `σ` of a Hopf algebra `H` with antipode `S` over an element `Λ` of `H`.  For a left integral
`Λ` it is an intertwiner.  This is the averaging in Maschke's theorem; for a group algebra and the
mean `Λ` of the elements of the group it is the mean of the maps `σ(g) ∘ f ∘ ρ(g⁻¹)`.

Convention: `Λ` is any element of `H`; the average is that of Maschke's theorem when `Λ` is a left integral with counit `1`.

Original citation: Montgomery, Hopf Algebras and Their Actions on Rings.
See more: standard notion (Baker, Notes on Hopf algebras over fields, Theorem 5.20; Schweigert, Hopf algebras,
quantum groups and topological field theory, Theorem 3.2.22) -/
noncomputable def integralAverage (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (Λ : H)
    (f : V →ₗ[k] W) : V →ₗ[k] W :=
  TensorProduct.lift ((LinearMap.llcomp k V W W).compl₁₂ σ.toLinearMap
    (LinearMap.llcomp k V V W f ∘ₗ ρ.toLinearMap ∘ₗ antipode k)) (comul Λ)

end Published3
