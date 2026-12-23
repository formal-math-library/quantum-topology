/-
The bar involution of a quantum group as a linear map, and the conjugate comultiplication.
-/
import Canon.Lemmas.Links3.QuantumGroup.BarHom
import Canon.QuantumGroup.CoOpposite

/-!
# The bar involution as a linear map and the conjugate comultiplication

The bar involution `u ↦ ū` of a quantum group fixes the `E_i` and the `F_i`, sends `K_μ` to `K_(-μ)`
and inverts the parameter `q`.  Over any field, and for any unit `q`, it is a linear map from the
quantum group at `q` to the one at `q⁻¹`.

## Main definitions

* `Published3.QuantumGroup.barEquiv`: the bar involution as an isomorphism of algebras.
* `Published3.QuantumGroup.barComul`: the comultiplication `Δ̄`, conjugate to `Δ` under it.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup
open scoped TensorProduct

variable (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*} [AddCommGroup Λ]
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The **bar involution** `u ↦ ū` of the quantum groups of a Cartan datum as a linear map: the
isomorphism of `k`-algebras from the quantum group `U_q` at the parameter `q` to the quantum group
at `q⁻¹` with `E_i ↦ E_i`, `F_i ↦ F_i` and `K_μ ↦ K_(-μ)`.

See more: balagovic-kolb-universal-k-matrix p.14
See more: ganev-jordan-safronov p.18
Convention: the second source takes the field `ℚ(q)` and lets `u ↦ ū` act on the scalars by `q ↦ q⁻¹`, which leads back to `U_q`; here `k` is any field, the scalars stay fixed and the relations are those for `q⁻¹`. -/
def barEquiv : Uq k q R ≃ₐ[k] Uq k q⁻¹ R :=
  AlgEquiv.ofAlgHom (barHom k R rfl) (barHom k R (inv_inv q).symm) (barHom_comp_barHom _ _)
    (barHom_comp_barHom _ _)

/-- The **conjugate comultiplication** `Δ̄` of the quantum group `U_q`, defined by
`Δ̄ (ū) = (¯ ⊗ ¯) (Δ u)` for the comultiplication `Δ` with `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`,
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` and `Δ K_μ = K_μ ⊗ K_μ`.  It is the algebra map with
`Δ̄ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `Δ̄ F_i = F_i ⊗ K_i + 1 ⊗ F_i` and `Δ̄ K_μ = K_μ ⊗ K_μ`.

See more: balagovic-kolb-universal-k-matrix p.17
See more: ganev-jordan-safronov p.18
Convention: over any field `k` and unit `q`; here `u` runs over the quantum group at `q⁻¹`, as in `barEquiv`. -/
def barComul : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  let bar : Uq k q⁻¹ R →ₐ[k] Uq k q R := (barEquiv k q R).symm
  letI := Uq.bialgebraCop k q⁻¹ R
  ((Algebra.TensorProduct.map bar bar).comp (Bialgebra.comulAlgHom k (Uq k q⁻¹ R))).comp
    (barEquiv k q R : Uq k q R →ₐ[k] Uq k q⁻¹ R)

end Published3.QuantumGroup

end
