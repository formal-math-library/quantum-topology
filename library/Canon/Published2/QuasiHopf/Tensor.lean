/-
Tensor products of representations of a quasi-bialgebra.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Links2.QuasiHopf.OuterRep

/-!
# Tensor products of representations of a quasi-bialgebra

A quasi-bialgebra acts on the tensor product of two of its representations through its
comultiplication. The reassociation of threefold tensor products need not commute with these
actions, but it does after the associator `Φ` of the quasi-bialgebra has acted.

The monoidal category of finite-dimensional representations is in
`Canon.Published2.QuasiHopf.Monoidal`.

## Main definitions

* `Published2.QuasiHopf.tensorRep Q ρ σ`: the tensor product of two representations.
* `Published2.QuasiHopf.assoc Q ρ σ τ`: the associativity constraint.
-/

open TensorProduct

namespace Published2.QuasiHopf

variable {k H V W X : Type*} [CommRing k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]

/-- The **tensor product** of two representations `ρ` on `V` and `σ` on `W` of a quasi-bialgebra
`Q`: the representation on `V ⊗ W` in which `a` acts as `∑ ρ(a₁) ⊗ σ(a₂)`, where
`∑ a₁ ⊗ a₂` is the comultiplication of `a`.

See more: egno-tensor-categories p.128 -/
noncomputable def tensorRep (Q : Hopf.QuasiBialgebra k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) : H →ₐ[k] Module.End k (V ⊗[k] W) :=
  (outerRep ρ σ).comp Q.comul

/-- The **associativity constraint** of three representations of a quasi-bialgebra `Q` with
associator `Φ`: the isomorphism from `(V ⊗ W) ⊗ X` to `V ⊗ (W ⊗ X)` that lets `Φ` act and then
moves the brackets. Its inverse moves the brackets back and lets `Φ⁻¹` act.

See more: egno-tensor-categories p.128 -/
noncomputable def assoc (Q : Hopf.QuasiBialgebra k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) :
    (V ⊗[k] W) ⊗[k] X ≃ₗ[k] V ⊗[k] (W ⊗[k] X) :=
  LinearEquiv.ofLinearMap (outerRep (outerRep ρ σ) τ Q.associator.val)
      (outerRep (outerRep ρ σ) τ Q.associator⁻¹.val)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one]; rfl) ≪≫ₗ
    TensorProduct.assoc k V W X

end Published2.QuasiHopf
