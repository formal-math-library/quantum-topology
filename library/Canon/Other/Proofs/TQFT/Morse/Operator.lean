import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.Morse.ElementaryOperator

/-!
# The operator of a Morse function on a bordism

A Morse function on a bordism of closed oriented one-manifolds cuts it into elementary slabs. The
composite of their elementary operators is the operator of the function.

## Main definitions

* `IsMorseOperator C W f U`: `U` is the operator of the bordism `W` cut along `f`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.TQFT

universe u

variable {k : Type u} [CommRing k] (C : CommFrobeniusAlgebra k) {X Y : ClosedOrientedManifold 1}

/-- `U` is the operator which `C` and the function `f` give to the bordism `W` from `X` to `Y`:
`f` is an adapted Morse function, equal to `0` on the incoming and to `1` on the outgoing end, and
for some subdivision of the unit interval there are maps into the tensors of the levels which start
as the transport along `x ↦ inCollar (x, 0)`, grow by the elementary operator of each slab, and
end in `U` followed by the transport along `y ↦ outCollar (y, 0)`.


-/
def IsMorseOperator (W : Bordism X Y) (f : W.carrier → ℝ)
    (U : labelledTensor k C.obj.X X.carrier →ₗ[k] labelledTensor k C.obj.X Y.carrier) : Prop :=
  IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary ∧
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), IsMorseSubdivision (collarModel 1) f t ∧
  ∃ (_ : ∀ i, Finite (ConnectedComponents (f ⁻¹' {t i})))
    (d₀ : X.carrier ≃ₜ f ⁻¹' {t 0}) (d₁ : Y.carrier ≃ₜ f ⁻¹' {t (Fin.last m)})
    (P : ∀ i, labelledTensor k C.obj.X X.carrier →ₗ[k] labelledTensor k C.obj.X (f ⁻¹' {t i})),
    (∀ x, (d₀ x : W.carrier) = W.inCollar (x, 0)) ∧
    (∀ y, (d₁ y : W.carrier) = W.outCollar (y, 0)) ∧
    P 0 = labelledTensor.mapHomeomorph d₀ ∧
    (∀ i : Fin m, ∃ V, IsElementaryOperator C f (t i.castSucc) (t i.succ) V ∧
      P i.succ = V ∘ₗ P i.castSucc) ∧
    P (Fin.last m) = labelledTensor.mapHomeomorph d₁ ∘ₗ U

end Canon.TQFT
