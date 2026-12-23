import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Re-associators of weak quasi-Hopf algebras

Let `G` be an algebra over a field `k` with a multiplicative coproduct `Δ : G → G ⊗ G`, which
need not send the unit `e` of `G` to `e ⊗ e`, and a counit `ε : G → k`.  A re-associator
(Drinfel'd associator) is an element `φ` of `G ⊗ G ⊗ G` which, together with a quasi-inverse,
makes `Δ` coassociative up to conjugation, is normalised by the counit and satisfies the
pentagon relation.

## Main definitions

* `NonUnitalAlgHom.IsReassociator Δ ε φ ψ`: the element `φ` is a re-associator for `(G, Δ, ε)`
  with quasi-inverse `ψ`.
-/

open scoped TensorProduct

namespace NonUnitalAlgHom

variable {k G : Type*} [Field k] [Ring G] [Algebra k G]

/-- `Δ.IsReassociator ε φ ψ` says that `φ`, with the quasi-inverse `ψ` (written `φ⁻¹` in the
source), is a re-associator (Drinfel'd associator) for the algebra `G` with the multiplicative,
not necessarily unital, coproduct `Δ` and the counit `ε`: `ε` is a counit for `Δ`, the element
`φ` intertwines `(Δ ⊗ id)Δ` with `(id ⊗ Δ)Δ`, its middle leg is normalised by `ε`, the products
of `φ` and `ψ` are the two threefold coproducts of the unit, `φψφ = φ`, and the pentagon
relation holds in `G ⊗ G ⊗ G ⊗ G`.  Neither `φ` nor `ψ` need be invertible, and `ψφψ = ψ` is not
asked for.

Convention: `G ⊗ G ⊗ G` is bracketed as `G ⊗ (G ⊗ G)` and the fourfold tensor power as `G ⊗ (G ⊗ (G ⊗ G))`; the associativity isomorphisms of the tensor product move the other bracketings there.

See more: alekseev-grosse-schomerus-i p.36
See more: alekseev-grosse-schomerus-i p.37; alekseev-grosse-schomerus-i p.36 ; alekseev-grosse-schomerus-i p.37 -/
structure IsReassociator (Δ : G →ₙₐ[k] G ⊗[k] G) (ε : G →ₐ[k] k) (φ ψ : G ⊗[k] (G ⊗[k] G)) :
    Prop where
  /-- `(ε ⊗ id)Δ(ξ) = ξ`. -/
  counit_comul (ξ : G) : TensorProduct.lid k G (ε.toLinearMap.rTensor G (Δ ξ)) = ξ
  /-- `(id ⊗ ε)Δ(ξ) = ξ`. -/
  comul_counit (ξ : G) : TensorProduct.rid k G (ε.toLinearMap.lTensor G (Δ ξ)) = ξ
  /-- Weak quasi-coassociativity: `φ (Δ ⊗ id)Δ(ξ) = (id ⊗ Δ)Δ(ξ) φ`. -/
  mul_comul_comul (ξ : G) :
    φ * TensorProduct.assoc k G G G ((Δ : G →ₗ[k] G ⊗[k] G).rTensor G (Δ ξ)) =
      (Δ : G →ₗ[k] G ⊗[k] G).lTensor G (Δ ξ) * φ
  /-- `(id ⊗ ε ⊗ id)(φ) = Δ(e)`. -/
  counit_mid : (TensorProduct.lid k G ∘ₗ ε.toLinearMap.rTensor G).lTensor G φ = Δ 1
  /-- `ψ` is a quasi-inverse of `φ`: `φψφ = φ`. -/
  mul_quasiInv_mul : φ * ψ * φ = φ
  /-- `φψ = (id ⊗ Δ)Δ(e)`. -/
  mul_quasiInv : φ * ψ = (Δ : G →ₗ[k] G ⊗[k] G).lTensor G (Δ 1)
  /-- `ψφ = (Δ ⊗ id)Δ(e)`. -/
  quasiInv_mul : ψ * φ = TensorProduct.assoc k G G G ((Δ : G →ₗ[k] G ⊗[k] G).rTensor G (Δ 1))
  /-- The pentagon relation
  `(id ⊗ id ⊗ Δ)(φ) (Δ ⊗ id ⊗ id)(φ) = (e ⊗ φ) (id ⊗ Δ ⊗ id)(φ) (φ ⊗ e)`. -/
  pentagon :
    ((Δ : G →ₗ[k] G ⊗[k] G).lTensor G).lTensor G φ *
        TensorProduct.assoc k G G (G ⊗[k] G) ((Δ : G →ₗ[k] G ⊗[k] G).rTensor (G ⊗[k] G) φ) =
      (1 : G) ⊗ₜ[k] φ *
          (TensorProduct.assoc k G G G).toLinearMap.lTensor G
            (((Δ : G →ₗ[k] G ⊗[k] G).rTensor G).lTensor G φ) *
        (TensorProduct.assoc k G G G).toLinearMap.lTensor G
          (TensorProduct.assoc k G (G ⊗[k] G) G (φ ⊗ₜ[k] (1 : G)))

end NonUnitalAlgHom
