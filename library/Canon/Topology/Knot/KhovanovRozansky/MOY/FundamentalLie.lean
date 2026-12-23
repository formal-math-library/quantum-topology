import Canon.Lemmas.Algebra.Lie.ExteriorPowerDerivation

/-!
# The fundamental representations of `sl_n`

The Lie algebra `sl_n` of traceless `n × n` matrices acts on the column vectors `V = kⁿ` by matrix
multiplication. Its `i`-th fundamental representation `LieAlgebra.SpecialLinear.fundamentalRep`
is the exterior power `Λⁱ V`, on which a matrix `X` acts as a derivation:
`X · (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ X vⱼ ∧ … ∧ vᵢ`.

Exactly one Lie algebra homomorphism from `sl_n` to the endomorphisms of `Λⁱ V` has this formula
on the pure wedges (`LieAlgebra.SpecialLinear.existsUnique_lieHom_forall_apply_ιMulti`); the
definition is that homomorphism.
-/

universe u

namespace LieAlgebra.SpecialLinear

open exteriorPower

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `i`-th fundamental representation of the Lie algebra `sl_n` of traceless `n × n` matrices
over `k`: the Lie algebra homomorphism `ρ` from `sl_n` to the endomorphisms of the exterior power
`Λⁱ V` of the space `V = kⁿ` of column vectors in which a matrix acts as a derivation,
`ρ X (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ X vⱼ ∧ … ∧ vᵢ`, where `X vⱼ` is the product of the matrix `X`
and the column vector `vⱼ`. There is exactly one such homomorphism, by the lemma named in the
term. For `i = 1` it is the defining representation on `V`.

Convention: `k` is any commutative ring and `n`, `i` are any natural numbers; the source has `k = ℂ`, `n ≥ 2` and `1 ≤ i ≤ n - 1`.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.3 -/
noncomputable def fundamentalRep (k : Type u) [CommRing k] (n i : ℕ) :
    sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k)) :=
  Exists.choose
    (show ∃! ρ : sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k)),
      ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k), ρ X (ιMulti k i v) =
        ∑ j, ιMulti k i (Function.update v j ((X : Matrix (Fin n) (Fin n) k).mulVec (v j)))
    from existsUnique_lieHom_forall_apply_ιMulti k n i)

end LieAlgebra.SpecialLinear
