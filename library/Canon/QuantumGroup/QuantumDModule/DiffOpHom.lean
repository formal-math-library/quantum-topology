/-
The homomorphism from the elliptic double to Jordan's algebra of differential operators.
-/
import Canon.QuantumGroup.QuantumDModule.DiffOp
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift

/-!
# From `D_q(U)` to `D_U`

The canonical matrices `A_W` of Jordan's algebra `D_U` and the images of `(ρ_W ⊗ id)(R₂₁ R)`
satisfy the relations of the elliptic double, so there is exactly one algebra homomorphism
`D_q(U) → D_U` that takes the two families of canonical matrices to them.  Along it every module
over `D_U` is a module over `D_q(U)`.

## Main definitions

* `Hopf.RibbonCompletion.DiffOp.ofEllipticDouble`: the homomorphism `D_q(U) → D_U`.
* `Hopf.RibbonCompletion.DiffOp.restrict`: a module over `D_U` as a module over `D_q(U)`.
-/

universe u v

open TensorProduct

noncomputable section

namespace Hopf

namespace RibbonCompletion

namespace DiffOp

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- Rosso's map extended to `D_q(U)`: the algebra map `D_q(U) → D_U` that takes `A_W` to `A_W`
and `B_W` to the image of `(ρ_W ⊗ id)(R₂₁ R)` for every module `W` of the class, that is, the
identity on the reflection equation algebra of the first copy and Rosso's map
`f ↦ (f ⊗ id)(R₂₁ R)` on that of the second. Where Rosso's map is an isomorphism onto the locally
finite part `U'`, so is this map onto the Heisenberg double `A ⊗ U'` of the source:
`Hopf.RibbonCompletion.DiffOp.injective_and_range_ofEllipticDouble`. The canonical matrices of the
two copies generate `D_q(U)`, so there is only one such map. Composed with an action of `D_U` it
makes every module over `D_U` one over `D_q(U)`.

See more: bzbj-integrating-quantum-groups p.46
See more: jordan-quantum-d-modules p.12
Convention: Rosso's map extended to D_q(U) with values in D_U in place of the Heisenberg double to which the source identifies it; it is a map for every ribbon completion, injective or not. -/
def ofEllipticDouble : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp :=
  Classical.choose
    (p := fun φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp => ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matA 𝓡 W hW) =
          matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
            (EllipticDouble.matB 𝓡 W hW) = matB 𝓡 W hW)
    (EllipticDouble.exists_algHom (isFusionFamily_matA 𝓡) (isFusionFamily_matB 𝓡)
      (isCrossed_matA_matB 𝓡))

/-- The quantum D-module over `D_q(U)` underlying a module `M` over `D_U`, given by the action
`α`: its restriction along `D_q(U) → D_U`, so that `A_W` acts as `A_W` and `B_W` as the image of
`(ρ_W ⊗ id)(R₂₁ R)`.  Where Rosso's map is an isomorphism onto `U'`, this is the restriction of `M`
to the subalgebra `A ⊗ U'` of `D_U`:
`Hopf.RibbonCompletion.DiffOp.injective_and_range_ofEllipticDouble`.

See more: jordan-quantum-d-modules p.9
See more: standard notion (restriction of scalars of a module along an algebra homomorphism)
Convention: the subalgebra A ⊗ U' ⊂ D_U, whose action is all that the constructions need of M by the footnote on p. 9, is taken as D_q(U) with its map to D_U; U' enters as the image of Rosso's map. -/
def restrict {M : Type*} [AddCommGroup M] [Module k M] (α : 𝓡.DiffOp →ₐ[k] Module.End k M) :
    𝓡.EllipticDouble →ₐ[k] Module.End k M :=
  α.comp (ofEllipticDouble 𝓡)

end DiffOp

end RibbonCompletion

end Hopf

end
