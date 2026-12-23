/-
The twist of the category of weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledRibbonOperator
import Canon.Lemmas.QuantumGroup.UnrolledTwist

/-!
# The twist of the weight modules of `U_q^H sl(2)`

The ribbon operator `θ` of the unrolled quantum group at `q = exp (π i / r)` commutes with the
action of the algebra on a weight module, commutes with the morphisms of weight modules, and is
invertible.  The twist of the category of weight modules is the action of its inverse.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.ribbonOperatorEquiv`: the ribbon operator as a linear
  automorphism of a weight module.
* `QuantumGroup.UnrolledSl2.WeightModuleB.twist`: the twist `v ↦ θ⁻¹ v`, a natural automorphism of
  the identity functor.
-/

open CategoryTheory

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The ribbon operator `WeightModuleB.ribbonOperator V` of a weight module `V`, as a linear
automorphism of `V`. -/
noncomputable def ribbonOperatorEquiv {r : ℕ} [NeZero r] (V : WeightModuleB r) :
    V.obj.V ≃ₗ[ℂ] V.obj.V :=
  LinearEquiv.ofBijective (ribbonOperator V) (ribbonSum_bijective V)

/-- The twist of the category of weight modules of the unrolled quantum group at
`q = exp (π i / r)`, `r ≠ 0`: the natural automorphism of the identity functor whose component
`θ_V : V → V` at a weight module `V` is `v ↦ θ⁻¹ v`, the inverse of the operator
`θ = WeightModuleB.ribbonOperator V` on `V`.

Convention: the source takes `r ≥ 2`; the same formula is kept for `r = 1`, outside that range: there `q = -1`, `E` and `F` act by zero, and the twist multiplies a weight vector of weight `μ` by `q ^ (μ² / 2)`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable def twist (r : ℕ) [NeZero r] : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r) :=
  NatIso.ofComponents
    (fun V => (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv (ribbonOperatorEquiv V).symm
      (Hopf.IsRepHom.symm (e := ribbonOperatorEquiv V) (isRepHom_ribbonSum V))))
    (fun {V W} f => by
      apply ObjectProperty.hom_ext
      apply Hopf.FDRep.hom_ext
      change (ribbonOperatorEquiv W).symm.toLinearMap ∘ₗ f.hom.1 =
        f.hom.1 ∘ₗ (ribbonOperatorEquiv V).symm.toLinearMap
      refine LinearMap.ext fun v => (ribbonOperatorEquiv W).injective ?_
      have h := LinearMap.congr_fun (comp_ribbonSum f.hom.2) ((ribbonOperatorEquiv V).symm v)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact Eq.trans (congrArg f.hom.1 ((ribbonOperatorEquiv V).apply_symm_apply v).symm) h)

end WeightModuleB

end UnrolledSl2

end QuantumGroup
