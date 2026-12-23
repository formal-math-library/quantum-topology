import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Partial trace over the second tensor factor

For finite free modules `W` and `V` over a commutative ring `k`, every endomorphism of `W ⊗ V`
is a sum of tensor products `f ⊗ g` of endomorphisms. The partial trace over the second factor
is the linear map `End (W ⊗ V) → End W` with `f ⊗ g ↦ tr g • f`.

## Main definitions

* `YangBaxter.endTensorEndAlgEquiv`: the algebra isomorphism `End W ⊗ End V ≃ End (W ⊗ V)`.
* `YangBaxter.partialTraceRight`: the partial trace `End (W ⊗ V) → End W`.

Its values and first properties are in `Canon.Lemmas.YangBaxter.PartialTrace`.
-/

open TensorProduct

namespace YangBaxter

variable (k : Type*) [CommRing k] (W V : Type*) [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- The canonical isomorphism of algebras `End W ⊗ End V ≃ End (W ⊗ V)` for finite free modules
`W` and `V`; it sends `f ⊗ₜ g` to the tensor product of maps `TensorProduct.map f g`. -/
noncomputable def endTensorEndAlgEquiv :
    (Module.End k W ⊗[k] Module.End k V) ≃ₐ[k] Module.End k (W ⊗[k] V) :=
  AlgEquiv.ofBijective
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := W) (N := V)) (by
      have h : ⇑(Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := W) (N := V)) =
          ⇑(homTensorHomEquiv k W V W V) := by
        funext x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul f g => simp [Module.endTensorEndAlgHom_apply]; rfl
        | add x y hx hy => simp [hx, hy]
      rw [h]
      exact (homTensorHomEquiv k W V W V).bijective)

/-- The partial trace over the second tensor factor: the linear map
`End (W ⊗ V) → End W` that sends a tensor product of maps `f ⊗ g` to `tr g • f`, for finite free
modules `W` and `V` over a commutative ring. It is the composite of the inverse of
`endTensorEndAlgEquiv`, of `id ⊗ tr : End W ⊗ End V → End W ⊗ k`, and of the identification
`End W ⊗ k ≃ End W`. With `W` a tensor power `V^{⊗ (m - 1)}` this is the map
`Tr_m : End (V^{⊗ m}) → End (V^{⊗ (m - 1)})` contracting the last upper index with the last
lower index of a matrix.

See more: murakami-intro-volume-conjecture p.4
Convention: the source's Tr_k on End(V^{⊗k}) is this map for W = V^{⊗(k-1)}, through V^{⊗(k-1)} ⊗ V ≃ V^{⊗k}; Tr_2 is the case W = V; finite free modules over a commutative ring replace finite-dimensional complex vector spaces. -/
noncomputable def partialTraceRight : Module.End k (W ⊗[k] V) →ₗ[k] Module.End k W :=
  (TensorProduct.rid k (Module.End k W)).toLinearMap ∘ₗ
    LinearMap.lTensor (Module.End k W) (LinearMap.trace k V) ∘ₗ
      (endTensorEndAlgEquiv k W V).symm.toLinearMap

end YangBaxter
