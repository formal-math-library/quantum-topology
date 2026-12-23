import Mathlib.LinearAlgebra.Trace

/-!
# Partial trace of an endomorphism of a tensor product

For finite free modules `M` and `N`, an endomorphism of `M ⊗ N` is contracted over `N` to an
endomorphism of `M`.
-/

open TensorProduct

namespace Canon

variable {k M N : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]
  [AddCommGroup N] [Module k N] [Module.Free k N] [Module.Finite k N]

/-- The partial trace over the right factor: the linear map `End (M ⊗ N) → End M` that sends
`p ⊗ q` to the trace of `q` times `p`.

-/
noncomputable def partialTraceRight : Module.End k (M ⊗[k] N) →ₗ[k] Module.End k M :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ
    (LinearMap.trace k N).lTensor (Module.End k M) ∘ₗ
      (homTensorHomEquiv k M N M N).symm.toLinearMap

end Canon
