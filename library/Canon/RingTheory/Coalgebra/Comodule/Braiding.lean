/-
The exchange map of two comodules given by a bilinear form.
-/
import Canon.RingTheory.Coalgebra.Comodule

/-!
# The exchange of two comodules by a bilinear form

A bilinear form `r` on a coalgebra `H` gives the map `x ⊗ y ↦ ∑ r y₋₁ x₋₁ • y₀ ⊗ x₀` between
the tensor products of two left comodules in the two orders. When `H` is a bialgebra and `r` a
coquasitriangular form, this is the braiding of the comodules.
-/

noncomputable section

open TensorProduct

namespace LeftComodule

variable {k : Type*} [CommRing k] {H : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The map `V ⊗ W → W ⊗ V` of a bilinear form `r` and two left comodules: it sends `x ⊗ y` to
`∑ r y₋₁ x₋₁ • y₀ ⊗ x₀`.

See more: egno-tensor-categories p.218
Convention: the first argument of `r` is taken from the second factor, as the axioms require. -/
def braiding (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V) (ρW : LeftComodule k H W) :
    V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.lid k (W ⊗[k] V)).toLinearMap ∘ₗ map (lift r) LinearMap.id ∘ₗ
    (tensorTensorTensorComm k H W H V).toLinearMap ∘ₗ map ρW.coact ρV.coact ∘ₗ
    (TensorProduct.comm k V W).toLinearMap

end LeftComodule
