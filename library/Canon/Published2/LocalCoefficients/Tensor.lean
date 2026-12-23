import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The tensor product of two systems of local coefficients

## Main definition

* `Published2.LocalCoefficients.tensor L M`: the system whose fibres are the tensor products of the
  fibres of `L` and `M`.
-/

universe u v w w'

open scoped TensorProduct

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The **tensor product** `L ⊗ M` of two systems of local coefficients: its fibre over a point is
the tensor product over `R` of the two fibres there, and a path acts on both factors.

See more: fnop-foundations-four-manifolds p.134
Convention: the source has modules over the fundamental group of a connected space, with the diagonal action on their tensor product over the integers; here `R` is any commutative ring and no base point is chosen. -/
def tensor (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X) :
    LocalSystem.{u, v, max w w'} R X where
  obj x := ModuleCat.of R (L.obj x ⊗[R] M.obj x)
  map γ := ModuleCat.ofHom (TensorProduct.map (L.map γ).hom (M.map γ).hom)
  map_id x := by
    rw [L.map_id, M.map_id]
    exact ModuleCat.hom_ext TensorProduct.map_id
  map_comp γ δ := by
    rw [L.map_comp, M.map_comp]
    exact ModuleCat.hom_ext (TensorProduct.map_comp _ _ _ _)

end Published2.LocalCoefficients
