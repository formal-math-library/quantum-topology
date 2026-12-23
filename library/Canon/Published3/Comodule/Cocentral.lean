/-
Cocentral maps of coalgebras.
-/
import Mathlib.RingTheory.Coalgebra.Hom

/-!
# Cocentral maps of coalgebras

## Main definition

* `Published3.IsCocentral`: cocentral maps of coalgebras.
-/

open TensorProduct Coalgebra

namespace Published3

/-- A map `π : C → D` of coalgebras, for example of Hopf algebras, is **cocentral** if
`∑ π(c₁) ⊗ c₂ = ∑ π(c₂) ⊗ c₁` for all `c` in `C`.

See more: standard textbooks -/
def IsCocentral {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid D] [Module R D] [Coalgebra R D] (π : C →ₗc[R] D) : Prop :=
  π.toLinearMap.rTensor C ∘ₗ comul =
    π.toLinearMap.rTensor C ∘ₗ (TensorProduct.comm R C C).toLinearMap ∘ₗ comul

end Published3
