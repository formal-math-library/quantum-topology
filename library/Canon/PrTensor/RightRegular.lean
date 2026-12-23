/-
The central algebras that are regular as modules over their target.
-/
import Canon.PrTensor.Central

/-!
# Central algebras that are regular modules over the target

A 1-morphism from `A` to `B` in the Morita theory of braided tensor categories is a tensor
category `C` with a central functor from `A ⊠ Bᵇᵒᵖ`, and in particular a module category over `B`.

* `PrTensor.CentralAlg.IsRightRegular C`: this module category is `B` as a module over itself.
  For `A` the category of vector spaces, `C` is then `B` as a 1-morphism from the unit to `B`,
  the one that is used as a boundary condition of the field theory of `B`.
-/

namespace PrTensor

open CategoryTheory

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

namespace CentralAlg

/-- An `A`–`B`-central algebra `C` is right regular if the functor `b ↦ F (𝟙 ⊠ b)` from `B` to
the tensor category `C`, its central functor on the second factor without the half-braidings, is
an equivalence of categories.  It is then a monoidal equivalence by which `C`, as a module
category over `B` by `c ⊙ b = c ⊗ F (𝟙 ⊠ b)`, is `B` acting on itself.

Convention: regularity is on the side of the target, and A is any braided tensor category; for A the category of vector spaces this is B seen as a Vect–B-algebra. The half-braidings on the image are not compared with those of B: that F is braided fixes them.

See more: brochier-jordan-snyder-dualizability p.35
See more: freed-teleman-gapped-boundary-3d p.2 -/
def IsRightRegular (C : CentralAlg A B) : Prop :=
  (C.right ⋙ Center.forget C.carrier).IsEquivalence

end CentralAlg

end PrTensor
