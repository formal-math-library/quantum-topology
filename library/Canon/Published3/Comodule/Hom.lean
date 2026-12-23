/-
Maps of right comodules.
-/
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Maps of right comodules

A map of comodules over a coalgebra is a linear map that commutes with the coactions.  The maps
from one comodule to another form a submodule of the linear maps.

## Main definition

* `Published3.comoduleHom P Q`: the maps from the right comodule `P` to the right comodule `Q`.
-/

open TensorProduct

namespace Published3

/-- The **comodule maps** from a right comodule `P` on the module `M` to a right comodule `Q` on the
module `N`, over the same coalgebra `C`: the linear maps `f : M → N` that commute with the
coactions, `π_N ∘ f = (f ⊗ id) ∘ π_M`.  They form a submodule of the linear maps from `M` to `N`;
an element of it is a morphism of comodules.

See more: standard notion (Baker, Notes on Hopf algebras over fields, §4.2, after Definition 4.6)
See more: bruner-rognes-ass-tmf p.116
See more: egno-tensor-categories p.29
Convention: the comodules are right ones and have no grading; Bruner and Rognes have graded left comodules. -/
noncomputable def comoduleHom {R C M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (P : RightComodule R C M) (Q : RightComodule R C N) : Submodule R (M →ₗ[R] N) :=
  LinearMap.eqLocus (LinearMap.llcomp R M N (N ⊗[R] C) Q.coact)
    (LinearMap.lcomp R (N ⊗[R] C) P.coact ∘ₗ LinearMap.rTensorHom C)

end Published3
