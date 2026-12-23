import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Maps of comodules

For left comodules over a coalgebra, the linear maps that commute with the coactions form a
submodule of all linear maps.
-/

noncomputable section

open TensorProduct

variable {R C L N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid L] [Module R L] [AddCommMonoid N] [Module R N]

/-- The module `Hom_C(L, N)` of comodule maps: the equaliser of `f ↦ ν_N ∘ f` and
`f ↦ (1 ⊗ f) ∘ ν_L` from `Hom(L, N)` to `Hom(L, C ⊗ N)`.

See more: egno-tensor-categories p.29
Convention: ungraded, as for the comodules of EGNO §1.9 and §8.3 that it serves: all linear maps commuting with the coactions, over a commutative semiring; where a source has graded comodules (Bruner–Rognes), this is the same equaliser for the trivial grading.
See more: bruner-rognes-ass-tmf, Definition 2.4.
Catalogue: ht-def-cotensor-product. -/
def LeftComodule.hom (P : LeftComodule R C L) (Q : LeftComodule R C N) :
    Submodule R (L →ₗ[R] N) :=
  LinearMap.eqLocus (LinearMap.llcomp R L N (C ⊗[R] N) Q.coact)
    (LinearMap.lcomp R (C ⊗[R] N) P.coact ∘ₗ LinearMap.lTensorHom C)
