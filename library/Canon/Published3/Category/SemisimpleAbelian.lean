import Canon.Lemmas.Links3.Category.SemisimpleRegular
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Semisimple categories are abelian

Every morphism `f` of a semisimple category has a generalised inverse, a morphism `g` with
`f ≫ g ≫ f = f`. Since idempotents split, it follows that `f` has a kernel and a cokernel, that
every monomorphism is a kernel and that every epimorphism is a cokernel.

## Main definition

* `Published3.semisimpleAbelian C`: the structure of an abelian category on a semisimple category.
-/

universe v u

namespace Published3

open CategoryTheory Limits

/-- The structure of an abelian category on a semisimple category `C`, that is, on an additive
category with split idempotents in which every object is a direct sum of finitely many simple
objects and two nonzero morphisms between simple objects never have composite zero. The abelian groups of
morphisms are those of `C`; what is added is that `C` has all kernels and cokernels, that each
monomorphism is the kernel of a morphism and that each epimorphism is the cokernel of one.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13 -/
@[reducible]
def semisimpleAbelian (C : Type u) [Category.{v} C] [p : Preadditive C] [IsSemisimpleCategory C] :
    Abelian C where
  toPreadditive := p
  normalMonoOfMono f _ :=
    have ⟨g, hg⟩ := exists_regular f
    nonempty_normalMono_of_regular f g hg
  normalEpiOfEpi f _ :=
    have ⟨g, hg⟩ := exists_regular f
    nonempty_normalEpi_of_regular f g hg
  has_finite_products := inferInstance
  has_kernels := ⟨fun f =>
    have ⟨g, hg⟩ := exists_regular f
    hasKernel_of_regular f g hg⟩
  has_cokernels := ⟨fun f =>
    have ⟨g, hg⟩ := exists_regular f
    hasCokernel_of_regular f g hg⟩

end Published3
