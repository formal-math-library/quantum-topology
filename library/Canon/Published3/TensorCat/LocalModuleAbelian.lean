/-
The abelian category of local modules over an algebra.
-/
import Canon.Lemmas.Links3.TensorCat.LocalModuleKernel

/-!
# Local modules form an abelian category

The local modules over an algebra `A` of a braided abelian category form an abelian category when
the functor `- ⊗ A` is right exact.  Kernels and cokernels are those of the underlying morphisms.

## Main definition

* `Published3.localModAbelian A`: the structure of an abelian category on the local `A`-modules.
-/

universe v u

namespace Published3

open CategoryTheory Limits MonoidalCategory

/-- The structure of an **abelian category on the local modules** over an algebra `A` of a braided
monoidal category `C` that is abelian, with a tensor product that is additive in each variable and
for which `- ⊗ A` is right exact. The abelian groups of module maps are those of morphisms of `C`;
what is added is that there are finite products, kernels and cokernels, and that each monomorphism
is a kernel and each epimorphism a cokernel. The algebra need not be commutative or separable. -/
@[reducible]
noncomputable def localModAbelian {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Abelian C] [MonoidalPreadditive C] (A : C) [MonObj A]
    [PreservesFiniteColimits (tensorRight A)] : Abelian (TensorCat.LocalMod A) :=
  have := LocalMod.hasKernels A
  have := LocalMod.hasCokernels A
  have := LocalMod.hasFiniteProducts A
  have {M N : TensorCat.LocalMod A} (f : M ⟶ N) := LocalMod.isIso_coimageImageComparison f
  Abelian.ofCoimageImageComparisonIsIso

end Published3
