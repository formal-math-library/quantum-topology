/-
Hilbert bimodules of finite type and their category.
-/
import Canon.Subfactor.InnerProductBimodule
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# The category of Hilbert bimodules of finite type

A right Hilbert bimodule over a C⋆-algebra `A`, or C⋆-correspondence, is a right Hilbert C⋆-module
over `A` on which `A` acts from the left by adjointable maps.  It has one inner product, with values
in `A`, that belongs to the right action.  It is of finite type if it has a finite frame.  Every map
of such bimodules has an adjoint, so the maps of bimodules are taken as morphisms; they need not
preserve the inner products.

## Main definitions

* `Published2.HilbertBimodule P`: the Hilbert bimodules of finite type that belong to a given class
  `P` of bimodules.
* `Published2.HilbertBimodule.forget P`: the functor that forgets the inner product.
-/

open CategoryTheory TensorProduct Subfactor

universe u

namespace Published2

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- A **right Hilbert bimodule of finite type** over a C⋆-algebra `A`: a right Hilbert C⋆-module
over `A` that has a finite frame, with a left action of `A` by adjointable maps.  Only the bimodules
in the given class `P` are taken.

Original citation: Pimsner, A class of C⋆-algebras generalizing both Cuntz–Krieger algebras and crossed products by ℤ.
See more: standard notion (Kajiwara, Pinzari and Watatani, Jones index theory for Hilbert C⋆-bimodules and its
equivalence with conjugation theory, arXiv:math/0301259, Introduction and Section 1 (after Pimsner,
1997); Jones, DHR bimodules of quasi-local algebras and symmetric quantum cellular automata,
arXiv:2304.00068, Definition 3.1)
Convention: there is one inner product, for the right action and linear in its second variable, and none for the left action; `A` may be any complex algebra with an involution; for all bimodules take `P = ⊤`. -/
structure HilbertBimodule (P : ObjectProperty (ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ))) where
  /-- The bimodule. -/
  bimodule : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)
  /-- The bimodule belongs to the class. -/
  property : P bimodule
  /-- The inner product. -/
  form : BimodPairing bimodule

namespace HilbertBimodule

/-- The morphisms of Hilbert bimodules are the maps of bimodules. -/
instance (P : ObjectProperty (ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ))) : Category (HilbertBimodule P) :=
  inferInstanceAs (Category (InducedCategory _ bimodule))

/-- The **forgetful functor** from the Hilbert bimodules of finite type to the bimodules: it takes
away the inner product.

See more: standard textbooks -/
def forget (P : ObjectProperty (ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ))) :
    HilbertBimodule P ⥤ ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ) :=
  inducedFunctor bimodule

end HilbertBimodule

end Published2
