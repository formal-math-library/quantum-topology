/-
The twist of two quasi-fibre functors with the same underlying functor.
-/
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Twists of quasi-fibre functors

A quasi-fibre functor is a functor `F` from a tensor category to vector spaces with natural
isomorphisms `J : F X ⊗ F Y ≅ F (X ⊗ Y)`, which need not be compatible with the associativity
constraints. Two choices of `J` differ by a natural automorphism of `F X ⊗ F Y`, the twist. For the
representations of a finite-dimensional algebra `H` it is an invertible element of `H ⊗ H`.

## Main definitions

* `Published2.QuasiFibre.twist`: the twist `J₁⁻¹ J₂`.
-/

namespace Published2.QuasiFibre

open CategoryTheory MonoidalCategory

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

/-- The **twist** `J₁⁻¹ J₂` by which the quasi-fibre functors `(F, J₁)` and `(F, J₂)` are twist
equivalent, where `J₁` and `J₂` are natural isomorphisms from `F X ⊗ F Y` to `F (X ⊗ Y)`. It is a
natural automorphism of `F X ⊗ F Y`.

See more: egno-tensor-categories p.127
Convention: the source has exact faithful functors to vector spaces; here `F` is any functor between monoidal categories. -/
def twist (J₁ J₂ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F) : Aut (F.prod F ⋙ tensor D) :=
  J₂ ≪≫ J₁.symm

end Published2.QuasiFibre
