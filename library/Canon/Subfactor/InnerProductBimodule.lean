import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Inner products on bimodules

This file defines the inner products with values in the algebra, and with a finite frame, on
the bimodules over a C⋆-algebra `A`: the algebraic form of a Hilbert bimodule that has a finite
basis on the right. For factors `N ≤ M` of type II₁ with `[M : N] < ∞`, the `N`-`N`-bimodule `M`
has the inner product `E (x⋆ y)`, for the conditional expectation `E` of `M` onto `N`, and a
basis in the sense of Pimsner and Popa is a frame.

The laws of such an inner product use only the involution of `A`; they are stated for any
complex algebra with an involution, and the lemmas on them are proved in that generality.

## Main definitions

* `Subfactor.IsBimodPairing X f`: the laws, for a complex algebra `A` with an involution, of an
  inner product `f` with values in `A` and a finite frame on the `A`-`A`-bimodule `X`.
* `Subfactor.BimodPairing X`: the maps with these laws.
* `Subfactor.BimodForm X`: an inner product with values in the C⋆-algebra `A` and a finite
  frame on the `A`-`A`-bimodule `X`.
-/

open CategoryTheory TensorProduct MulOpposite

universe u

namespace Subfactor

section Laws

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- The laws of an inner product with values in `A` on an `A`-`A`-bimodule `X`, with a finite
frame, for a complex algebra `A` with an involution: the map `f = ⟨·, ·⟩ : X × X → A` is

* additive and right `A`-linear in its second variable: `⟨x, y a⟩ = ⟨x, y⟩ a`;
* hermitian: `⟨x, y⟩⋆ = ⟨y, x⟩`;
* compatible with the left action: `⟨a x, y⟩ = ⟨x, a⋆ y⟩`;

and there are finitely many elements `u i` of `X`, a frame, with `x = ∑ u i ⟨u i, x⟩` for all
`x`. The frame makes `⟨x, x⟩ = ∑ ⟨u i, x⟩⋆ ⟨u i, x⟩` a sum of elements `a⋆ a`; it also gives
every map of bimodules an adjoint, and it generates `X` as a right module. Nothing is asked of
`X` as a left module. -/
def IsBimodPairing (X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)) (f : X → X → A) : Prop :=
  (∀ x y z, f x (y + z) = f x y + f x z) ∧
    (∀ x y (a : A), f x (((1 : A) ⊗ₜ[ℂ] op a) • y) = f x y * a) ∧
    (∀ x y, star (f x y) = f y x) ∧
    (∀ (a : A) x y,
      f ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) y = f x ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y)) ∧
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → X),
      ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (f (u i) x)) • u i = x

/-- The maps `⟨·, ·⟩ : X × X → A` with the laws `Subfactor.IsBimodPairing` of an inner product
with a finite frame, for a complex algebra `A` with an involution. Over a C⋆-algebra these are
the inner products of `Subfactor.BimodForm`. -/
def BimodPairing (X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)) : Type u :=
  {f : X → X → A // IsBimodPairing X f}

/-- A map with the laws of an inner product is used as the function `(x, y) ↦ ⟨x, y⟩`. -/
instance {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} : CoeFun (BimodPairing X) (fun _ => X → X → A) :=
  ⟨Subtype.val⟩

end Laws

/-- An **inner product with values in a C⋆-algebra `A`** on an `A`-`A`-bimodule `X`, with a
finite frame: the structure of a right Hilbert C⋆-module on `X` with a finite basis, for which
the left action is by adjointable maps, given algebraically. It is a map
`⟨·, ·⟩ : X × X → A` which is

* additive and right `A`-linear in its second variable: `⟨x, y a⟩ = ⟨x, y⟩ a`;
* hermitian: `⟨x, y⟩⋆ = ⟨y, x⟩`, so that it is conjugate linear in its first variable;
* compatible with the left action: `⟨a x, y⟩ = ⟨x, a⋆ y⟩`;

and for which there are finitely many elements `u i` of `X`, a frame, with
`x = ∑ u i ⟨u i, x⟩` for all `x`. These are the laws `Subfactor.IsBimodPairing`, taken over a
C⋆-algebra.

Positivity and definiteness are not asked, because they follow: the frame gives
`⟨x, x⟩ = ∑ ⟨u i, x⟩⋆ ⟨u i, x⟩`, a positive element of `A`, and in a C⋆-algebra such a sum
vanishes only if every `⟨u i, x⟩` does, and then `x = ∑ u i ⟨u i, x⟩ = 0`; this is the test
`nonneg_and_eq_zero_iff`. A norm on `X` is not asked either: it is `‖x‖ = √‖⟨x, x⟩‖`, which
makes `X` a C⋆-module in the sense of Mathlib, `CStarModule`, which writes the action on the
left and so reads it over the opposite algebra. Nor is completeness: a module with a finite
frame is a direct summand of a finite free module over `A`.

For example, factors `N ≤ M` of type II₁ with `[M : N] < ∞` give the `N`-`N`-bimodule `M` the
inner product `E (x⋆ y)`, for the conditional expectation `E` of `M` onto `N`, with a
Pimsner–Popa basis as a frame.

See more: standard textbooks
Convention: a right Hilbert C⋆-module structure with a finite frame and the left action by adjointable maps, given algebraically; positivity and definiteness are not asked: over a C⋆-algebra they follow from the frame x = ∑ u i ⟨u i, x⟩; no norm and no completeness on the bimodule. -/
abbrev BimodForm {A : Type u} [CStarAlgebra A] (X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)) :
    Type u :=
  BimodPairing X

end Subfactor
