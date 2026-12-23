import Canon.Lemmas.Links2.BimoduleForm.Adjoint

/-!
# The adjoint of a map between bimodules with inner products

## Main definition

* `Published2.BimoduleForm.adjoint φ ψ f`
-/

open CategoryTheory TensorProduct Subfactor

universe u

namespace Published2.BimoduleForm

/-- The **adjoint** of a map `f : X ⟶ Y` of bimodules over `A`, for inner products `φ` on `X` and
`ψ` on `Y` with values in `A`: the map `g : Y ⟶ X` of bimodules with `⟨g y, x⟩ = ⟨y, f x⟩` for all
`y` in `Y` and `x` in `X`. There is exactly one.

Original citation: Lance, Hilbert C⋆-modules.
See more: standard notion (Patterson, Exact sequences in graded KK-theory for Cuntz-Pimsner algebras,
arXiv:2005.02187, Definition 2.2.1; Kajiwara–Pinzari–Watatani, Jones index theory,
arXiv:math/0301259, Definition 2.1)
Convention: the inner products have finite frames, and `A` is a complex algebra with an involution; over a C⋆-algebra they are the structures of a right Hilbert C⋆-module `Subfactor.BimodForm`. -/
noncomputable def adjoint {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : BimodPairing X) (ψ : BimodPairing Y) (f : X ⟶ Y) :
    Y ⟶ X :=
  (existsUnique_adjoint φ ψ f : ∃! g : Y ⟶ X, ∀ y x, φ (g.hom y) x = ψ y (f.hom x)).choose

end Published2.BimoduleForm
