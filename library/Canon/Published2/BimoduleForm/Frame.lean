import Canon.Subfactor.InnerProductBimodule

/-!
# Frames of bimodules with inner products

A frame of a bimodule with an inner product with values in the algebra is a finite family of
elements in which every element can be expanded like in an orthonormal basis.

## Main definition

* `Published2.BimoduleForm.IsFrame φ u`
-/

open TensorProduct MulOpposite Subfactor

universe u

namespace Published2.BimoduleForm

/-- A finite family `u` of elements of the `A`-`A`-bimodule `X` is a **frame** (quasi-basis) for an
inner product `⟨·, ·⟩` on `X` with values in `A` when every `x` in `X` is `∑ i, u i ⟨u i, x⟩`.

Original citation: Watatani, Index for C⋆-subalgebras.
See more: standard notion (Kajiwara, Pinzari and Watatani, Jones index theory for Hilbert C⋆-bimodules and its
equivalence with conjugation theory, arXiv:math/0301259, Section 1; Jones, DHR bimodules of
quasi-local algebras and symmetric quantum cellular automata, arXiv:2304.00068, Definition 3.1)
Convention: the inner product is linear in its second variable for the right action of `A`, a complex algebra with an involution; over a C⋆-algebra it is the structure of a right Hilbert C⋆-module `Subfactor.BimodForm`. -/
def IsFrame {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
    (φ : BimodPairing X) {ι : Type*} [Fintype ι] (u : ι → X) : Prop :=
  ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i = x

end Published2.BimoduleForm
